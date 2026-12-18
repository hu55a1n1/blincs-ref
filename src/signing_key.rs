//! The signing key, key generation and signing (Algorithms 2 and 3).

#[cfg(feature = "alloc")]
use crate::Layer2Cache;
use crate::{
    Error, Signature, VerifyingKey,
    digest::{message_digest, parse},
    fors,
    hash::{self, Bytes32, prf},
    hypertree,
    params::{
        FORS_OFFSET, HT_HEIGHTS, HT_OFFSET, KEYPAIR_SEED_LEN, N, Node, SIGNATURE_LEN, TOP_HEIGHT,
        WOTS_SIG_LEN,
    },
    tweak::{self, HtAddress},
};
use core::fmt;
use signature::{Keypair, RandomizedMultipartSigner, RandomizedSigner, rand_core::TryCryptoRng};
use subtle::ConstantTimeEq;
use zeroize::{ZeroizeOnDrop, Zeroizing};

/// A BLINCS signing key.
///
/// The secret is the 64-byte keypair seed `sk_seed || P`. The key also holds
/// its [`VerifyingKey`] and, optionally, a [`Layer2Cache`].
///
/// The secret seed is erased when the key is dropped.
///
/// # Signature budget
///
/// Do not make more than 10^9 signatures with one key, across all copies of
/// the key. The security of the scheme decreases above this number. This
/// type does not count signatures.
pub struct SigningKey {
    sk_seed: Zeroizing<Bytes32>,
    verifying_key: VerifyingKey,
    #[cfg(feature = "alloc")]
    cache: Option<Layer2Cache>,
}

impl SigningKey {
    /// `KeyGen`: makes a new key from a cryptographic random number generator.
    ///
    /// The generator must have a security strength of 256 bits.
    /// This function computes the full layer-2 tree, which is slow.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Rng`] if the generator reports an error.
    pub fn try_generate_from_rng<R: TryCryptoRng + ?Sized>(rng: &mut R) -> Result<Self, Error> {
        let mut seed = Zeroizing::new([0; KEYPAIR_SEED_LEN]);
        rng.try_fill_bytes(seed.as_mut()).map_err(|_| Error::Rng)?;
        Ok(Self::from_keypair_seed(&seed))
    }

    /// `KeyGen`: makes a new key from the random number generator of the system.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Rng`] if the generator reports an error.
    #[cfg(feature = "getrandom")]
    pub fn generate() -> Result<Self, Error> {
        Self::try_generate_from_rng(&mut getrandom::SysRng)
    }

    /// `KeyGen_internal`: computes the key of a keypair seed.
    ///
    /// This function computes the full layer-2 tree, which is slow. If you
    /// have the verifying key, use
    /// [`from_keypair_seed_and_verifying_key`](Self::from_keypair_seed_and_verifying_key).
    #[must_use]
    pub fn from_keypair_seed(seed: &[u8; KEYPAIR_SEED_LEN]) -> Self {
        let mut key = Self::from_parts(seed, [0; N]);
        key.verifying_key.root =
            hypertree::top_root(&key.sk_seed, &key.verifying_key.public_seed, |_, _, _| {});
        key
    }

    /// `KeyGen_internal` with a cache: computes the key of a keypair seed and
    /// keeps the layer-2 nodes of the heights `h_min..=14`.
    ///
    /// A cache makes signing faster. With `h_min = 0`, the cache has a size of 512 KiB.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidCache`] if `h_min` is more than 14.
    #[cfg(feature = "alloc")]
    pub fn from_keypair_seed_with_cache(
        seed: &[u8; KEYPAIR_SEED_LEN],
        h_min: u8,
    ) -> Result<Self, Error> {
        let mut cache = Layer2Cache::new(h_min.into())?;
        let mut key = Self::from_parts(seed, [0; N]);
        key.verifying_key.root =
            hypertree::top_root(&key.sk_seed, &key.verifying_key.public_seed, |h, u, node| {
                cache.store(h, u, node);
            });
        key.cache = Some(cache);
        Ok(key)
    }

    /// Makes a key from a keypair seed and its verifying key.
    ///
    /// This function is fast. It does not compute the layer-2 root. Signing
    /// fails if the root of `verifying_key` is not the root of the seed.
    ///
    /// # Errors
    ///
    /// Returns [`Error::KeyMismatch`] if the public seed `P` of
    /// `verifying_key` is not the public seed of `seed`.
    pub fn from_keypair_seed_and_verifying_key(
        seed: &[u8; KEYPAIR_SEED_LEN],
        verifying_key: &VerifyingKey,
    ) -> Result<Self, Error> {
        let key = Self::from_parts(seed, verifying_key.root);
        if key.verifying_key.public_seed == verifying_key.public_seed {
            Ok(key)
        } else {
            Err(Error::KeyMismatch)
        }
    }

    /// Splits the keypair seed `sk_seed || P`.
    fn from_parts(seed: &[u8; KEYPAIR_SEED_LEN], root: Node) -> Self {
        let mut sk_seed = Zeroizing::new([0; 32]);
        let mut public_seed = [0; 32];
        sk_seed.copy_from_slice(&seed[..32]);
        public_seed.copy_from_slice(&seed[32..]);
        Self {
            sk_seed,
            verifying_key: VerifyingKey { public_seed, root },
            #[cfg(feature = "alloc")]
            cache: None,
        }
    }

    /// Returns the keypair seed `sk_seed || P`.
    ///
    /// Always keep and move the seed as one 64-byte object.
    #[must_use]
    pub fn to_keypair_seed(&self) -> Zeroizing<[u8; KEYPAIR_SEED_LEN]> {
        let mut seed = Zeroizing::new([0; KEYPAIR_SEED_LEN]);
        seed[..32].copy_from_slice(self.sk_seed.as_ref());
        seed[32..].copy_from_slice(&self.verifying_key.public_seed);
        seed
    }

    /// Attaches a layer-2 cache to the key. This replaces a cache that the key has.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidCache`] if the root of the cache is not the
    /// root of the verifying key (rule C1).
    #[cfg(feature = "alloc")]
    pub fn with_layer2_cache(mut self, cache: Layer2Cache) -> Result<Self, Error> {
        if cache.node(TOP_HEIGHT, 0) != self.verifying_key.root {
            return Err(Error::InvalidCache);
        }
        self.cache = Some(cache);
        Ok(self)
    }

    /// Returns the layer-2 cache of the key.
    #[cfg(feature = "alloc")]
    #[must_use]
    pub fn layer2_cache(&self) -> Option<&Layer2Cache> {
        self.cache.as_ref()
    }

    /// `Sign_internal`: signs the message with the given randomizer `opt_rand`.
    ///
    /// <div class="warning">
    ///
    /// Use this function only for test vectors. `opt_rand` must be 32 new
    /// random bytes for each signature. For other uses, sign with
    /// [`RandomizedSigner`] or [`Signer`](signature::Signer).
    ///
    /// </div>
    ///
    /// # Errors
    ///
    /// Refer to [`RandomizedSigner::try_sign_with_rng`]. This function gives the cause.
    #[cfg(feature = "hazmat")]
    pub fn sign_internal(&self, message: &[u8], opt_rand: &[u8; 32]) -> Result<Signature, Error> {
        self.sign_parts(&[message], opt_rand)
    }

    /// `Sign_internal` for the concatenation of `message`.
    pub(crate) fn sign_parts(
        &self,
        message: &[&[u8]],
        opt_rand: &Bytes32,
    ) -> Result<Signature, Error> {
        let sk_seed = &*self.sk_seed;
        let public_seed = &self.verifying_key.public_seed;

        // The salt `R`. The message is read here for the first time.
        let sk_prf = prf(sk_seed, public_seed, tweak::SK_PRF);
        let k_salt = prf(&sk_prf, opt_rand, tweak::KDF_SALT);
        let salt = hash::msg(&k_salt, message);

        // The digest `X`. The message is read here for the second time.
        // `message` is an immutable borrow, thus the two passes read the same bytes.
        let x = message_digest(public_seed, &salt, message);
        let selectors = parse(&x);

        // The buffer is erased on each return path. An error releases no signature bytes.
        let mut signature = Zeroizing::new([0; SIGNATURE_LEN]);
        let (salt_out, rest) = signature.split_at_mut(FORS_OFFSET);
        let (fors_out, mut ht_out) = rest.split_at_mut(HT_OFFSET - FORS_OFFSET);
        salt_out.copy_from_slice(&salt);
        let mut node = fors::sign(sk_seed, public_seed, &selectors, fors_out);

        // Hypertree layers 0 and 1: build the full subtree of 256 leaves.
        let mut rem = selectors.slot;
        for (layer, height) in (0..).zip(HT_HEIGHTS).take(2) {
            let address = HtAddress { layer, tree: rem >> height, leaf: rem & ((1 << height) - 1) };
            let (wots_out, rest) = ht_out.split_at_mut(WOTS_SIG_LEN);
            let (auth_out, rest) = rest.split_at_mut(N * height as usize);
            ht_out = rest;
            node = hypertree::sign_subtree(
                sk_seed,
                public_seed,
                address,
                height,
                &node,
                wots_out,
                auth_out,
            );
            rem = address.tree;
        }
        self.sign_top_layer(rem, &node, ht_out)?;

        // The self-check before release. It also does the check of rule C3.
        if !self.verifying_key.verify_core(&x, &signature) {
            return Err(Error::SelfCheck);
        }
        Ok(Signature(*signature))
    }

    /// Signs `digest` with the leaf `leaf` of hypertree layer 2.
    ///
    /// The function builds the subtree of `2^h_min` leaves that contains
    /// `leaf`. It reads the other authentication path nodes from the cache.
    /// A key with no cache has `h_min = 14`: the root is its only cached node.
    fn sign_top_layer(&self, leaf: u32, digest: &Node, out: &mut [u8]) -> Result<(), Error> {
        let sk_seed = &*self.sk_seed;
        let public_seed = &self.verifying_key.public_seed;
        let address = HtAddress { layer: 2, tree: 0, leaf };
        let (wots_out, auth_out) = out.split_at_mut(WOTS_SIG_LEN);

        let h_min = self.h_min();
        #[cfg(feature = "alloc")]
        if h_min == 0 {
            let digits = crate::wots::unrank(digest);
            crate::wots::sign(sk_seed, public_seed, address, &digits, wots_out);
        }
        if h_min > 0 {
            let lower = &mut auth_out[..N * h_min as usize];
            let node = hypertree::sign_subtree(
                sk_seed,
                public_seed,
                address,
                h_min,
                digest,
                wots_out,
                lower,
            );
            // Rule C2. With no cache, this is the check of the root of the verifying key.
            if !bool::from(node.ct_eq(&self.cached_node(h_min, leaf >> h_min))) {
                return Err(self.cache_error());
            }
        }
        for h in h_min + 1..=TOP_HEIGHT {
            let sibling = self.cached_node(h - 1, (leaf >> (h - 1)) ^ 1);
            auth_out[N * (h as usize - 1)..][..N].copy_from_slice(&sibling);
        }
        Ok(())
    }

    /// Returns the lowest layer-2 height for which the key has the nodes.
    #[cfg_attr(not(feature = "alloc"), allow(clippy::unused_self))]
    fn h_min(&self) -> u32 {
        #[cfg(feature = "alloc")]
        if let Some(cache) = &self.cache {
            return cache.h_min().into();
        }
        TOP_HEIGHT
    }

    /// Returns the layer-2 node `(height, index)`. The height must be `h_min` or more.
    #[cfg_attr(not(feature = "alloc"), allow(clippy::unused_self))]
    fn cached_node(&self, height: u32, index: u32) -> Node {
        #[cfg(feature = "alloc")]
        if let Some(cache) = &self.cache {
            return cache.node(height, index);
        }
        debug_assert!(height == TOP_HEIGHT && index == 0);
        self.verifying_key.root
    }

    /// Returns the error for a layer-2 node that does not agree with the seed.
    #[cfg_attr(not(feature = "alloc"), allow(clippy::unused_self))]
    fn cache_error(&self) -> Error {
        #[cfg(feature = "alloc")]
        if self.cache.is_some() {
            return Error::InvalidCache;
        }
        Error::KeyMismatch
    }
}

impl ZeroizeOnDrop for SigningKey {}

impl fmt::Debug for SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningKey")
            .field("verifying_key", &self.verifying_key)
            .finish_non_exhaustive()
    }
}

impl Keypair for SigningKey {
    type VerifyingKey = VerifyingKey;

    fn verifying_key(&self) -> VerifyingKey {
        self.verifying_key
    }
}

impl RandomizedMultipartSigner<Signature> for SigningKey {
    /// `Sign`: signs the concatenation of `message` with 32 new random bytes from `rng`.
    ///
    /// The generator must have a security strength of 256 bits.
    ///
    /// # Errors
    ///
    /// Returns an error if:
    /// - the generator reports an error,
    /// - the verifying key or the layer-2 cache does not agree with the keypair seed,
    /// - the new signature fails the self-check.
    fn try_multipart_sign_with_rng<R: TryCryptoRng + ?Sized>(
        &self,
        rng: &mut R,
        message: &[&[u8]],
    ) -> Result<Signature, signature::Error> {
        let mut opt_rand = Zeroizing::new([0; 32]);
        rng.try_fill_bytes(opt_rand.as_mut()).map_err(|_| Error::Rng)?;
        Ok(self.sign_parts(message, &opt_rand)?)
    }
}

impl RandomizedSigner<Signature> for SigningKey {
    /// `Sign`: signs `message` with 32 new random bytes from `rng`.
    ///
    /// # Errors
    ///
    /// Refer to [`RandomizedMultipartSigner::try_multipart_sign_with_rng`].
    fn try_sign_with_rng<R: TryCryptoRng + ?Sized>(
        &self,
        rng: &mut R,
        message: &[u8],
    ) -> Result<Signature, signature::Error> {
        self.try_multipart_sign_with_rng(rng, &[message])
    }
}

#[cfg(feature = "getrandom")]
impl signature::MultipartSigner<Signature> for SigningKey {
    /// `Sign`: signs the concatenation of `message` with 32 new random bytes from the system.
    fn try_multipart_sign(&self, message: &[&[u8]]) -> Result<Signature, signature::Error> {
        self.try_multipart_sign_with_rng(&mut getrandom::SysRng, message)
    }
}

#[cfg(feature = "getrandom")]
impl signature::Signer<Signature> for SigningKey {
    /// `Sign`: signs `message` with 32 new random bytes from the system.
    fn try_sign(&self, message: &[u8]) -> Result<Signature, signature::Error> {
        self.try_sign_with_rng(&mut getrandom::SysRng, message)
    }
}
