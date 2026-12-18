//! The signing key, key generation and signing (Algorithms 2 and 3).

use crate::{
    Error, Signature, VerifyingKey,
    hash::Bytes32,
    hazmat::{self, Layer2, SignError},
    params::{KEYPAIR_SEED_LEN, N, Node},
};
#[cfg(feature = "alloc")]
use crate::{Layer2Cache, hazmat::HMin, params::TOP_HEIGHT};
use core::fmt;
use signature::{Keypair, RandomizedMultipartSigner, RandomizedSigner, rand_core::TryCryptoRng};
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
    seed: Zeroizing<[u8; KEYPAIR_SEED_LEN]>,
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
        let mut root = [[0; N]];
        hazmat::build_layer2(seed, hazmat::HMin::MAX, &mut root);
        Self::from_parts(seed, root[0])
    }

    /// `KeyGen_internal` with a cache: computes the key of a keypair seed and
    /// keeps the layer-2 nodes of the heights `h_min..=14`.
    ///
    /// A cache makes signing faster. With [`HMin::MIN`], the cache has a size of 512 KiB.
    #[cfg(feature = "alloc")]
    #[must_use]
    pub fn from_keypair_seed_with_cache(seed: &[u8; KEYPAIR_SEED_LEN], h_min: HMin) -> Self {
        // The name `layer2_cache`: in the Lean translation, a local `cache` hides the module.
        let mut layer2_cache = Layer2Cache::new(h_min);
        hazmat::build_layer2(seed, h_min, &mut layer2_cache.nodes);
        let mut key = Self::from_parts(seed, layer2_cache.node(TOP_HEIGHT, 0));
        key.cache = Some(layer2_cache);
        key
    }

    /// Makes a key from a keypair seed and its verifying key.
    ///
    /// This function is fast. It does not compute the layer-2 root. With no
    /// cache, signing fails if the root of `verifying_key` is not the root of
    /// the seed. With a cache, each signature is valid for the root of the
    /// cache, and the rules C1 and C2 are the checks of the cache.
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

    /// Makes a key with the root `root` and no cache.
    fn from_parts(seed: &[u8; KEYPAIR_SEED_LEN], root: Node) -> Self {
        let mut public_seed: Bytes32 = [0; 32];
        public_seed.copy_from_slice(&seed[32..]);
        Self {
            seed: Zeroizing::new(*seed),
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
        self.seed.clone()
    }

    /// Attaches a layer-2 cache to the key. This replaces a cache that the key has.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidCache`] if the root of the cache is not the
    /// root of the verifying key (rule C1).
    #[cfg(feature = "alloc")]
    pub fn with_layer2_cache(mut self, layer2_cache: Layer2Cache) -> Result<Self, Error> {
        if layer2_cache.node(TOP_HEIGHT, 0) != self.verifying_key.root {
            return Err(Error::InvalidCache);
        }
        self.cache = Some(layer2_cache);
        Ok(self)
    }

    /// Returns the layer-2 cache of the key.
    #[cfg(feature = "alloc")]
    #[must_use]
    pub fn layer2_cache(&self) -> Option<&Layer2Cache> {
        self.cache.as_ref()
    }

    /// `Sign_internal` for the concatenation of `message`.
    ///
    /// A key with no cache has `h_min = 14`: the root of the verifying key is its only node.
    pub(crate) fn sign_parts(
        &self,
        message: &[&[u8]],
        opt_rand: &Bytes32,
    ) -> Result<Signature, Error> {
        // An early return: Aeneas does not join two branches that borrow different nodes.
        #[cfg(feature = "alloc")]
        if let Some(layer2_cache) = &self.cache {
            return self.sign_with(layer2_cache.as_layer2(), message, opt_rand);
        }
        self.sign_with(Layer2(&[self.verifying_key.root]), message, opt_rand)
    }

    /// `Sign_internal` with the layer-2 nodes `layer2`.
    fn sign_with(
        &self,
        layer2: Layer2<'_>,
        message: &[&[u8]],
        opt_rand: &Bytes32,
    ) -> Result<Signature, Error> {
        hazmat::sign(&self.seed, layer2, message, opt_rand).map(Signature).map_err(|error| {
            match error {
                SignError::Layer2Mismatch => self.layer2_error(),
                SignError::SelfCheck => Error::SelfCheck,
            }
        })
    }

    /// Returns the error for a layer-2 node that does not agree with the seed.
    ///
    /// With a cache, the cache is the cause. With no cache, the root of the
    /// verifying key is the cause.
    #[cfg_attr(not(feature = "alloc"), allow(clippy::unused_self))]
    fn layer2_error(&self) -> Error {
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
