//! The verifying key and signature verification (Algorithm 4).

use crate::{
    Error, Signature,
    digest::{message_digest, parse},
    fors,
    hash::Bytes32,
    hypertree,
    params::{FORS_OFFSET, HT_OFFSET, Node, SIGNATURE_LEN, VERIFYING_KEY_LEN},
};
use signature::{MultipartVerifier, Verifier};
use subtle::ConstantTimeEq;

/// A BLINCS verifying key: the public seed `P` and the layer-2 root.
///
/// The encoding is the 48 bytes `P || root`. Each byte string of this length
/// is a well-formed verifying key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VerifyingKey {
    pub(crate) public_seed: Bytes32,
    pub(crate) root: Node,
}

impl VerifyingKey {
    /// Returns the encoding `P || root`.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; VERIFYING_KEY_LEN] {
        let mut bytes = [0; VERIFYING_KEY_LEN];
        let (public_seed, root) = bytes.split_at_mut(32);
        public_seed.copy_from_slice(&self.public_seed);
        root.copy_from_slice(&self.root);
        bytes
    }

    /// `VerifyCore`: verifies `signature` for the message digest `x`.
    pub(crate) fn verify_core(&self, x: &Bytes32, signature: &[u8; SIGNATURE_LEN]) -> bool {
        let root = reconstruct(&self.public_seed, x, signature)[3];
        root.ct_eq(&self.root).into()
    }
}

/// Computes `[val_0, val_1, val_2, root]` from the message digest `x` and a signature.
pub(crate) fn reconstruct(
    public_seed: &Bytes32,
    x: &Bytes32,
    signature: &[u8; SIGNATURE_LEN],
) -> [Node; 4] {
    let selectors = parse(x);
    let val_0 =
        fors::root_from_signature(public_seed, &selectors, &signature[FORS_OFFSET..HT_OFFSET]);
    let [val_1, val_2, root] = hypertree::roots_from_signature(
        public_seed,
        selectors.slot,
        val_0,
        &signature[HT_OFFSET..],
    );
    [val_0, val_1, val_2, root]
}

impl From<[u8; VERIFYING_KEY_LEN]> for VerifyingKey {
    fn from(bytes: [u8; VERIFYING_KEY_LEN]) -> Self {
        let (public_seed, root) = bytes.split_at(32);
        let mut key = Self { public_seed: [0; 32], root: [0; 16] };
        key.public_seed.copy_from_slice(public_seed);
        key.root.copy_from_slice(root);
        key
    }
}

impl From<VerifyingKey> for [u8; VERIFYING_KEY_LEN] {
    fn from(key: VerifyingKey) -> Self {
        key.to_bytes()
    }
}

impl TryFrom<&[u8]> for VerifyingKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        <[u8; VERIFYING_KEY_LEN]>::try_from(bytes).map(Self::from).map_err(|_| Error::InvalidLength)
    }
}

impl MultipartVerifier<Signature> for VerifyingKey {
    /// Verifies `signature` for the concatenation of `message`.
    fn multipart_verify(
        &self,
        message: &[&[u8]],
        signature: &Signature,
    ) -> Result<(), signature::Error> {
        let (salt, _) = signature.0.split_at(32);
        let mut r = [0; 32];
        r.copy_from_slice(salt);
        let x = message_digest(&self.public_seed, &r, message);
        if self.verify_core(&x, &signature.0) { Ok(()) } else { Err(signature::Error::new()) }
    }
}

impl Verifier<Signature> for VerifyingKey {
    fn verify(&self, message: &[u8], signature: &Signature) -> Result<(), signature::Error> {
        self.multipart_verify(&[message], signature)
    }
}
