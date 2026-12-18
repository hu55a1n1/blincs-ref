//! The verifying key and signature verification (Algorithm 4).

use crate::{
    Error, Signature,
    hash::Bytes32,
    hazmat,
    params::{Node, VERIFYING_KEY_LEN},
};
use signature::{MultipartVerifier, Verifier};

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
    /// Verifies `candidate` for the concatenation of `message`.
    // The name `candidate`: in the Lean translation, a local `signature` hides the crate.
    fn multipart_verify(
        &self,
        message: &[&[u8]],
        candidate: &Signature,
    ) -> Result<(), signature::Error> {
        if hazmat::verify_parts(&self.public_seed, &self.root, message, &candidate.0) {
            Ok(())
        } else {
            Err(signature::Error::new())
        }
    }
}

impl Verifier<Signature> for VerifyingKey {
    fn verify(&self, message: &[u8], candidate: &Signature) -> Result<(), signature::Error> {
        self.multipart_verify(&[message], candidate)
    }
}
