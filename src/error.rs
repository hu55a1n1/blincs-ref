//! Error type.

use core::fmt;

/// Errors of key import, key generation and signing.
///
/// Signature verification gives the opaque [`signature::Error`] instead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A byte string does not have the length that its type requires.
    InvalidLength,
    /// The keypair seed and the verifying key do not agree.
    KeyMismatch,
    /// The layer-2 cache is not valid for the key.
    InvalidCache,
    /// The random number generator reported an error.
    Rng,
    /// The new signature failed the self-check. The signature was erased.
    SelfCheck,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidLength => "invalid length",
            Self::KeyMismatch => "keypair seed and verifying key do not agree",
            Self::InvalidCache => "invalid layer-2 cache",
            Self::Rng => "random number generator failure",
            Self::SelfCheck => "signature self-check failure",
        })
    }
}

impl core::error::Error for Error {}

impl From<Error> for signature::Error {
    fn from(_: Error) -> Self {
        Self::new()
    }
}
