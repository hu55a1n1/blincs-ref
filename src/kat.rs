//! Conformance tests: the end-to-end vectors (Section 6.2), the negative
//! suite (Section 6.3) and the compression counts (Table 6).

#![allow(clippy::unwrap_used, clippy::cast_sign_loss)]

use crate::{
    Error, HMin, Layer2Cache, Signature, SigningKey, VerifyingKey,
    digest::parse,
    hash::{self, Bytes32, counters},
    hazmat::{self, Layer2, SignError, VerifyError, reconstruct},
    params::{N, Node, SIGNATURE_LEN},
    tweak,
};
use core::convert::Infallible;
use hex_literal::hex;
use signature::{
    Keypair, RandomizedMultipartSigner, RandomizedSigner, Verifier,
    rand_core::{TryCryptoRng, TryRng},
};
use std::{sync::LazyLock, vec, vec::Vec};

const KEYPAIR_SEED: [u8; 64] = hex!(
    "2a2b2c2d2e2f303132333435363738393a3b3c3d3e3f40414243444546474849"
    "a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf"
);
const ROOT: Node = hex!("6f0a0da6f408a013220ab7bbba9c00bb");

/// The key of the vectors, with a full layer-2 cache.
static KEY: LazyLock<SigningKey> =
    LazyLock::new(|| SigningKey::from_keypair_seed_with_cache(&KEYPAIR_SEED, HMin::MIN));

/// Returns the key of the vectors with a cache for `h_min`, or with no cache.
fn key_with(h_min: Option<u32>) -> SigningKey {
    let key = SigningKey::from_keypair_seed_and_verifying_key(&KEYPAIR_SEED, &KEY.verifying_key())
        .unwrap();
    let Some(h_min) = h_min else { return key };
    // A cache for `h_min` is a prefix of the full cache.
    let full = KEY.layer2_cache().unwrap().as_bytes();
    let cache = Layer2Cache::from_bytes(&full[..N * ((1 << (15 - h_min)) - 1)]).unwrap();
    assert_eq!(u32::from(cache.h_min()), h_min);
    key.with_layer2_cache(cache).unwrap()
}

struct Vector {
    message: Vec<u8>,
    opt_rand: Bytes32,
    salt: Bytes32,
    d_msg: Bytes32,
    x: Bytes32,
    slot: u32,
    leaves: [u32; 16],
    vals: [Node; 3],
    signature_blake3: Bytes32,
}

fn vectors() -> [Vector; 3] {
    [
        Vector {
            message: vec![],
            opt_rand: hex!("35363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f5051525354"),
            salt: hex!("f7262d9cbf12f3a2bb9e56d386cdaf1262dbc1f6694a575459e07ce2be7278d7"),
            d_msg: hex!("d50f695ddd5e965b19dd13dd0a9320a640bef471ee44f71858ad822794ab952b"),
            x: hex!("e1eb74ff280ac6b718881dff4363bf6f9f9ac02b0782e5267f4dc31ec431e209"),
            slot: 226_436_837,
            leaves: [
                993, 1693, 1021, 1300, 1120, 367, 518, 236, 1023, 1128, 1789, 1975, 425, 1921, 458,
                1040,
            ],
            vals: [
                hex!("f45900c156741bd4db09bcd4f1ad7785"),
                hex!("9c4296561ec1c119c72c65696f6c1bca"),
                hex!("092f879f08e91c9234bf12e5395450f9"),
            ],
            signature_blake3: hex!(
                "387128a54c093f9b335ad3e127cf64e1626311b2ecede47ba61486a9cd26ca76"
            ),
        },
        Vector {
            message: b"BLINCS-128 SLINCS-v2 vectors".to_vec(),
            opt_rand: hex!("6a6b6c6d6e6f707172737475767778797a7b7c7d7e7f80818283848586878889"),
            salt: hex!("e6aed7076eda819fa23d563707e0c1b4aec00313e94fa07183c89cbc9104ff04"),
            d_msg: hex!("ad6c0ed6295ccd9ded8ced20314115d4303ae50e3c6d10ca103c2132bab9ea8d"),
            x: hex!("348307556197c9ef6631ac0d78f609fc048b029eea30d1ea4a8d207bd1c7a754"),
            slot: 223_013_585,
            leaves: [
                820, 240, 1364, 944, 1177, 1503, 1113, 1377, 13, 1743, 39, 638, 176, 1029, 679, 391,
            ],
            vals: [
                hex!("de3fcdf7d2efabc70c59f9478f157faf"),
                hex!("6bf5f4c4bd244f4295f54e3c9ef3f626"),
                hex!("f68a895e4d320afc3f8144042302fb4a"),
            ],
            signature_blake3: hex!(
                "6c9e9a2cd0d0525cc8de9012fce8287ee20133d09d517759fe98aa88bff121df"
            ),
        },
        Vector {
            message: vec![0xee; 1025],
            opt_rand: hex!("9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbe"),
            salt: hex!("cacb6a00fa0517f448757af2564f30ecda8a2305f79274fa734a35c5a5cff373"),
            d_msg: hex!("1e59987349527d21b17ac8c759d34e5aaba332d2a37fadedb0663455db25ffaf"),
            x: hex!("5ba442035f918edc05b96917ffdc784c84a12f1851a0305e9d4c5178ad87cb0c"),
            slot: 211_639_856,
            leaves: [
                1115, 84, 1037, 175, 233, 953, 1601, 845, 1815, 927, 483, 550, 536, 95, 1094, 1282,
            ],
            vals: [
                hex!("ba737d454218fff21ed70160493d006e"),
                hex!("62c6dff6e01ee0b650591439c976e07e"),
                hex!("1b5eeeeadaa8d699cbc7fe0e65d5409e"),
            ],
            signature_blake3: hex!(
                "57f2d03da6903407983a4a7b10c7a0108d760258a24e5f16c7ccfe456398353a"
            ),
        },
    ]
}

/// A deterministic test generator. Not secure.
struct TestRng(u64);

impl TryRng for TestRng {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(self.try_next_u64()? as u32)
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        self.0 += 1;
        let digest = blake3::hash(&self.0.to_le_bytes());
        Ok(u64::from_le_bytes(digest.as_bytes()[..8].try_into().unwrap()))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        for chunk in dst.chunks_mut(8) {
            chunk.copy_from_slice(&self.try_next_u64()?.to_le_bytes()[..chunk.len()]);
        }
        Ok(())
    }
}

impl TryCryptoRng for TestRng {}

/// A generator that always reports an error.
struct FailRng;

#[derive(Debug)]
struct RngFailure;

impl core::fmt::Display for RngFailure {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("failure")
    }
}

impl core::error::Error for RngFailure {}

impl TryRng for FailRng {
    type Error = RngFailure;

    fn try_next_u32(&mut self) -> Result<u32, RngFailure> {
        Err(RngFailure)
    }

    fn try_next_u64(&mut self) -> Result<u64, RngFailure> {
        Err(RngFailure)
    }

    fn try_fill_bytes(&mut self, _: &mut [u8]) -> Result<(), RngFailure> {
        Err(RngFailure)
    }
}

impl TryCryptoRng for FailRng {}

/// The shared key material of Table 11 and the count of `KeyGen`.
#[test]
fn key_generation() {
    counters::take();
    let key = SigningKey::from_keypair_seed(&KEYPAIR_SEED);
    assert_eq!(counters::take(), (5_079_039, 0));
    assert_eq!(key.verifying_key().root, ROOT);
    assert_eq!(key.verifying_key().to_bytes()[..32], KEYPAIR_SEED[32..]);
    assert_eq!(key.verifying_key(), KEY.verifying_key());
    assert_eq!(*key.to_keypair_seed(), KEYPAIR_SEED);

    let (sk_seed, public_seed) = KEYPAIR_SEED.split_at(32);
    let sk_prf = hash::prf(sk_seed.try_into().unwrap(), public_seed, tweak::SK_PRF);
    assert_eq!(*sk_prf, hex!("00809738fe092c1f328ac2097c4ddab6729638c46e806befb87fd2bbfda23581"));

    let cache = KEY.layer2_cache().unwrap();
    assert_eq!(cache.node(0, 0), hex!("f3025ad3886386d2f266cb5bcc1de0d0"));
    assert_eq!(cache.node(0, 1), hex!("8227d7f6e72a1ada06479a310f1d82db"));
    assert_eq!(cache.node(14, 0), ROOT);
}

/// The three end-to-end vectors of Tables 11 and 12, and the counts of `Sign` and `Verify`.
#[test]
fn end_to_end_vectors() {
    let verifying_key = KEY.verifying_key();
    let public_seed = &verifying_key.public_seed;
    for (i, v) in vectors().iter().enumerate() {
        counters::take();
        let signature = KEY.sign_parts(&[&v.message], &v.opt_rand).unwrap();
        // Table 6, full cache: 240,830 structured calls and 2 message passes.
        // The self-check adds 557 structured calls.
        assert_eq!(counters::take(), (240_830 + 557, 2), "vector {i}");

        assert_eq!(signature.0[..32], v.salt, "vector {i}");
        let k_msg = hash::thf32(public_seed, &v.salt, tweak::K_MSG);
        let d_msg = hash::msg(&k_msg, &[&v.message]);
        assert_eq!(d_msg, v.d_msg, "vector {i}");
        let x = hash::thf32(public_seed, &d_msg, tweak::H_MSG_FIN);
        assert_eq!(x, v.x, "vector {i}");
        let selectors = parse(&x);
        assert_eq!((selectors.leaves(), selectors.slot()), (&v.leaves, v.slot), "vector {i}");
        let [val_0, val_1, val_2, root] = reconstruct(public_seed, &x, &signature.0);
        assert_eq!([val_0, val_1, val_2], v.vals, "vector {i}");
        assert_eq!(root, ROOT, "vector {i}");
        assert_eq!(*blake3::hash(&signature.0).as_bytes(), v.signature_blake3, "vector {i}");

        counters::take();
        verifying_key.verify(&v.message, &signature).unwrap();
        // Table 6: 559 structured calls and 1 message pass.
        assert_eq!(counters::take(), (559, 1), "vector {i}");

        // A message in parts gives the same signature.
        let (head, tail) = v.message.split_at(v.message.len() / 2);
        assert_eq!(
            KEY.sign_parts(&[head, &[], tail], &v.opt_rand).unwrap(),
            signature,
            "vector {i}"
        );
    }
}

/// Each cache layout gives the same signature. The counts are those of Table 6.
#[test]
fn cache_layouts() {
    let v = &vectors()[1];
    let expected = KEY.sign_parts(&[&v.message], &v.opt_rand).unwrap();
    for (h_min, extra) in [
        (Some(1), 420),
        (Some(5), 9_720),
        (Some(7), 39_480),
        (Some(14), 5_078_840),
        (None, 5_078_840),
    ] {
        let key = key_with(h_min);
        counters::take();
        let signature = key.sign_parts(&[&v.message], &v.opt_rand).unwrap();
        assert_eq!(counters::take(), (240_830 + 557 + extra, 2), "h_min {h_min:?}");
        assert_eq!(signature, expected, "h_min {h_min:?}");
    }
}

/// The 87 negative cases of Section 6.3. Each bit of each listed byte is flipped.
#[test]
fn negative_suite() {
    const OFFSETS: [usize; 22] = [
        0, 15, 31, 32, 47, 48, 223, 224, 1500, 3103, 3104, 4127, 4128, 4255, 4256, 5279, 5280,
        5407, 5408, 6431, 6432, 6655,
    ];
    let verifying_key = KEY.verifying_key();
    let key_bytes = verifying_key.to_bytes();
    for v in &vectors() {
        let signature = KEY.sign_parts(&[&v.message], &v.opt_rand).unwrap();
        verifying_key.verify(&v.message, &signature).unwrap();

        // 1. Wrong lengths.
        let mut long_key = key_bytes.to_vec();
        long_key.push(0);
        assert_eq!(VerifyingKey::try_from(&key_bytes[..47]), Err(Error::InvalidLength));
        assert_eq!(VerifyingKey::try_from(&long_key[..]), Err(Error::InvalidLength));
        let mut long_signature = signature.0.to_vec();
        long_signature.push(0);
        assert_eq!(
            Signature::try_from(&signature.0[..SIGNATURE_LEN - 1]),
            Err(Error::InvalidLength)
        );
        assert_eq!(Signature::try_from(&long_signature[..]), Err(Error::InvalidLength));

        for bit in 0..8 {
            // 2. A bit flip in each wire section.
            for offset in OFFSETS {
                let mut bad = signature.clone();
                bad.0[offset] ^= 1 << bit;
                assert!(
                    verifying_key.verify(&v.message, &bad).is_err(),
                    "offset {offset}, bit {bit}"
                );
            }
            // 3. A bit flip in `P`, in the root and in the message.
            for offset in [0, 31, 32, 47] {
                let mut bad = key_bytes;
                bad[offset] ^= 1 << bit;
                assert!(VerifyingKey::from(bad).verify(&v.message, &signature).is_err());
            }
            let mut bad = v.message.clone();
            match bad.first_mut() {
                Some(byte) => *byte ^= 1 << bit,
                None => bad.push(0),
            }
            assert!(verifying_key.verify(&bad, &signature).is_err());
        }
    }
}

/// Production signing is randomized, and each signature verifies.
#[test]
fn randomized_signing() {
    let mut rng = TestRng(0);
    let verifying_key = KEY.verifying_key();
    let mut previous = None;
    for len in [0, 1, 63, 64, 65, 1023, 1024, 1025, 5000] {
        let message: Vec<u8> = (0..len).map(|i| (i * 7) as u8).collect();
        let signature = KEY.try_sign_with_rng(&mut rng, &message).unwrap();
        verifying_key.verify(&message, &signature).unwrap();
        let again = KEY.try_sign_with_rng(&mut rng, &message).unwrap();
        assert_ne!(signature, again);
        assert_ne!(Some(&signature), previous.as_ref());
        // The byte encoding round-trips.
        let decoded = Signature::try_from(signature.as_ref()).unwrap();
        assert_eq!(decoded, signature);
        previous = Some(signature);
    }
    let signature = KEY.try_multipart_sign_with_rng(&mut rng, &[b"ab", b"c"]).unwrap();
    verifying_key.verify(b"abc", &signature).unwrap();
}

/// Signing fails closed.
#[test]
fn signing_errors() {
    let v = &vectors()[0];
    let verifying_key = KEY.verifying_key();

    // The generator fails.
    assert!(KEY.try_sign_with_rng(&mut FailRng, b"").is_err());
    assert_eq!(SigningKey::try_generate_from_rng(&mut FailRng).unwrap_err(), Error::Rng);

    // The public seed of the verifying key is not that of the keypair seed.
    let mut bytes = verifying_key.to_bytes();
    bytes[0] ^= 1;
    let result = SigningKey::from_keypair_seed_and_verifying_key(&KEYPAIR_SEED, &bytes.into());
    assert_eq!(result.unwrap_err(), Error::KeyMismatch);

    // The root of the verifying key is not that of the keypair seed.
    let mut bytes = verifying_key.to_bytes();
    bytes[47] ^= 1;
    let key =
        SigningKey::from_keypair_seed_and_verifying_key(&KEYPAIR_SEED, &bytes.into()).unwrap();
    assert_eq!(key.sign_parts(&[&v.message], &v.opt_rand).unwrap_err(), Error::KeyMismatch);

    // Rule C1: the root of the cache is not the root of the verifying key.
    let full = KEY.layer2_cache().unwrap().as_bytes();
    let mut bytes = full[..N * 255].to_vec();
    bytes[0] ^= 1;
    let cache = Layer2Cache::from_bytes(&bytes).unwrap();
    assert_eq!(key_with(None).with_layer2_cache(cache).unwrap_err(), Error::InvalidCache);

    // Rule C2: the cached node above the rebuilt subtree is wrong.
    let leaf = v.slot >> 16;
    let slot_of = |h: u32, u: u32| (1usize << (14 - h)) + u as usize;
    let mut bytes = full[..N * 255].to_vec();
    bytes[N * (slot_of(7, leaf >> 7) - 1)] ^= 1;
    let key = key_with(None).with_layer2_cache(Layer2Cache::from_bytes(&bytes).unwrap()).unwrap();
    assert_eq!(key.sign_parts(&[&v.message], &v.opt_rand).unwrap_err(), Error::InvalidCache);

    // Rule C3: a cached node of the authentication path is wrong.
    let mut bytes = full[..N * 255].to_vec();
    bytes[N * (slot_of(9, (leaf >> 9) ^ 1) - 1)] ^= 1;
    let key = key_with(None).with_layer2_cache(Layer2Cache::from_bytes(&bytes).unwrap()).unwrap();
    assert_eq!(key.sign_parts(&[&v.message], &v.opt_rand).unwrap_err(), Error::SelfCheck);

    // `h_min = 0` has no check of rule C2: the self-check finds a wrong sibling of the leaf.
    let mut bytes = full.to_vec();
    bytes[N * (slot_of(0, leaf ^ 1) - 1)] ^= 1;
    let key = key_with(None).with_layer2_cache(Layer2Cache::from_bytes(&bytes).unwrap()).unwrap();
    assert_eq!(key.sign_parts(&[&v.message], &v.opt_rand).unwrap_err(), Error::SelfCheck);

    // The debug output does not show the secret seed.
    let debug = std::format!("{:?}", *KEY);
    assert!(!debug.contains("sk_seed") && !debug.contains("42, 43"));
}

/// The low-level functions give the results of the key types.
#[test]
fn low_level_functions() {
    let v = &vectors()[1];
    let key_bytes = KEY.verifying_key().to_bytes();
    let expected = KEY.sign_parts(&[&v.message], &v.opt_rand).unwrap();

    // With the full node set, and with the root only.
    let full = KEY.layer2_cache().unwrap().as_layer2();
    let root = [ROOT];
    for layer2 in [full, Layer2::new(&root).unwrap()] {
        let signature = hazmat::sign(&KEYPAIR_SEED, layer2, &[&v.message], &v.opt_rand).unwrap();
        assert_eq!(signature, expected.0);
        hazmat::verify(&key_bytes, &[&v.message], &signature).unwrap();
        assert_eq!(hazmat::verify(&key_bytes, &[b"other"], &signature), Err(VerifyError));
    }

    // `keygen` writes the nodes of the heights `7..=14`.
    let mut nodes = vec![[0; N]; 255];
    hazmat::keygen(&KEYPAIR_SEED, HMin::try_from(7).unwrap(), &mut nodes).unwrap();
    assert_eq!(nodes.as_flattened(), &KEY.layer2_cache().unwrap().as_bytes()[..N * 255]);

    // A wrong root is a layer-2 node that does not agree with the seed.
    let mut bad = root;
    bad[0][0] ^= 1;
    let result =
        hazmat::sign(&KEYPAIR_SEED, Layer2::new(&bad).unwrap(), &[&v.message], &v.opt_rand);
    assert_eq!(result, Err(SignError::Layer2Mismatch));
}
