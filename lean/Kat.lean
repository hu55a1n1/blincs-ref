import Blincs

/-! # KAT runner

Checks the executable spec against the conformance values of spec section 6 (Tables 8 to 12 and
the negative suite of section 6.3).

    lake exe kat            all checks
    lake exe kat --quick    the checks that do not use the layer-2 tree
    lake exe kat --uncached all checks, and one `Sign_internal` call with no cache -/

open Blincs

def hexByte (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  s!"{d[b.toNat / 16]!}{d[b.toNat % 16]!}"

def hex (b : ByteArray) : String := String.join (b.toList.map hexByte)

def unhex (s : String) : ByteArray :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  ⟨Array.ofFn (n := cs.size / 2) fun i => (16 * digit cs[2 * i.val]! + digit cs[2 * i.val + 1]!).toUInt8⟩

/-- The bytes `start, start + 1, ..` reduced mod `m`, `len` bytes. -/
def ramp (start len : Nat) (m : Nat := 256) : ByteArray :=
  ⟨Array.ofFn (n := len) fun i => ((start + i.val) % m).toUInt8⟩

def flipBit (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b[i]! ^^^ 1)

abbrev Run := StateT Nat IO

/-- Print one pass/fail line. Count the failure. -/
def check (name : String) (ok : Bool) (detail : String := "") : Run Unit := do
  if ok then IO.println s!"PASS {name}"
  else
    IO.println s!"FAIL {name} {detail}"
    modify (· + 1)

def checkHex (name : String) (got : ByteArray) (want : String) : Run Unit :=
  check name (hex got = want) s!"got {hex got} want {want}"

def checkNat (name : String) (got want : Nat) : Run Unit :=
  check name (got = want) s!"got {got} want {want}"

def timed {α} (name : String) (f : Unit → α) : Run α := do
  let t0 ← IO.monoMsNow
  let a := f ()
  IO.println s!"TIME {name}: {(← IO.monoMsNow) - t0} ms"
  pure a

def p := blake3Prims

/-! ## Table 8 fixtures -/
def kDom := ramp 0x00 32
def kMsg := ramp 0x80 32
def b16 := ramp 0x10 16
def b32 := ramp 0x20 32
def b64 := ramp 0x40 64
def m3 := unhex "0080ff"
def e := ByteArray.empty

/-- Table 9: name, tweak from the packing function, expected tweak, input, expected output. -/
def domainKats : List (String × Nat × Nat × ByteArray × String) := [
  ("0x1 K_MSG", tKMsg, 0x040000000000000, b32, "bc866d89dfd71cad0307095927a3854ec716c3f9ff4ce48db1fb760736bf9dae"),
  ("0x2 H_MSG_FIN", tHMsgFin, 0x080000000000000, b32, "8e571ff302a8c4a8491649ba71e0584bc4128da5c90810382d809a20026ae6de"),
  ("0x3 KDF_SALT", tKdfSalt, 0x0c0000000000000, b32, "99ea67658adaee14afcb9c372963a1f63ed278dbc3b3a94f76e5248338153e17"),
  ("0x4 FORS_PRF", tFprf 0x12345678 5 600, 0x100048d159e1658, e, "731f6d23bfc8b03f1bf46e0f7f036f46ea8ebb2ffab29e63ec15cfd5d8ad714b"),
  ("0x5 FORS_LEAF", tLeaf 0x12345678 5 1234, 0x140091a2b3c2cd2, b16, "cd38e1a52ba3d95a64e7746f1b6c1e12"),
  ("0x6 FORS_NODE", tFnode 0x12345678 5 3 77, 0x18091a2b3c2984d, b32, "70fff0e0a07a8043902abae6070376da"),
  ("0x7 FORS_QUAD", tFq 0x12345678 0 2, 0x1c0000123456782, b64, "ef14ca06c1e3f1775689b9ca9f72f295"),
  ("0x8 WOTS_PRF", tWprf 1 1000 123 23, 0x20002001f400f77, e, "d164957d3a9be6515a2eeeafbaf9fbfb11b6dfb63dd2c977dc86315550b06031"),
  ("0x9 WOTS_CHAIN", tWch 1 1000 123 42 2, 0x2401000fa007baa, b16, "4b2812f5b3353c02498d36d1fce930a9"),
  ("0xA WOTS_QUAD", tWq 1 1000 123 1 3, 0x28004003e801ed3, b64, "f0bfdd11ab4513e2783c5162bd481d97"),
  ("0xB HT_NODE", tHt 2 0 4 500, 0x2c00200000101f4, b32, "adb5e018c375c84bea22ee61cdff95c5"),
  ("0xC SK_PRF", tSkPrf, 0x300000000000000, b32, "7635fb6835c3ecc3608e18ddd3e0ce667d260f9d8ee5172e04b87e93ac076a44")]

/-- Table 10: message length and expected `B3Keyed(K_dom, M(len))`. -/
def chunkKats : List (Nat × String) := [
  (0, "73492b19995d71cdb1e9d74decc09809eb732f1b00bc95c27cb15f9dd4d6478f"),
  (64, "cfaf838ff320e0d87301dcba02b1a4bb397d65119f57403df2817a51d4025f9b"),
  (65, "d8a45528bfa93a0d9b7bf4c840b68f64af0b9ad3d0bbd6c1421c2a4cf1cdf3b4"),
  (1024, "f45a9249a627fdf1fcf13c0e6376f6a9a9b2056d6e1b5693a4b119a3453665f9"),
  (1025, "82223147a9b804a0c3f9a921b8d8aee250d1a51bb76be72152e6d5e8f27349b3")]

def wotsKat : List Nat :=
  [1,0,0,0,1,0,2,0,3,3,1,3,3,1,1,2, 1,4,4,0,3,0,2,1,0,0,1,3,2,4,1,2,
   0,0,0,2,1,0,2,4,1,2,0,0,4,0,0,0, 4,3,2,1,0,3,0,0,1,2,0,3,2,2,1,0]

/-! ## Tables 11 and 12 -/
structure Vec where
  name : String
  M : ByteArray
  optRand : ByteArray
  R : String
  dMsg : String
  X : String
  J : Nat
  xs : List Nat
  vals : List String
  sigHash : String
  deriving Inhabited

def vecs : List Vec := [
  { name := "vec0", M := e, optRand := ramp 0x35 32,
    R := "f7262d9cbf12f3a2bb9e56d386cdaf1262dbc1f6694a575459e07ce2be7278d7",
    dMsg := "d50f695ddd5e965b19dd13dd0a9320a640bef471ee44f71858ad822794ab952b",
    X := "e1eb74ff280ac6b718881dff4363bf6f9f9ac02b0782e5267f4dc31ec431e209",
    J := 226436837,
    xs := [993, 1693, 1021, 1300, 1120, 367, 518, 236, 1023, 1128, 1789, 1975, 425, 1921, 458, 1040],
    vals := ["f45900c156741bd4db09bcd4f1ad7785", "9c4296561ec1c119c72c65696f6c1bca",
             "092f879f08e91c9234bf12e5395450f9"],
    sigHash := "387128a54c093f9b335ad3e127cf64e1626311b2ecede47ba61486a9cd26ca76" },
  { name := "vec1", M := "BLINCS-128 SLINCS-v2 vectors".toUTF8, optRand := ramp 0x6a 32,
    R := "e6aed7076eda819fa23d563707e0c1b4aec00313e94fa07183c89cbc9104ff04",
    dMsg := "ad6c0ed6295ccd9ded8ced20314115d4303ae50e3c6d10ca103c2132bab9ea8d",
    X := "348307556197c9ef6631ac0d78f609fc048b029eea30d1ea4a8d207bd1c7a754",
    J := 223013585,
    xs := [820, 240, 1364, 944, 1177, 1503, 1113, 1377, 13, 1743, 39, 638, 176, 1029, 679, 391],
    vals := ["de3fcdf7d2efabc70c59f9478f157faf", "6bf5f4c4bd244f4295f54e3c9ef3f626",
             "f68a895e4d320afc3f8144042302fb4a"],
    sigHash := "6c9e9a2cd0d0525cc8de9012fce8287ee20133d09d517759fe98aa88bff121df" },
  { name := "vec2", M := ⟨Array.replicate 1025 0xee⟩, optRand := ramp 0x9f 32,
    R := "cacb6a00fa0517f448757af2564f30ecda8a2305f79274fa734a35c5a5cff373",
    dMsg := "1e59987349527d21b17ac8c759d34e5aaba332d2a37fadedb0663455db25ffaf",
    X := "5ba442035f918edc05b96917ffdc784c84a12f1851a0305e9d4c5178ad87cb0c",
    J := 211639856,
    xs := [1115, 84, 1037, 175, 233, 953, 1601, 845, 1815, 927, 483, 550, 536, 95, 1094, 1282],
    vals := ["ba737d454218fff21ed70160493d006e", "62c6dff6e01ee0b650591439c976e07e",
             "1b5eeeeadaa8d699cbc7fe0e65d5409e"],
    sigHash := "57f2d03da6903407983a4a7b10c7a0108d760258a24e5f16c7ccfe456398353a" }]

def skSeed := ramp 0x2a 32
def pubP := ramp 0xa0 32
def rootHex := "6f0a0da6f408a013220ab7bbba9c00bb"

/-- Section 6.3: the wire offsets of the single-bit flips. -/
def flipOffsets : List Nat :=
  [0, 15, 31, 32, 47, 48, 223, 224, 1500, 3103, 3104, 4127, 4128, 4255, 4256, 5279, 5280, 5407,
   5408, 6431, 6432, 6655]

/-- Section 6.3: the 29 negative cases of one vector. Each entry is a name and the verify result. -/
def negatives (PK M sig : ByteArray) : List (String × Bool) :=
  let zero : ByteArray := ⟨#[0]⟩
  [("PK 47 bytes", verify p (PK.extract 0 47) M sig),
   ("PK 49 bytes", verify p (PK ++ zero) M sig),
   ("sig 6655 bytes", verify p PK M (sig.extract 0 6655)),
   ("sig 6657 bytes", verify p PK M (sig ++ zero))]
  ++ flipOffsets.map (fun o => (s!"sig bit flip at byte {o}", verify p PK M (flipBit sig o)))
  ++ [("P bit flip", verify p (flipBit PK 0) M sig),
      ("root bit flip", verify p (flipBit PK 32) M sig),
      ("M changed", verify p PK (if M.size = 0 then zero else flipBit M 0) sig)]

def primitiveKats : Run Unit := do
  checkHex "BLAKE3 hash of the empty input" (Blake3.hash e)
    "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
  for (name, t, tWant, input, out) in domainKats do
    checkNat s!"table9 {name} tweak" t tWant
    checkHex s!"table9 {name} output" ((p.H kDom input t).extract 0 (out.length / 2)) out
  checkHex "table9 raw H_SALT" (p.D kDom m3) "48c200b12b14e46f77a8782ba8e544dced3be3451dc9156c03e2a2771b68590f"
  checkHex "table9 raw H_MSG" (p.D kMsg m3) "19202c8b034aceebce1725c1838708c69c5159d341fd22c74b9a8170bf059536"
  for (len, out) in chunkKats do
    checkHex s!"table10 B3Keyed len {len}" (p.D kDom (ramp 0 len 251)) out
  let v := wotsMtUnrank (unhex "00112233445566778899aabbccddeeff")
  check "WOTS-MT unrank KAT" (v.toList = wotsKat) s!"got {v}"
  check "WOTS-MT unrank digit sum 89" (v.toList.sum = 89)

/-- The intermediate values of one vector. These checks do not use the layer-2 tree. -/
def transcriptKats (v : Vec) : Run Unit := do
  let (xs, J) := parse (unhex v.X)
  checkNat s!"{v.name} Parse J" J v.J
  check s!"{v.name} Parse x" (xs = v.xs) s!"got {xs}"
  let R := salt p skSeed pubP v.optRand v.M
  checkHex s!"{v.name} R" R v.R
  checkHex s!"{v.name} D_msg" (dMsg p pubP R v.M) v.dMsg
  let X := hMsg p pubP R v.M
  checkHex s!"{v.name} X" X v.X
  let (xs, J) := parse X
  let (_, vals, _) ← timed s!"{v.name} FORS and layers 0, 1" (fun _ => signLower p skSeed pubP xs J)
  for (got, want) in vals.zip v.vals, i in [0:3] do
    checkHex s!"{v.name} val{i}" got want

def fullKats (uncached : Bool) : Run Unit := do
  let seed := skSeed ++ pubP
  let some (PK, cache) ← timed "KeyGen_internal" (fun _ => keyGenInternal p seed)
    | check "KeyGen_internal result" false
  checkHex "KeyGen PK" PK (hex pubP ++ rootHex)
  checkNat "KeyGen cache size" cache.size 524272
  checkHex "layer-2 leaf 0" (node16 cache (topHeapSlot 0 0 - 1)) "f3025ad3886386d2f266cb5bcc1de0d0"
  checkHex "layer-2 leaf 1" (node16 cache (topHeapSlot 0 1 - 1)) "8227d7f6e72a1ada06479a310f1d82db"
  for v in vecs do
    let sig? ← timed s!"{v.name} Sign_internal hmin=0" (fun _ => signInternal p seed PK v.optRand v.M (some cache))
    let some sig := sig? | check s!"{v.name} Sign_internal result" false
    checkNat s!"{v.name} signature size" sig.size 6656
    checkHex s!"{v.name} BLAKE3(sig)" (Blake3.hash sig) v.sigHash
    let ok ← timed s!"{v.name} Verify" (fun _ => verify p PK v.M sig)
    check s!"{v.name} Verify accepts" ok
    for (name, res) in negatives PK v.M sig do
      check s!"{v.name} Verify rejects: {name}" (!res)
    for hmin in [1, 5, 7] do
      let pruned := cache.extract 0 (16 * (2 ^ (15 - hmin) - 1))
      check s!"{v.name} Sign_internal hmin={hmin} gives the same signature"
        (signInternal p seed PK v.optRand v.M (some pruned) == some sig)
  let v := vecs[0]!
  check "Sign_internal rejects a cache with a wrong length"
    (signInternal p seed PK v.optRand v.M (some (cache.extract 0 100))).isNone
  check "Sign_internal rejects a cache with a wrong root (C1)"
    (signInternal p seed PK v.optRand v.M (some (flipBit cache 0))).isNone
  -- A wrong node in the cache: the leaf of layer 2 is `J >> 16`.
  let leaf2 := v.J >>> 16
  let pruned := cache.extract 0 (16 * (2 ^ (15 - 7) - 1))
  let badNode (c : ByteArray) (h u : Nat) := flipBit c (16 * (topHeapSlot h u - 1))
  check "Sign_internal rejects a wrong cached node above the rebuilt subtree (C2)"
    (signInternal p seed PK v.optRand v.M (some (badNode pruned 7 (leaf2 >>> 7)))).isNone
  check "Sign_internal rejects a wrong cached node of the path (C3)"
    (signInternal p seed PK v.optRand v.M (some (badNode pruned 9 ((leaf2 >>> 9) ^^^ 1)))).isNone
  check "Sign_internal rejects a wrong cached sibling of the leaf, hmin=0 (C3)"
    (signInternal p seed PK v.optRand v.M (some (badNode cache 0 (leaf2 ^^^ 1)))).isNone
  check "Sign_internal rejects a PK with a different P"
    (signInternal p seed (flipBit PK 0) v.optRand v.M (some cache)).isNone
  if uncached then
    let sig? ← timed "vec0 Sign_internal uncached" (fun _ => signInternal p seed PK v.optRand v.M)
    check "vec0 Sign_internal uncached BLAKE3(sig)" ((sig?.map fun s => hex (Blake3.hash s)) == some v.sigHash)

def main (args : List String) : IO UInt32 := do
  let run : Run Unit := do
    primitiveKats
    for v in vecs do transcriptKats v
    unless args.contains "--quick" do fullKats (args.contains "--uncached")
  let (_, fails) ← run.run 0
  IO.println (if fails = 0 then "ALL CHECKS PASSED" else s!"{fails} CHECKS FAILED")
  pure (if fails = 0 then 0 else 1)
