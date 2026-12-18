import Blincs.Prims
import SlincsV2Capped

/-! # Byte strings of the two levels

Level 2 uses `ByteArray`. Level 1 uses `Bytes k`, a list of `k` bytes. The function `ba` gives the
byte string of a Level 1 value. The function `sl` gives the Level 1 value of a slice. -/

namespace BlincsSecurity
open SlincsV2EndToEnd SlincsV2Prob

/-- The byte string that holds the bytes of a list. -/
def ofList (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- The byte string of a Level 1 fixed-length value. -/
def ba {k : Nat} (x : Bytes k) : ByteArray := ofList x.val

@[simp] theorem data_ofList (l : List UInt8) : (ofList l).data.toList = l := rfl
@[simp] theorem data_ba {k : Nat} (x : Bytes k) : (ba x).data.toList = x.val := rfl
@[simp] theorem ofList_data (b : ByteArray) : ofList b.data.toList = b := rfl
theorem length_data (b : ByteArray) : b.data.toList.length = b.size := by
  rw [Array.length_toList]; rfl

@[simp] theorem size_ba {k : Nat} (x : Bytes k) : (ba x).size = k := by
  rw [← length_data, data_ba, x.property]

theorem ba_inj {k : Nat} {x y : Bytes k} (h : ba x = ba y) : x = y :=
  Subtype.ext (by simpa using congrArg (fun b => b.data.toList) h)

theorem toList_append (a b : ByteArray) : (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp

theorem toList_extract (b : ByteArray) (i j : Nat) :
    (b.extract i j).data.toList = (b.data.toList.drop i).take (j - i) := by
  simp

private theorem toList_loop (b : ByteArray) (n i : Nat) (r : List UInt8) (hn : n = b.size - i)
    (hi : i ≤ b.size) : ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  induction n generalizing i r with
  | zero =>
    unfold ByteArray.toList.loop
    have : ¬ i < b.size := by omega
    have hd : b.data.toList.drop i = [] := List.drop_eq_nil_of_le (by rw [length_data]; omega)
    simp [this, hd]
  | succ n ih =>
    unfold ByteArray.toList.loop
    have hlt : i < b.size := by omega
    have hlt' : i < b.data.toList.length := by rw [length_data]; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) _ (by omega) (by omega), List.drop_eq_getElem_cons hlt']
    have : b.get! i = b.data.toList[i] := by
      show b.data[i]! = _
      rw [getElem!_pos b.data i hlt, Array.getElem_toList]
    simp [this]

/-- `ByteArray.toList` gives the list of the bytes. -/
theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  simpa [ByteArray.toList] using toList_loop b b.size 0 [] rfl (Nat.zero_le _)

/-- The Level 2 little-endian integer is the Level 1 little-endian integer. -/
theorem leNat_eq (b : ByteArray) : Blincs.leNat b = bytesToNatLE b.data.toList := by
  rw [Blincs.leNat, toList_eq]
  induction b.data.toList with
  | nil => rfl
  | cons x xs ih => simp [bytesToNatLE, ih]

/-- The Level 1 value of the `m` bytes of `b` at offset `off`. -/
def sl (b : ByteArray) (off m : Nat) (h : off + m ≤ b.size) : Bytes m :=
  sliceBytes b.data.toList off m (by rw [length_data]; exact h)

theorem extract_eq_ba (b : ByteArray) (off m e : Nat) (he : e = off + m) (h : off + m ≤ b.size) :
    b.extract off e = ba (sl b off m h) := by
  subst he
  apply ByteArray.ext
  apply Array.ext'
  rw [toList_extract]
  simp [sl, sliceBytes, ba, ofList]

theorem sl_congr (b : ByteArray) {off off' m : Nat} (e : off = off') (h : off + m ≤ b.size) :
    sl b off m h = sl b off' m (e ▸ h) := by subst e; rfl

end BlincsSecurity
