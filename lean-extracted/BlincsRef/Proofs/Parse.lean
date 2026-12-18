import BlincsRef.Funs
import Blincs.Message

/-! # `digest::parse` agrees with `Parse` of the specification

The Rust function is `parse` in `src/digest.rs`. The specification function is `Blincs.parse` in
`lean/Blincs/Message.lean`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- The byte string of the specification that has the bytes of a Rust byte array. -/
def bytesOf {n : Usize} (x : Array U8 n) : ByteArray :=
  ⟨(x.val.map fun b => UInt8.ofNat b.val).toArray⟩

/-- The little-endian integer that a list of bytes encodes. -/
def leVal (l : List U8) : Nat := l.foldr (fun b acc => b.val + 256 * acc) 0

theorem toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  have hsize : bs.size = bs.data.toList.length := by simp
  induction hk : bs.size - i using Nat.strong_induction_on generalizing i r with
  | _ k ih =>
    unfold ByteArray.toList.loop
    split
    · rename_i h
      rw [ih _ (by omega) (i + 1) _ rfl]
      have hi : i < bs.data.toList.length := by omega
      rw [List.drop_eq_getElem_cons hi]
      have hg : bs.get! i = bs.data.toList[i] := by
        have hi' : i < bs.data.size := by simpa using hi
        simp only [ByteArray.get!, Array.getElem_toList]
        exact getElem!_pos bs.data i hi'
      simp [hg]
    · rename_i h
      have hi : bs.data.toList.length ≤ i := by omega
      simp [List.drop_eq_nil_of_le hi]

theorem leNat_bytesOf {n : Usize} (x : Array U8 n) :
    Blincs.leNat (bytesOf x) = leVal x.val := by
  simp only [Blincs.leNat, ByteArray.toList, toList_loop, bytesOf, leVal]
  simp
  induction x.val with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem leVal_drop (l : List U8) (k : Nat) : leVal l / 256 ^ k = leVal (l.drop k) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [leVal]
    | cons b l =>
      have hb : b.val < 256 := by scalar_tac
      rw [List.drop_succ_cons, ← ih l, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      congr 1
      simp only [leVal, List.foldr_cons]
      omega

theorem leVal_lt (l : List U8) : leVal l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leVal]
  | cons b l ih =>
    have hb : b.val < 256 := by scalar_tac
    simp only [leVal, List.foldr_cons, List.length_cons] at ih ⊢
    rw [show 8 * (l.length + 1) = 8 * l.length + 8 by omega, Nat.pow_add]
    omega

theorem or_shift_eq (b v P : Nat) (hb : b < 256) (hv : v < P) :
    (b % (256 * P)) ||| ((v % (256 * P)) <<< 8 % (256 * P)) = b + 256 * v := by
  have h1 : b % (256 * P) = b := Nat.mod_eq_of_lt (by omega)
  have h2 : v % (256 * P) = v := Nat.mod_eq_of_lt (by omega)
  have h3 : v <<< 8 = 256 * v := by simp [Nat.shiftLeft_eq, Nat.mul_comm]
  have h4 : 256 * v % (256 * P) = 256 * v := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3, h4, Nat.or_comm, ← h3, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb), h3]
  omega

theorem fromLEBytes_toNat (l : List U8) :
    (BitVec.fromLEBytes (l.map U8.bv)).toNat = leVal l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b.val < 256 := by scalar_tac
    have hl := leVal_lt l
    have e : BitVec.fromLEBytes (List.map U8.bv (b :: l)) =
        BitVec.setWidth _ b.bv ||| ((BitVec.fromLEBytes (l.map U8.bv)).setWidth _ <<< 8) := rfl
    have hP : (2 : Nat) ^ (8 * (List.map U8.bv (b :: l)).length) = 256 * 2 ^ (8 * l.length) := by
      simp only [List.length_map, List.length_cons]
      rw [show 8 * (l.length + 1) = 8 + 8 * l.length by omega, Nat.pow_add]
    rw [e, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      ih, hP]
    exact or_shift_eq b.val (leVal l) _ hb hl

/-- The value of `u32::from_le_bytes`. -/
theorem from_le_bytes_val (a : Array U8 4#usize) (w : U32)
    (h : w.bv = BitVec.cast (by simp) (BitVec.fromLEBytes (List.map U8.bv a.val))) :
    w.val = leVal a.val := by
  rw [← fromLEBytes_toNat]
  show w.bv.toNat = _
  rw [h, BitVec.toNat_cast]

theorem and_mask30 (n : Nat) : n &&& 1073741823 = n % 2 ^ 30 :=
  Nat.and_two_pow_sub_one_eq_mod n 30

theorem and_2047 (n : Nat) : n &&& 2047 = n % 2048 := Nat.and_two_pow_sub_one_eq_mod n 11

/-- The closure of `parse` gives the 11-bit field `j` of the little-endian integer. -/
theorem parse_closure_spec (x : Array U8 32#usize) (j : Usize) (hj : j.val < 16) :
    digest.parse.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut x j
      ⦃ v c => v.val = leVal x.val / 2 ^ (11 * j.val) % 2048 ∧ c = x ⦄ := by
  unfold digest.parse.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  step*
  have hw : window.val = i.val + 256 * i2.val + 65536 * i4.val := by
    rw [from_le_bytes_val _ _ window_post]
    simp [leVal]
    omega
  have hlen : x.val.length = 32 := by simp
  have hdrop : x.val.drop byte.val = i :: i2 :: i4 :: x.val.drop (byte.val + 3) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega)]
    simp [*]
  have hsplit : leVal x.val / 2 ^ (11 * j.val) = leVal x.val / 256 ^ byte.val / 2 ^ i5.val := by
    rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, ← Nat.pow_add]
    congr 2
    omega
  have hr : i5.val < 8 := by omega
  rw [hsplit, leVal_drop, hdrop, i7_post, UScalar.val_and, i6_post]
  simp only [leVal, List.foldr_cons, Nat.shiftRight_eq_div_pow]
  generalize List.foldr (fun (b : U8) acc => b.val + 256 * acc) 0 (x.val.drop (byte.val + 3)) = T
  have h0 : i.val < 256 := by scalar_tac
  have h2 : i2.val < 256 := by scalar_tac
  have h4 : i4.val < 256 := by scalar_tac
  rw [hw]
  generalize i5.val = r at hr ⊢
  simp only [show (2047#u32 : U32).val = 2047 by rfl, and_2047]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  all_goals omega

/-- `digest::parse` returns a value for each input. The leaves and the slot are equal to the
result of `Parse` of the specification on the same bytes. -/
@[step]
theorem digest.parse.spec (x : Array U8 32#usize) :
    digest.parse x ⦃ s =>
      s.leaves.val.map (·.val) = (Blincs.parse (bytesOf x)).1 ∧
      s.slot.val = (Blincs.parse (bytesOf x)).2 ⦄ := by
  unfold digest.parse
  step with core.array.from_fn.spec_stateless_getElem! _ _ _
    (fun j (v : U32) => v.val = leVal x.val / 2 ^ (11 * j) % 2048)
  · intro j hj
    exact parse_closure_spec x j (by simpa using hj)
  step*
  have hs : (bytesOf x).size = 32 := by
    show (bytesOf x).data.size = 32
    simp [bytesOf]
  have hN : Blincs.leNat ((bytesOf x).extract 0 32) = leVal x.val := by
    have he := ByteArray.extract_zero_size (b := bytesOf x)
    rw [hs] at he
    rw [he, leNat_bytesOf]
  have hlen : x.val.length = 32 := by simp
  simp only [Blincs.parse, hN]
  constructor
  · apply List.ext_getElem
    · simp
    · intro n h1 h2
      have hn : n < 16 := by simpa using h1
      have h := leaves_post n hn
      rw [Array.getElem!_Nat_eq, getElem!_pos leaves.val n (by simpa using hn)] at h
      simp [h]
  · have hdrop : x.val.drop 22 = i :: i1 :: i2 :: i3 :: x.val.drop 26 := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      simp [*]
    have hw := from_le_bytes_val _ _ i4_post
    rw [show (2 : Nat) ^ 176 = 256 ^ 22 by rfl, leVal_drop, hdrop, slot_post, UScalar.val_and, hw]
    simp only [leVal, List.foldr_cons, Array.make_val, List.foldr_nil,
      show (1073741823#u32 : U32).val = 1073741823 by rfl, and_mask30]
    have h0 : i.val < 256 := by scalar_tac
    have h1 : i1.val < 256 := by scalar_tac
    have h2 : i2.val < 256 := by scalar_tac
    have h3 : i3.val < 256 := by scalar_tac
    omega

end blincs_ref
