import Blincs.Blake3Instance
import BlincsSecurity.Prims

/-! # The BLAKE3 primitives give 32-byte outputs -/

namespace BlincsSecurity

theorem size_bytesLE : ∀ ws : List Blake3.Word, (Blake3.bytesLE ws).size = 4 * ws.length := by
  intro ws
  show (ws.flatMap _).toArray.size = _
  rw [List.size_toArray]
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega

theorem size_output32 (root : Blake3.Node) : (Blake3.output root 32).size = 32 := by
  unfold Blake3.output
  rw [ByteArray.size_extract, size_bytesLE]
  simp [List.range_succ]

/-- Each output of the BLAKE3 primitives has 32 bytes. -/
theorem blake3Prims_wf : WF Blincs.blake3Prims where
  H_size K B t := by
    show (Blincs.b3Xof32 K B t).size = 32
    unfold Blincs.b3Xof32
    simp only [size_bytesLE, Vector.length_toList]
  D_size K M := size_output32 _

end BlincsSecurity
