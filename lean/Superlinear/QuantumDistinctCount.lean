module

public import Superlinear.QuantumRegisterMeasurement
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.OfFn

public section

namespace Superlinear.ExactQuantum

/-- The highest count bit is exactly the distinctness predicate. -/
theorem dedup_length_highBit {α : Type*} [DecidableEq α] {w : ℕ} {words : List α}
    (hlen : words.length = 2 ^ w) : words.dedup.length.testBit w = true ↔ words.Nodup := by
  have hcard : words.dedup.length ≤ 2 ^ w := hlen ▸ words.dedup_sublist.length_le
  rw [List.nodup_iff_length_dedup_eq, hlen]
  constructor
  · intro hn
    exact hcard.antisymm (Nat.ge_two_pow_of_testBit hn)
  · intro he
    rw [he, Nat.testBit_two_pow_self]

end Superlinear.ExactQuantum
