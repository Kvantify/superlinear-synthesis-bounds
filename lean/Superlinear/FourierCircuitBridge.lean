import Superlinear.FourierStatement
import OAI.LinearAlgebra.FiniteFourier.Circuit

/-! Translate the append-only set of available coefficient rows into OpenAI's
register-indexed straight-line programs. A free zero is represented by a zero
readout, or by an arbitrary input with coefficient zero in a gate. -/


namespace Superlinear

namespace UpstreamFourier

open OAI.LinearAlgebra.FiniteFourier

private abbrev Register (I : Type*) (n : Nat) := I ⊕ Fin n

private def reads [Semiring K] [DecidableEq I] {n : Nat}
    (p : OAI.LinearAlgebra.FiniteFourier.Program K I n) (r : Readout K (Register I n))
    (f : I → K) : Prop :=
  ∀ i, r.eval (Sum.elim (Pi.single i 1) (p.value (Pi.single i 1))) = f i

private def advance {I : Type*} {n : Nat} : Register I n → Register I (n+1)
  | .inl i => .inl i
  | .inr j => .inr j.succ

private theorem reads_step [Semiring K] [DecidableEq I] {n : Nat}
    {p : OAI.LinearAlgebra.FiniteFourier.Program K I n}
    (g : BinaryGate K (Register I n)) {r : Readout K (Register I n)}
    {f : I → K} (h : reads p r f) : ∃ r', reads (p.step g) r' f := by
  cases r with
  | zero => exact ⟨.zero, h⟩
  | scaled c w =>
    refine ⟨.scaled c (advance w), ?_⟩
    cases w <;> exact h

private noncomputable def operand [Zero K] [Nonempty I] {n : Nat} :
    Readout K (Register I n) → K × Register I n
  | .zero => (0, .inl (Classical.choice ‹Nonempty I›))
  | .scaled c w => (c, w)

private theorem operand_eval [Semiring K] [Nonempty I] {n : Nat}
    (r : Readout K (Register I n)) (v : Register I n → K) :
    (operand r).1 * v (operand r).2 = r.eval v := by
  cases r <;> simp [operand, Readout.eval]

private theorem register_program [Nonempty I] [DecidableEq I] {n : Nat}
    {wires : Set (I → F₄)}
    (p : Superlinear.Program (WeightedGate F₄) (insert 0 (Set.range fieldInput)) n wires) :
    ∃ q : OAI.LinearAlgebra.FiniteFourier.Program F₄ I n,
      ∀ a ∈ wires, ∃ r, reads q r a := by
  induction p with
  | start =>
    refine ⟨.nil, fun a ha => ?_⟩
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
    · exact ⟨.zero, fun _ => rfl⟩
    · refine ⟨.scaled 1 (.inl i), fun j => ?_⟩
      change 1 * (Pi.single j (1 : F₄) : I → F₄) i = fieldInput i j
      by_cases h : i = j <;> simp [h, fieldInput]
  | @step n wires a b c p ha hb hgate ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨ra, hra⟩ := hq a ha
    obtain ⟨rb, hrb⟩ := hq b hb
    obtain ⟨x, y, eq⟩ := hgate
    let g : BinaryGate F₄ (Register I n) :=
      ⟨(operand ra).2, (operand rb).2, x * (operand ra).1, y * (operand rb).1⟩
    refine ⟨q.step g, fun w hw => ?_⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · refine ⟨.scaled 1 (.inr 0), fun j => ?_⟩
      change 1 * g.eval (Sum.elim (Pi.single j (1 : F₄) : I → F₄) (q.value (Pi.single j 1))) = _
      simp only [one_mul, BinaryGate.eval, g, mul_assoc, operand_eval, hra j, hrb j]
      exact (congrFun eq j).symm
    · obtain ⟨r, hr⟩ := hq w hw
      exact reads_step g hr

/-- The translation preserves the original gate budget. -/
theorem realizable [DecidableEq I] [Nonempty I] {A : Matrix O I F₄} {s : Nat}
    (h : WeightedWithin A s) : RealizableAtMost A s := by
  classical
  obtain ⟨n, hn, wires, p, hw⟩ := h
  obtain ⟨q, hq⟩ := register_program p
  choose r hr using fun i => hq (A i) (hw i)
  refine ⟨n, hn, ⟨q, r⟩, ?_⟩
  apply Matrix.ext
  intro o i
  rw [Circuit.matrix_apply]
  exact hr o i

end UpstreamFourier

end Superlinear
