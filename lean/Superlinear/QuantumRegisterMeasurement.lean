module

public import Superlinear.QuantumLocalLayers
import Mathlib.Tactic.Linarith

public section

namespace Superlinear.ExactQuantum
open scoped Kronecker

variable {ι : Type*} {library : ι → Gate} {n : ℕ}

theorem extend_unitary (g : Placement library n) (A : Operator (library g.symbol).arity ℂ)
    (hA : A ∈ unitary _) : extend g A ∈ unitary _ := by
  classical
  let e := Matrix.reindexAlgEquiv ℂ ℂ (splitBasis g)
  rcases Unitary.mem_iff.mp hA with ⟨hl, hr⟩
  apply Unitary.mem_iff.mpr
  constructor <;> apply e.injective
  all_goals
    simp only [map_mul, map_one, e, Matrix.coe_reindexAlgEquiv, Matrix.star_eq_conjTranspose,
      ← Matrix.conjTranspose_reindex, reindex_extend, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, mul_one]
    first
    | rw [← Matrix.star_eq_conjTranspose, hl, Matrix.one_kronecker_one]
    | rw [← Matrix.star_eq_conjTranspose, hr, Matrix.one_kronecker_one]

theorem circuitMatrix_unitary (C : Circuit library n) :
    circuitMatrix (fun s => (library s).matrix) C ∈ unitary _ := by
  induction C with
  | nil => exact (unitary _).one_mem
  | cons g C ih => exact (unitary _).mul_mem ih (extend_unitary _ _ (library g.symbol).unitary_matrix)

/-- The probability of a computational-basis outcome before marginalizing any qubits. -/
@[expose] noncomputable def outcomeWeight (C : Circuit library n) (x y : Basis n) : ℝ :=
  Complex.normSq (circuitMatrix (fun s => (library s).matrix) C y x)

theorem outcomeWeight_nonneg (C : Circuit library n) (x y : Basis n) :
    0 ≤ outcomeWeight C x y := Complex.normSq_nonneg _

theorem outcomeWeight_total (C : Circuit library n) (x : Basis n) :
    ∑ y, outcomeWeight C x y = 1 := by
  classical
  let A := circuitMatrix (fun s => (library s).matrix) C
  have hA : star A * A = (1 : Operator n ℂ) := Unitary.star_mul_self_of_mem (circuitMatrix_unitary C)
  have h := congrArg (fun M : Operator n ℂ => M x x) hA
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_one, outcomeWeight, ← Complex.mul_conj]
  simpa only [A, mul_comm, starRingEnd_apply] using h

/-- Probability of the specified joint computational-basis readout. -/
@[expose] noncomputable def registerProbability {α : Type*} (C : Circuit library n) (x : Basis n)
    (out : α ↪ Fin n) (v : α → Bool) : ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y : Basis n => y ∘ out = v), outcomeWeight C x y

theorem outcomeWeight_zero_of_exact {α : Type*} (C : Circuit library n) (x : Basis n)
    (out : α ↪ Fin n) (v : α → Bool) (h : registerProbability C x out v = 1)
    (y : Basis n) (hy : y ∘ out ≠ v) : outcomeWeight C x y = 0 := by
  classical
  let s := Finset.univ.filter (fun z : Basis n => z ∘ out = v)
  have hys : y ∉ s := by simpa [s] using hy
  have hle : ∑ z ∈ insert y s, outcomeWeight C x z ≤ ∑ z, outcomeWeight C x z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => outcomeWeight_nonneg C x z)
  rw [Finset.sum_insert hys, outcomeWeight_total] at hle
  change ∑ z ∈ s, outcomeWeight C x z = 1 at h
  linarith [outcomeWeight_nonneg C x y]

theorem acceptance_eq_register_bit {α : Type*} (C : Circuit library n) (x : Basis n)
    (out : α ↪ Fin n) (v : α → Bool) (j : α) (h : registerProbability C x out v = 1) :
    acceptance C (out j) x = if v j then 1 else 0 := by
  classical
  have hsum : (∑ y : Basis n, if y (out j) then outcomeWeight C x y else 0) =
      ∑ y : Basis n, if v j then outcomeWeight C x y else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∘ out = v
    · have hbit := congrFun hy j
      change y (out j) = v j at hbit
      rw [hbit]
    · simp [outcomeWeight_zero_of_exact C x out v h y hy]
  change (∑ y : Basis n, if y (out j) then outcomeWeight C x y else 0) = _
  rw [hsum]
  cases v j <;> simp [outcomeWeight_total]

/-- An exact decision circuit accepts precisely the inputs on which the predicate holds. -/
@[expose] def Decides {α : Type*} (C : Circuit library n) (input : α ↪ Fin n) (out : Fin n)
    (f : (α → Bool) → Prop) : Prop :=
  ∀ x, acceptance C out (prepare0 input x) = @ite ℝ (f x) (Classical.propDecidable _) 1 0

/-- If a readout is exact, any bit of its representation is itself an exact decision output. -/
theorem decides_register_bit {α β : Type*} (C : Circuit library n)
    (input : α ↪ Fin n) (out : β ↪ Fin n) (f : (α → Bool) → β → Bool) (j : β)
    (h : ∀ x, registerProbability C (prepare0 input x) out (f x) = 1) :
    Decides C input (out j) (fun x => f x j = true) :=
  fun x => by
    have hb := acceptance_eq_register_bit C _ out (f x) j (h x)
    change acceptance C (out j) (prepare0 input x) = @ite ℝ (f x j = true) (Classical.propDecidable _) 1 0
    cases he : f x j <;> simp [he] at hb ⊢ <;> exact hb

end Superlinear.ExactQuantum
