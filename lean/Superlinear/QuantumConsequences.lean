import Superlinear.QuantumSorting

namespace Superlinear.ExactQuantum
open Filter OAI.LinearAlgebra.MatrixExponent

/-- When CNOT is the only multiqubit primitive, the charged-gate count is its count. -/
theorem cnotCount_eq {ι : Type*} [DecidableEq ι] {library : ι → Gate} {n : ℕ} (C : Circuit library n)
    (cnot : ι) (h : ∀ s, 2 ≤ (library s).arity ↔ s = cnot) : cnotCount C cnot = multiGateCount C := by
  simp only [cnotCount, multiGateCount, h]

/-- In particular, this applies to the H, S, T, CNOT library. -/
theorem exact_distinctness_cnot_lower_bound {ι : Type*} [Finite ι] [DecidableEq ι] (library : ι → Gate)
    (cnot : ι) (h : ∀ s, 2 ≤ (library s).arity ↔ s = cnot)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : slots (lists w 1) ↪ Fin n)
        (out : Fin n), Decides C input out (bundleDistinct w) → quantumLowerBound w c σ (cnotCount C cnot) := by
  simpa only [cnotCount_eq _ cnot h] using exact_distinctness_lower_bound library hvol

theorem exact_sorting_cnot_lower_bound {ι : Type*} [Finite ι] [DecidableEq ι] (library : ι → Gate)
    (cnot : ι) (h : ∀ s, 2 ≤ (library s).arity ↔ s = cnot)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input out : slots (lists w 1) ↪ Fin n),
        Sorts w C input out → quantumLowerBound w c σ (cnotCount C cnot) := by
  simpa only [cnotCount_eq _ cnot h] using exact_sorting_lower_bound library hvol

private theorem prepareOracle_zero {α : Type*} {n : ℕ} (input : (α ⊕ Unit) ↪ Fin n) (x : α → Bool) :
    prepare0 input (Sum.elim x (fun _ => false)) = prepare0 (Function.Embedding.inl.trans input) x := by
  classical
  funext k
  by_cases hk : k ∈ Set.range input
  · obtain ⟨i, rfl⟩ := hk
    rw [prepare0_on]
    cases i with
    | inl i => exact (prepare0_on (Function.Embedding.inl.trans input) x i).symm
    | inr i =>
      have h : input (.inr i) ∉ Set.range (Function.Embedding.inl.trans input) := by
        rintro ⟨j, hj⟩
        cases (input.injective hj : Sum.inl j = Sum.inr i)
      rw [prepare0_off _ _ _ h]
      rfl
  · have h : k ∉ Set.range (Function.Embedding.inl.trans input) := fun ⟨i, hi⟩ => hk ⟨.inl i, hi⟩
    rw [prepare0_off _ _ _ h, prepare0_off _ _ _ hk]

theorem oracle_decides_distinctness {ι : Type*} {library : ι → Gate} {n w : ℕ}
    (C : Circuit library n) (input : (slots (lists w 1) ⊕ Unit) ↪ Fin n)
    (h : ImplementsDistinctOracle w C input) :
    Decides C (Function.Embedding.inl.trans input) (input (.inr ())) (bundleDistinct w) := by
  classical
  intro x
  rw [← prepareOracle_zero]
  let z := prepare0 input (Sum.elim x (fun _ => false))
  have hs : acceptance C (input (.inr ())) z =
      ∑ y : Basis n, if bundleDistinct w x then outcomeWeight C z y else 0 := by
    unfold acceptance
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : circuitMatrix (fun t => (library t).matrix) C y z = 0
    · simp [outcomeWeight, hy]
    · have hp := (h x false y hy).2
      simp only [Bool.false_xor] at hp
      rw [hp, outcomeWeight]
      by_cases hx : bundleDistinct w x <;> simp [hx]
  rw [hs]
  by_cases hx : bundleDistinct w x <;> simp [hx, outcomeWeight_total]

theorem coherent_distinctness_lower_bound {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : (slots (lists w 1) ⊕ Unit) ↪ Fin n),
        ImplementsDistinctOracle w C input → quantumLowerBound w c σ (multiGateCount C) := by
  obtain ⟨c, σ, hc, hσ, h⟩ := exact_distinctness_lower_bound library hvol
  refine ⟨c, σ, hc, hσ, ?_⟩
  filter_upwards [h] with w hw
  exact fun n C input ho => hw n C _ _ (oracle_decides_distinctness C input ho)

end Superlinear.ExactQuantum
