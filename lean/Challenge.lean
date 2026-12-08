module

public import Superlinear.FourierStatement
public import Superlinear.PaddedStatement
public import Superlinear.WorstCaseStatement

public section

namespace Superlinear.Headline

/-- The gate-budget formulation of the three synthesis comparisons in Theorem 1.1. -/
theorem synthesis_comparisons [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂) (g : Nat) :
    (LinearWithin A g → XORWithin A g) ∧
    (CliffordWithin A g → XORWithin A (4 * g)) ∧
    (LinearWithin A g → CliffordWithin A g) := by
  sorry


/-- The explicit in-place synthesis uses at most k·2^k/2 CNOTs. -/
theorem subset_zeta_upper (k : Nat) :
    LinearWithin (zeta k) (k * 2^k / 2) := by
  sorry

/-- Theorem 1.1 for the subset zeta family, derived from the ternary Fourier lower bound. -/
theorem subset_zeta_lower (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (CliffordWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) ∧
      (LinearWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) := by
  sorry

theorem minimum_synthesis_comparisons [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂)
    (hA : A.det ≠ 0) :
    xorCost A ≤ linearCost A ∧ xorCost A ≤ 4 * cliffordCost A ∧
      cliffordCost A ≤ linearCost A := by
  sorry

theorem binary_fourier_invertible (k : Nat) :
    ∃ B, binaryFourier k * B = 1 := by
  sorry

theorem binary_fourier_additive (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      XORWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ) := by
  sorry

theorem binary_fourier_synthesis (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (CliffordWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) ∧
      (LinearWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) := by
  sorry

theorem padded_subset_zeta_synthesis (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ g : Nat,
      (CliffordWithin (paddedZeta N) g → c * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ)) ∧
      (LinearWithin (paddedZeta N) g → c * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ)) := by
  sorry

theorem subset_zeta_involutive (k : Nat) : zeta k * zeta k = 1 := by
  sorry

theorem subset_zeta_cost_range (h : FourierAdditiveLowerBound) :
    (∀ k, cliffordCost (zeta k) ≤ linearCost (zeta k) ∧ linearCost (zeta k) ≤ k * 2^k / 2) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀,
      c * (2 : ℝ)^k * √(k : ℝ) ≤ (cliffordCost (zeta k) : ℝ) := by
  sorry

theorem binary_fourier_width_bounds (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (XORWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) ∧
      (CliffordWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) ∧
      (LinearWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) := by
  sorry

theorem worst_case_lower (n : Nat) (hn : 256 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 ∧
      worstCaseScale n / 256 < (cliffordCost A : ℝ) := by
  sorry

theorem worst_case_order (upper : PMHLinearUpperBound) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : Nat, ∀ n ≥ n₀,
      (∀ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 →
        (cliffordCost A : ℝ) ≤ (linearCost A : ℝ) ∧
        (linearCost A : ℝ) ≤ C * worstCaseScale n) ∧
      (∃ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 ∧
        worstCaseScale n / 256 < (cliffordCost A : ℝ)) := by
  sorry

theorem cheap_cliffords_rare (n : Nat) (hn : 256 ≤ n) :
    let g := n^2 / (128 * (Nat.log 2 n + 1))
    Nat.card {A : Matrix.GeneralLinearGroup (Fin n) F₂ // CliffordWithin A.val g} *
      2^(n^2/16) ≤ Nat.card (Matrix.GeneralLinearGroup (Fin n) F₂) := by
  sorry

end Superlinear.Headline
