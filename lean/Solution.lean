module

public import Superlinear

public section

namespace Superlinear.Headline

theorem synthesis_comparisons [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂) (g : Nat) :
    (LinearWithin A g → XORWithin A g) ∧
    (CliffordWithin A g → XORWithin A (4 * g)) ∧
    (LinearWithin A g → CliffordWithin A g) :=
  ⟨linear_to_xor, clifford_to_xor, linear_to_clifford⟩


/-- The explicit in-place synthesis uses at most k·2^k/2 CNOTs. -/
theorem subset_zeta_upper (k : Nat) :
    LinearWithin (zeta k) (k * 2^k / 2) :=
  zeta_upper k

/-- Theorem 1.1 for the subset zeta family, derived from the ternary Fourier lower bound. -/
theorem subset_zeta_lower (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (CliffordWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) ∧
      (LinearWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) :=
  zeta_lower (zeta_additive_from_fourier h)

theorem minimum_synthesis_comparisons [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂)
    (hA : A.det ≠ 0) :
    xorCost A ≤ linearCost A ∧ xorCost A ≤ 4 * cliffordCost A ∧
      cliffordCost A ≤ linearCost A :=
  minimum_comparisons A hA

theorem binary_fourier_invertible (k : Nat) :
    ∃ B, binaryFourier k * B = 1 :=
  binary_fourier_right_inverse k

theorem binary_fourier_additive (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      XORWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ) :=
  binary_fourier_additive_lower h

theorem binary_fourier_synthesis (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (CliffordWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) ∧
      (LinearWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) :=
  binary_fourier_synthesis_lower h

theorem padded_subset_zeta_synthesis (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ g : Nat,
      (CliffordWithin (paddedZeta N) g → c * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ)) ∧
      (LinearWithin (paddedZeta N) g → c * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ)) :=
  padded_synthesis_lower (zeta_additive_from_fourier h)

theorem subset_zeta_involutive (k : Nat) : zeta k * zeta k = 1 :=
  zeta_involutive k

theorem subset_zeta_cost_range (h : FourierAdditiveLowerBound) :
    (∀ k, cliffordCost (zeta k) ≤ linearCost (zeta k) ∧ linearCost (zeta k) ≤ k * 2^k / 2) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀,
      c * (2 : ℝ)^k * √(k : ℝ) ≤ (cliffordCost (zeta k) : ℝ) :=
  zeta_cost_range (zeta_additive_from_fourier h)

theorem binary_fourier_width_bounds (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (XORWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) ∧
      (CliffordWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) ∧
      (LinearWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) :=
  Superlinear.binary_fourier_width_bounds h

theorem worst_case_lower (n : Nat) (hn : 256 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 ∧
      worstCaseScale n / 256 < (cliffordCost A : ℝ) :=
  Superlinear.worst_case_lower n hn

theorem worst_case_order (upper : PMHLinearUpperBound) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : Nat, ∀ n ≥ n₀,
      (∀ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 →
        (cliffordCost A : ℝ) ≤ (linearCost A : ℝ) ∧
        (linearCost A : ℝ) ≤ C * worstCaseScale n) ∧
      (∃ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 ∧
        worstCaseScale n / 256 < (cliffordCost A : ℝ)) :=
  Superlinear.worst_case_order upper

theorem cheap_cliffords_rare (n : Nat) (hn : 256 ≤ n) :
    let g := n^2 / (128 * (Nat.log 2 n + 1))
    Nat.card {A : Matrix.GeneralLinearGroup (Fin n) F₂ // CliffordWithin A.val g} *
      2^(n^2/16) ≤ Nat.card (Matrix.GeneralLinearGroup (Fin n) F₂) :=
  Superlinear.cheap_cliffords_rare n hn

end Superlinear.Headline
