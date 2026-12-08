import Solution
import Superlinear.FourierImported

namespace Superlinear.OpenAIHeadline

theorem binary_fourier_additive :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      XORWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ) :=
  Headline.binary_fourier_additive UpstreamFourier.fourier_additive_lower_bound

theorem binary_fourier_synthesis :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (CliffordWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) ∧
      (LinearWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) :=
  Headline.binary_fourier_synthesis UpstreamFourier.fourier_additive_lower_bound

theorem binary_fourier_width_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (XORWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) ∧
      (CliffordWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) ∧
      (LinearWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) :=
  Headline.binary_fourier_width_bounds UpstreamFourier.fourier_additive_lower_bound

theorem subset_zeta_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (CliffordWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) ∧
      (LinearWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) :=
  Headline.subset_zeta_lower UpstreamFourier.fourier_additive_lower_bound

theorem padded_subset_zeta_synthesis :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ g : Nat,
      (CliffordWithin (paddedZeta N) g → c * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ)) ∧
      (LinearWithin (paddedZeta N) g → c * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ)) :=
  Headline.padded_subset_zeta_synthesis UpstreamFourier.fourier_additive_lower_bound

theorem subset_zeta_cost_range :
    (∀ k, cliffordCost (zeta k) ≤ linearCost (zeta k) ∧ linearCost (zeta k) ≤ k * 2^k / 2) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀,
      c * (2 : ℝ)^k * √(k : ℝ) ≤ (cliffordCost (zeta k) : ℝ) :=
  Headline.subset_zeta_cost_range UpstreamFourier.fourier_additive_lower_bound

end Superlinear.OpenAIHeadline
