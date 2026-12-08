module

public import Superlinear.WeightedComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Kronecker

public section

namespace Superlinear

@[expose] def coordinateScale (i : ZMod 3) (a : F₄) : Matrix (ZMod 3) (ZMod 3) F₄ :=
  Matrix.diagonal fun j => if i = j then a else 1

/-- A fixed decomposition of the ternary Fourier kernel into two diagonal
scalings and six shears. The rows and columns are indexed by residues mod 3. -/
theorem ternary_kernel_factorization :
    Matrix.of (fun u v : ZMod 3 => omega₄ ^ (u * v).val) =
      Matrix.transvection 1 0 1 * Matrix.transvection 2 0 1 *
        coordinateScale 1 (omega₄^2) * Matrix.transvection 2 1 omega₄ *
        coordinateScale 2 omega₄ * Matrix.transvection 0 2 1 *
        Matrix.transvection 1 2 (omega₄^2) * Matrix.transvection 0 1 1 := by
  apply Matrix.ext
  intro u v
  fin_cases u <;> fin_cases v <;> apply QuadraticAlgebra.ext <;> decide

open scoped Kronecker

/-- A two-coordinate lower shear over the four-element field. -/
@[expose] def zetaShear (a : F₄) : Matrix Bool Bool F₄ :=
  Matrix.of fun s t => if s = t then 1 else if s then a else 0

theorem zetaShear_mul (a b : F₄) :
    zetaShear a * zetaShear b = zetaShear (a + b) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, zetaShear, add_comm]

/-- Independently weighted zeta transforms along the cube coordinates. -/
@[expose] def axisZeta : (k : Nat) → (Fin k → F₄) → Matrix (Cube k) (Cube k) F₄
  | 0, _ => Matrix.of fun _ _ => 1
  | k + 1, a => zetaShear (a 0) ⊗ₖ axisZeta k (a ∘ Fin.succ)

theorem axisZeta_mul (k : Nat) (a b : Fin k → F₄) :
    axisZeta k a * axisZeta k b = axisZeta k (a+b) := by
  induction k with
  | zero =>
    have h (c : Fin 0 → F₄) : axisZeta 0 c = 1 := by
      exact Matrix.ext fun ⟨⟩ ⟨⟩ => rfl
    simp [h]
  | succ k ih =>
    rw [axisZeta, axisZeta, axisZeta, ← Matrix.mul_kronecker_mul, zetaShear_mul, ih]
    rfl

/-- Every mixed identity/zeta layer is a product of two full-support
weighted zeta layers. Over F₄ the two coefficients can always be chosen
nonzero, because the two forbidden values for the first coefficient leave
two alternatives. -/
theorem axisZeta_split (k : Nat) (a : Fin k → F₄) :
    ∃ b c : Fin k → F₄, (∀ i, b i ≠ 0) ∧ (∀ i, c i ≠ 0) ∧
      axisZeta k a = axisZeta k b * axisZeta k c := by
  classical
  have omega_ne_one : (omega₄ : F₄) ≠ 1 := omega₄_primitive.ne_one (by decide)
  have omega_ne_zero : (omega₄ : F₄) ≠ 0 := omega₄_primitive.ne_zero (by decide)
  let b := fun i => if a i = 1 then omega₄ else 1
  let c := fun i => a i - b i
  refine ⟨b, c, fun i => ?_, fun i => ?_, ?_⟩
  · by_cases hi : a i = 1 <;> simp [b, hi, omega_ne_zero]
  · have ne : a i ≠ b i := by
      by_cases hi : a i = 1 <;> simp [b, hi, Ne.symm omega_ne_one]
    exact sub_ne_zero.mpr ne
  · rw [axisZeta_mul]
    have eq : b + c = a := by
      funext i
      simp [c, add_sub_cancel]
    rw [eq]

/-- Product of the scale factors on the active axes of a cube vertex. -/
def axisWeight : (k : Nat) → (Fin k → F₄) → Cube k → F₄
  | 0, _, _ => 1
  | k + 1, a, (s, S) => (if s then a 0 else 1) * axisWeight k (a ∘ Fin.succ) S

private theorem axisZeta_entry (k : Nat) (a : Fin k → F₄) (ha : ∀ i, a i ≠ 0)
    (s t : Cube k) :
    axisZeta k a s t =
      axisWeight k a s * algebraMap F₂ F₄ (zeta k s t) * (axisWeight k a t)⁻¹ := by
  induction k with
  | zero => simp [axisZeta, zeta, axisWeight]
  | succ k ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨d,t⟩ := t
    let tail := a ∘ Fin.succ
    have ih' := ih tail (fun i => ha i.succ) s t
    change zetaShear (a 0) b d * axisZeta k tail s t = _
    rw [ih']
    cases b <;> cases d <;>
      simp [zetaShear, axisWeight, zeta, tail, mul_assoc, mul_comm, mul_left_comm, ha]

/-- With every coefficient nonzero, a weighted zeta layer is obtained
by fixed input and output scalings of the binary zeta matrix. -/
theorem axisZeta_diagonal (k : Nat) (a : Fin k → F₄) (ha : ∀ i, a i ≠ 0) :
    axisZeta k a =
      Matrix.diagonal (axisWeight k a) * (zeta k).map (algebraMap F₂ F₄) *
      Matrix.diagonal (fun t => (axisWeight k a t)⁻¹) := by
  apply Matrix.ext
  intro s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact axisZeta_entry k a ha s t

/-- Two zeta calls suffice to simulate any weighted layer, including a
layer that acts as the identity on some axes. -/
theorem axisZeta_within (k : Nat) (a : Fin k → F₄) {g : Nat}
    (h : XORWithin (zeta k) g) :
    WeightedWithin (axisZeta k a) (2 * g + 4 * Fintype.card (Cube k)) := by
  have layer (b : Fin k → F₄) (hb : ∀ i, b i ≠ 0) :
      WeightedWithin (axisZeta k b) (g + 2 * Fintype.card (Cube k)) := by
    rw [axisZeta_diagonal k b hb]
    have w := weighted_mul (weighted_diagonal (fun t => (axisWeight k b t)⁻¹))
      (weighted_mul (weighted_of_xor h) (weighted_diagonal (axisWeight k b)))
    convert w using 1; omega
  obtain ⟨b, c, hb, hc, eq⟩ := axisZeta_split k a
  rw [eq]
  have w := weighted_mul (layer c hc) (layer b hb)
  convert w using 1; omega

private theorem rank_count_le (k : Nat) (hk : k ≥ 1) :
    (k : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have mul := mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    linarith

/-- Batching the rank-r blocks in groups of 2^(k-r) uses at most
3(3/2)^k batches across all ranks. -/
theorem zeta_batch_count (k : Nat) :
    ∑ r ∈ Finset.range (k+1), (⌈(k.choose r : ℝ) / 2^(k-r)⌉₊ : ℝ) ≤
      3 * (3 / 2 : ℝ)^k := by
  by_cases hk : k = 0
  · subst k
    norm_num
  have binomial : ∑ r ∈ Finset.range (k+1), (k.choose r : ℝ) / 2^(k-r) =
      (3 / 2 : ℝ)^k := by
    have h := (add_pow (1 : ℝ) (1 / 2) k).symm
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
    simpa [one_div_pow, div_eq_mul_inv, mul_comm] using h
  have cr := Finset.sum_le_sum (s := Finset.range (k+1)) (fun r _ =>
    (Nat.ceil_lt_add_one (show 0 ≤ (k.choose r : ℝ) / 2^(k-r) by positivity)).le)
  rw [Finset.sum_add_distrib, binomial] at cr
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_succ] at cr
  linarith only [cr, rank_count_le k (by omega)]

/-- Gate-count estimate needed from the characteristic-two part of Zhao's
reduction. Its factor (3/2)^k accounts for the number of padded batches. -/
@[expose] def ZetaFourierSimulation : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ k g : Nat, XORWithin (zeta k) g →
    ∃ s : Nat, WeightedWithin (fourier k) s ∧
      (s : ℝ) ≤ C * (3 / 2 : ℝ)^k * (g : ℝ) + D * (3 : ℝ)^k

theorem zeta_additive_of_fourier_simulation (hf : FourierAdditiveLowerBound)
    (hs : ZetaFourierSimulation) : ZetaAdditiveLowerBound := by
  obtain ⟨c, hc, k₀, hf⟩ := hf
  obtain ⟨C, D, hC, hD, hs⟩ := hs
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((2 * D / c)^2)
  refine ⟨c / (2 * C), by positivity, max k₀ k₁, fun k hk g hg => ?_⟩
  obtain ⟨s, hs', hbound⟩ := hs k g hg
  have lower := hf k ((le_max_left _ _).trans hk) s hs'
  have k_ge : (k₁ : ℝ) ≤ k := by exact_mod_cast (le_max_right k₀ k₁).trans hk
  have hsqrt : 2 * D / c < √(k : ℝ) :=
    (Real.lt_sqrt (by positivity)).2 (hk₁.trans_le k_ge)
  have hcroot := ((div_lt_iff₀ hc).1 hsqrt).le
  have absorb := mul_le_mul_of_nonneg_right hcroot
    (show 0 ≤ (3 : ℝ)^k by positivity)
  have reduced : (c / 2) * (3 : ℝ)^k * √(k : ℝ) ≤ C * (3 / 2 : ℝ)^k * (g : ℝ) := by
    linarith only [lower, hbound, absorb]
  have pos : 0 < C * (3 / 2 : ℝ)^k := by positivity
  apply le_of_mul_le_mul_left _ pos
  calc
    C * (3 / 2 : ℝ)^k * (c / (2 * C) * (2 : ℝ)^k * √(k : ℝ)) =
        c / 2 * (3 : ℝ)^k * √(k : ℝ) := by
      have powers : (3 / 2 : ℝ)^k * (2 : ℝ)^k = (3 : ℝ)^k := by
        rw [← mul_pow, show (3 / 2 : ℝ) * 2 = 3 by norm_num]
      calc
        _ = (C * (c / (2 * C))) * ((3 / 2 : ℝ)^k * 2^k) * √(k : ℝ) := by ring
        _ = _ := by rw [powers]; field_simp
    _ ≤ _ := reduced

end Superlinear
