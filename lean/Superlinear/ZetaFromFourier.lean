module

public import Superlinear.ZetaShearSimulation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Superlinear

open scoped Kronecker

private def ternaryPower (A : Matrix (ZMod 3) (ZMod 3) F₄) :
    (k : Nat) → Matrix (TernaryCube k) (TernaryCube k) F₄
  | 0 => 1
  | k+1 => A ⊗ₖ ternaryPower A k

private theorem ternaryPower_mul (A B : Matrix (ZMod 3) (ZMod 3) F₄) (k : Nat) :
    ternaryPower (A*B) k = ternaryPower A k * ternaryPower B k := by
  induction k with
  | zero => simp [ternaryPower]
  | succ k ih => rw [ternaryPower, ternaryPower, ternaryPower, ih, Matrix.mul_kronecker_mul]

private theorem ternaryPower_fourier (k : Nat) :
    ternaryPower (Matrix.of fun u v : ZMod 3 => omega₄^(u*v).val) k = fourier k := by
  induction k with
  | zero => exact Matrix.ext fun ⟨⟩ ⟨⟩ => rfl
  | succ k ih => rw [ternaryPower, ih]; rfl

private theorem diagonal_power (d : ZMod 3 → F₄) (k : Nat) :
    ∃ f, ternaryPower (Matrix.diagonal d) k = Matrix.diagonal f := by
  induction k with
  | zero => exact ⟨1, by simp [ternaryPower]⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    rw [ternaryPower, hf, Matrix.diagonal_kronecker_diagonal]
    exact ⟨_, rfl⟩

private theorem diagonal_power_within (d : ZMod 3 → F₄) (k : Nat) :
    WeightedWithin (ternaryPower (Matrix.diagonal d) k) (3^k) := by
  obtain ⟨f, hf⟩ := diagonal_power d k
  rw [hf, ← ternary_card]
  exact weighted_diagonal f

private def axisEncode (i j x : ZMod 3) : Option Bool :=
  if x = j then some false else if x = i then some true else none

private theorem axisEncode_injective :
    ∀ i j : ZMod 3, i ≠ j → Function.Injective (axisEncode i j) := by decide

private noncomputable def axisEquiv (i j : ZMod 3) (h : i ≠ j) : ZMod 3 ≃ Option Bool :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨axisEncode_injective i j h, by decide⟩)

private theorem maskedShear_entry (a : F₄) (s t : Option Bool) :
    maskedShear a s t = (if s = t then 1 else 0) +
      (if some true = s ∧ some false = t then a else 0) := by
  obtain _ | (_ | _) := s <;> obtain _ | (_ | _) := t <;> simp [maskedShear, zetaShear]

private theorem local_shear (i j : ZMod 3) (h : i ≠ j) (a : F₄) :
    Matrix.reindex (axisEquiv i j h) (axisEquiv i j h) (Matrix.transvection i j a) =
      maskedShear a := by
  apply Matrix.ext
  intro u v
  obtain ⟨x, rfl⟩ := (axisEquiv i j h).surjective u
  obtain ⟨y, rfl⟩ := (axisEquiv i j h).surjective v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change Matrix.transvection i j a x y = maskedShear a (axisEncode i j x) (axisEncode i j y)
  have hi : axisEncode i j i = some true := by simp [axisEncode, h]
  have hj : axisEncode i j j = some false := by simp [axisEncode]
  rw [maskedShear_entry, ← hi, ← hj]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    (axisEncode_injective i j h).eq_iff]

private noncomputable def axisPowerEquiv (i j : ZMod 3) (h : i ≠ j) :
    (k : Nat) → TernaryCube k ≃ MaskedCube k
  | 0 => Equiv.refl Unit
  | k+1 => Equiv.prodCongr (axisEquiv i j h) (axisPowerEquiv i j h k)

private theorem shear_power_reindex (i j : ZMod 3) (h : i ≠ j) (a : F₄) (k : Nat) :
    Matrix.reindex (axisPowerEquiv i j h k) (axisPowerEquiv i j h k)
      (ternaryPower (Matrix.transvection i j a) k) = tensorMaskedShear k a := by
  induction k with
  | zero => exact Matrix.ext fun ⟨⟩ ⟨⟩ => rfl
  | succ k ih =>
    rw [axisPowerEquiv, ternaryPower, tensorMaskedShear, ← Matrix.kroneckerMap_reindex,
      local_shear i j h, ih]

private noncomputable def layerBudget (k g : Nat) :=
  (∑ r : Fin (k+1), batchCount k r) * (2*g+4*2^k)

private theorem weighted_shear_power (i j : ZMod 3) (hij : i ≠ j) (a : F₄) (k : Nat)
    {g : Nat} (h : XORWithin (zeta k) g) :
    WeightedWithin (ternaryPower (Matrix.transvection i j a) k) (layerBudget k g) := by
  have hw := weighted_submatrix (tensorMaskedShear_within k a h)
    (axisPowerEquiv i j hij k) (axisPowerEquiv i j hij k).toEmbedding
  rw [← shear_power_reindex i j hij a k] at hw
  simpa [layerBudget] using hw

private theorem fourier_simulation_complexity (k g : Nat) (h : XORWithin (zeta k) g) :
    WeightedWithin (fourier k) (6 * layerBudget k g + 2 * 3^k) := by
  rw [← ternaryPower_fourier k, ternary_kernel_factorization]
  simp only [ternaryPower_mul]
  have w10 := weighted_shear_power 1 0 (by decide) 1 k h
  have w20 := weighted_shear_power 2 0 (by decide) 1 k h
  have w21 := weighted_shear_power 2 1 (by decide) omega₄ k h
  have w02 := weighted_shear_power 0 2 (by decide) 1 k h
  have w12 := weighted_shear_power 1 2 (by decide) (omega₄^2) k h
  have w01 := weighted_shear_power 0 1 (by decide) 1 k h
  have d1 := diagonal_power_within (fun t => if (1 : ZMod 3) = t then omega₄^2 else 1) k
  have d2 := diagonal_power_within (fun t => if (2 : ZMod 3) = t then omega₄ else 1) k
  have p := weighted_mul w01 (weighted_mul w12 (weighted_mul w02
    (weighted_mul d2 (weighted_mul w21 (weighted_mul d1 (weighted_mul w20 w10))))))
  convert p using 1 <;> first | rfl | omega

private theorem layerBudget_real (k g : Nat) :
    (layerBudget k g : ℝ) ≤ 6*(3/2 : ℝ)^k*g + 12*(3 : ℝ)^k := by
  have count : (∑ r : Fin (k+1), (batchCount k r : ℝ)) ≤ 3*(3/2 : ℝ)^k := by
    change (∑ r : Fin (k+1), (⌈(k.choose r.val : ℝ) / 2^(k-r.val)⌉₊ : ℝ)) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun r : Nat => (⌈(k.choose r : ℝ) / 2^(k-r)⌉₊ : ℝ))]
    exact zeta_batch_count k
  unfold layerBudget
  push_cast
  calc
    _ ≤ 3*(3/2 : ℝ)^k * (2*g+4*2^k) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by
      have powers : (3/2 : ℝ)^k * (2 : ℝ)^k = (3 : ℝ)^k := by
        rw [← mul_pow, show (3/2 : ℝ)*2 = 3 by norm_num]
      calc
        _ = 6*(3/2 : ℝ)^k*g + 12*((3/2 : ℝ)^k * 2^k) := by ring
        _ = _ := by rw [powers]

/-- Zhao's characteristic-two reduction from the ternary Fourier transform
to batched calls to the binary subset zeta circuit. -/
theorem zeta_fourier_simulation : ZetaFourierSimulation := by
  refine ⟨36, 74, by norm_num, by norm_num, fun k g h => ?_⟩
  refine ⟨_, fourier_simulation_complexity k g h, ?_⟩
  push_cast
  linarith only [layerBudget_real k g]

theorem zeta_additive_from_fourier (h : FourierAdditiveLowerBound) : ZetaAdditiveLowerBound :=
  zeta_additive_of_fourier_simulation h zeta_fourier_simulation

end Superlinear
