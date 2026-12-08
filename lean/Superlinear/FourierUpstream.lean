import Superlinear.FourierGroup
import Superlinear.FourierCircuitBridge
import OAI.LinearAlgebra.FiniteFourier.Bounds
import OAI.LinearAlgebra.FiniteFourier.CircuitReindex
import Mathlib.Tactic.NormNum


namespace Superlinear.UpstreamFourier

open OAI.LinearAlgebra.FiniteFourier

private theorem admissible (k : Nat) (hk : k ≠ 0) : Admissible (TernaryCube k) F₄ := by
  refine ⟨?_, ⟨omega₄, ?_⟩⟩
  · rw [ternary_order_in_field]
    exact one_ne_zero
  · rw [ternary_exponent k hk]
    exact omega₄_primitive

private noncomputable def frequencyEquiv (k : Nat) (hk : k ≠ 0) :
    TernaryCube k ≃ Character (TernaryCube k) F₄ :=
  Equiv.ofBijective (ternaryCharacter k) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨ternaryCharacter_injective k, (card_character _ _ (admissible k hk)).symm⟩

private theorem reindex_fourier (k : Nat) (hk : k ≠ 0) :
    Matrix.reindex (frequencyEquiv k hk) (Equiv.refl _) (fourier k) =
      fourierMatrix (TernaryCube k) F₄ := by
  apply Matrix.ext
  intro χ v
  change fourier k ((frequencyEquiv k hk).symm χ) v = (χ (Multiplicative.ofAdd v) : F₄)
  rw [← ternaryCharacter_apply]
  have h := (frequencyEquiv k hk).apply_symm_apply χ
  exact congrArg (fun ψ : Character (TernaryCube k) F₄ =>
    (ψ (Multiplicative.ofAdd v) : F₄)) h

private instance ternaryNonempty : (k : Nat) → Nonempty (TernaryCube k)
  | 0 => ⟨()⟩
  | k + 1 => ⟨(0, Classical.choice (ternaryNonempty k))⟩

/-- Specialize the upstream uniform estimate to the exact weighted circuit
model used in the binary Fourier reduction. -/
theorem additive_from_uniform (h : UniformFourierBorderLower.{0,0}) :
    FourierAdditiveLowerBound := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, 1, fun k hk g hw => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hcard : 2 ≤ Fintype.card (TernaryCube k) := by
    rw [ternary_card]
    exact (by decide : 2 ≤ 3^1).trans (Nat.pow_le_pow_right (by decide) hk)
  have circuit := (realizable hw).reindex (frequencyEquiv k hk0) (Equiv.refl _)
  rw [reindex_fourier k hk0] at circuit
  have bound := h (TernaryCube k) F₄ (admissible k hk0) hcard g circuit.geometricBorder
  rw [ternary_card, Nat.cast_pow] at bound
  have hlog : (k : ℝ) ≤ Real.logb 2 ((3 : ℝ)^k) := by
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show (0 : ℝ) < (2 : ℝ)^k by positivity)
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) _)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (by positivity)).trans bound

end Superlinear.UpstreamFourier
