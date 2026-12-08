module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Chain
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Superlinear

open Filter

/-- The number of input bits in a list of `2^w` words of length `2*w`. -/
@[expose] def distinctnessBits (w : ℕ) : ℕ := 2 * w * 2^w

theorem nodup_iff_adjacent_ne_of_sorted {α : Type*} [PartialOrder α] {xs : List α}
    (hs : xs.Pairwise (· ≤ ·)) : xs.Nodup ↔ xs.IsChain (· ≠ ·) := by
  refine ⟨List.Pairwise.isChain, fun ha => ?_⟩
  have hl := (List.isChain_iff_pairwise).mpr hs
  have hlt : xs.IsChain (· < ·) := by
    rw [List.isChain_iff_getElem] at hl ha ⊢
    intro i hi
    exact lt_of_le_of_ne (hl i hi) (ha i hi)
  exact (List.isChain_iff_pairwise.mp hlt).imp (fun h => h.ne)

private theorem distinctnessBits_pos {w : ℕ} (hw : 0 < w) : 0 < distinctnessBits w := by
  unfold distinctnessBits
  positivity

theorem distinctness_log_ge {w : ℕ} (hw : 0 < w) :
    (w : ℝ) ≤ Real.logb 2 (distinctnessBits w) := by
  have hN : 2^w ≤ distinctnessBits w := by
    unfold distinctnessBits
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (2 : ℝ)^w) (by exact_mod_cast hN : (2 : ℝ)^w ≤ distinctnessBits w)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

private theorem distinctness_log_le {w : ℕ} (hw : 0 < w) :
    Real.logb 2 (distinctnessBits w) ≤ 3 * (w : ℝ) := by
  have hN : distinctnessBits w ≤ 2 ^ (3*w) := by
    calc
      distinctnessBits w ≤ 2^(2*w) * 2^w :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2*w)).le
      _ = 2^(3*w) := by rw [← pow_add]; congr 1; omega
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast distinctnessBits_pos hw : (0 : ℝ) < distinctnessBits w)
    (by exact_mod_cast hN : (distinctnessBits w : ℝ) ≤ (2 : ℝ)^(3*w : ℕ))
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  exact hlog

/-- Linear overhead in bits and charged gates can be absorbed in the list-distinctness bound. -/
theorem distinctness_absorb_linear_overhead {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w : ℕ in atTop, ∀ g : ℕ,
      (distinctnessBits w : ℝ) * (w : ℝ)^σ ≤ B * (distinctnessBits w + (g : ℝ)) →
      c * distinctnessBits w * (Real.logb 2 (distinctnessBits w))^σ ≤ (g : ℝ) := by
  have h3 : 0 < (3 : ℝ)^σ := by positivity
  refine ⟨1 / (2 * B * (3 : ℝ)^σ), by positivity, ?_⟩
  have hgrowth := (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hgrowth.eventually_ge_atTop (2 * B)] with w hw hp
  intro g h
  let N := (distinctnessBits w : ℝ)
  have hw' : 0 < w := hw
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) (by
    change (1 : ℝ) ≤ (distinctnessBits w : ℝ)
    exact_mod_cast (distinctnessBits_pos hw' : 1 ≤ distinctnessBits w))
  have hpow : Real.logb 2 N ^ σ ≤ (3 : ℝ)^σ * (w : ℝ)^σ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg w)]
    exact Real.rpow_le_rpow hlog (distinctness_log_le hw') hσ.le
  have hgate : N * (w : ℝ)^σ ≤ (2 * B) * (g : ℝ) := by
    change 2 * B ≤ (w : ℝ)^σ at hp
    have hbase := mul_le_mul_of_nonneg_left hp hN
    change N * (w : ℝ)^σ ≤ B * (N + (g : ℝ)) at h
    nlinarith only [h, hbase]
  change 1 / (2 * B * (3 : ℝ)^σ) * N * Real.logb 2 N ^ σ ≤ (g : ℝ)
  have hd : 0 < 2 * B * (3 : ℝ)^σ := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd]
  calc
    _ ≤ N * ((3 : ℝ)^σ * (w : ℝ)^σ) := by simpa using mul_le_mul_of_nonneg_left hpow hN
    _ = (3 : ℝ)^σ * (N * (w : ℝ)^σ) := by ring
    _ ≤ (3 : ℝ)^σ * (2 * B * (g : ℝ)) := mul_le_mul_of_nonneg_left hgate h3.le
    _ = _ := by ring

end Superlinear
