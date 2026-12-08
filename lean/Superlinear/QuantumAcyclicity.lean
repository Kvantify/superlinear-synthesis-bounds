import Superlinear.QuantumDistinctness
import Superlinear.QuantumGraphEncoding
import Superlinear.QuantumAppend

namespace Superlinear.ExactQuantum
open Filter OAI.LinearAlgebra.MatrixExponent

private theorem graphBits_le {w : ℕ} (hw : 0 < w) : graphBits w ≤ 6 * distinctnessBits w := by
  unfold graphBits distinctnessBits
  have h : 2*w+1 ≤ 3*w := by omega
  calc
    _ ≤ 4 * (2^w) * (3*w) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private theorem graphBits_log {w : ℕ} (hw : 0 < w) :
    Real.logb 2 (graphBits w) ≤ 6 * Real.logb 2 (distinctnessBits w) := by
  have hσ := distinctness_log_ge hw
  have hN : distinctnessBits w ≤ 2 ^ (3*w) := by
    calc
      distinctnessBits w ≤ 2^(2*w) * 2^w :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2*w)).le
      _ = 2^(3*w) := by rw [← pow_add]; congr 1; omega
  have hM : graphBits w ≤ 2^(6*w) := by
    calc
      _ ≤ 6 * distinctnessBits w := graphBits_le hw
      _ ≤ 2^3 * 2^(3*w) := Nat.mul_le_mul (by decide) hN
      _ = 2^(3+3*w) := (pow_add 2 _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : (0 : ℝ) < graphBits w := by unfold graphBits; positivity
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos
    (by exact_mod_cast hM : (graphBits w : ℝ) ≤ (2 : ℝ)^(6*w : ℕ))
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
  push_cast at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hσ (by norm_num))

/-- The reduction from list distinctness uses only a reindexing of the input bits
and one-qubit X gates for the fixed portions of the labels. -/
theorem acyclicity_distinctness_reduction {ι : Type*} {library : ι → Gate} {n w : ℕ}
    (hw : 0 < w) (C : Circuit library n) (input : EdgePorts w ↪ Fin n) (out : Fin n)
    (hC : ∀ x : slots (lists w 1) → Bool, acceptance C out (prepare0 input (graphEncoding w x)) =
      @ite ℝ ((graphOfInputs w (graphEncoding w x)).IsAcyclic) (Classical.propDecidable _) 1 0) :
    ∃ D : Circuit (unionLibrary library reversibleLibrary) n,
      multiGateCount D = multiGateCount C ∧
        Decides D ((graphLivePorts w).trans input) out (bundleDistinct w) := by
  classical
  obtain ⟨D, hg, hd⟩ := fixed_input_reduction C input (graphLivePorts w) (graphEncoding w (fun _ => false))
  refine ⟨D, hg, ?_⟩
  intro x
  have he : fillInputs (graphLivePorts w) (graphEncoding w (fun _ => false)) x = graphEncoding w x := by
    funext p
    by_cases h : p ∈ Set.range (graphLivePorts w)
    · obtain ⟨q, rfl⟩ := h
      rw [fillInputs_on, graphEncoding_live]
    · rw [fillInputs_off _ _ _ _ h]
      exact (graphEncoding_fixed _ _ _ h).symm
  rw [hd, he, hC]
  by_cases hx : bundleDistinct w x
  · rw [ite_eq_left ((graphEncoding_acyclic_iff hw x).mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (mt (graphEncoding_acyclic_iff hw x).mp hx), ite_eq_right hx]

/-- Every exact acyclicity decider has superlinear multiqubit-gate count. It
suffices to decide the edge lists from the root/position/value reduction. -/
theorem exact_acyclicity_lower_bound_on_encodings {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : EdgePorts w ↪ Fin n) (out : Fin n),
        (∀ x : slots (lists w 1) → Bool, acceptance C out (prepare0 input (graphEncoding w x)) =
          @ite ℝ ((graphOfInputs w (graphEncoding w x)).IsAcyclic) (Classical.propDecidable _) 1 0) →
        graphLowerBound w c σ (multiGateCount C) := by
  obtain ⟨c, σ, hc, hσ, hd⟩ := exact_distinctness_lower_bound (unionLibrary library reversibleLibrary) hvol
  let k := 6 * (6 : ℝ)^σ
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨c/k, σ, div_pos hc hk, hσ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hd] with w hw hd
  intro n C input out hC
  obtain ⟨D, hg, hdec⟩ := acyclicity_distinctness_reduction hw C input out hC
  have hlow := hd n D ((graphLivePorts w).trans input) out hdec
  unfold quantumLowerBound at hlow
  rw [hg] at hlow
  have hN : (graphBits w : ℝ) ≤ 6 * (distinctnessBits w : ℝ) := by exact_mod_cast graphBits_le hw
  have hlog : 0 ≤ Real.logb 2 (graphBits w) := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast (show 1 ≤ graphBits w by change 0 < graphBits w; unfold graphBits; positivity))
  have hlogN : 0 ≤ Real.logb 2 (distinctnessBits w) := (Nat.cast_nonneg w).trans (distinctness_log_ge hw)
  have hp := Real.rpow_le_rpow hlog (graphBits_log hw) hσ.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hlogN] at hp
  have hM := mul_le_mul hN hp (by positivity) (by positivity)
  have h := mul_le_mul_of_nonneg_left hM (div_pos hc hk).le
  unfold graphLowerBound
  rw [mul_assoc]
  refine h.trans ?_
  calc
    _ = c * distinctnessBits w * Real.logb 2 (distinctnessBits w)^σ := by
      dsimp [k]
      field_simp [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6)]
    _ ≤ _ := hlow

/-- The acyclicity lower bound holds already on the tree-or-four-cycle promise. -/
theorem exact_acyclicity_lower_bound {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : EdgePorts w ↪ Fin n) (out : Fin n),
        (∀ x, TreeOrFourCycle (graphOfInputs w x) → acceptance C out (prepare0 input x) =
          @ite ℝ ((graphOfInputs w x).IsAcyclic) (Classical.propDecidable _) 1 0) →
        graphLowerBound w c σ (multiGateCount C) := by
  obtain ⟨c, σ, hc, hσ, hd⟩ := exact_acyclicity_lower_bound_on_encodings library hvol
  refine ⟨c, σ, hc, hσ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hd] with w hw hd
  intro n C input out hC
  exact hd n C input out (fun x => hC _ (graphEncoding_promise hw x))

end Superlinear.ExactQuantum
