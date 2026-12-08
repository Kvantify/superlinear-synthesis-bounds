import Superlinear.QuantumDistinctness
import Superlinear.QuantumBundlePorts
import Superlinear.QuantumAdjacentTest
import Superlinear.QuantumAppend

namespace Superlinear.ExactQuantum
open Filter OAI.LinearAlgebra.MatrixExponent

private noncomputable def recordCoords (w : ℕ) : Fin (2*w) ≃ slots (word (2*w)) :=
  (Fintype.equivFinOfCardEq ((card_slots (word (2*w))).trans (wd_word _))).symm

private noncomputable def recordAddresses (w : ℕ) : List (Fin (2*w) → slots (lists w 1)) :=
  List.ofFn (fun (i : Fin (2^w)) q => (bundlePorts w).symm (i, recordCoords w q))

private theorem adjacent_of_sorted (w : ℕ) (x y : slots (lists w 1) → Bool)
    (hp : (bundleWords w y).Perm (bundleWords w x)) (hs : (bundleWords w y).Pairwise (· ≤ ·)) :
    ((recordAddresses w).map (y ∘ ·)).IsChain (· ≠ ·) ↔ bundleDistinct w x := by
  let unpack (v : Val (word (2*w))) : Basis (2*w) := bits (word (2*w)) v ∘ recordCoords w
  have hinj : Function.Injective unpack := by
    intro a b h
    apply (bits _).injective
    funext j
    obtain ⟨i, rfl⟩ := (recordCoords w).surjective j
    exact congrFun h i
  have he : (recordAddresses w).map (y ∘ ·) = (bundleWords w y).map unpack := by
    rw [recordAddresses, bundleWords_eq_ofFn, List.map_ofFn, List.map_ofFn]
    congr 1
    funext i j
    exact (congrFun ((bits (word (2*w))).apply_symm_apply
      (fun p => y ((bundlePorts w).symm (i,p)))) (recordCoords w j)).symm
  rw [he, List.isChain_map]
  have hi (a b : Val (word (2*w))) : unpack a ≠ unpack b ↔ a ≠ b := hinj.ne_iff
  simp only [hi]
  exact ((nodup_iff_adjacent_ne_of_sorted hs).symm).trans hp.nodup_iff

/-- After sorting, an X/CNOT/Toffoli tester decides distinctness with linear overhead. -/
theorem sorting_distinctness_reduction {ι : Type*} {library : ι → Gate} {n w : ℕ}
    (hw : 1 ≤ w) (C : Circuit library n) (input out : slots (lists w 1) ↪ Fin n)
    (hC : Sorts w C input out) :
    ∃ (s : ℕ) (D : Circuit (unionLibrary library reversibleLibrary) (n+s)) (out' : Fin (n+s)),
      multiGateCount D ≤ multiGateCount C + 20 * distinctnessBits w ∧
        Decides D (padInput input s) out' (bundleDistinct w) := by
  classical
  have hp : (recordAddresses w).length = 2^w := List.length_ofFn
  obtain ⟨s, P, hs, hP, hcost, hbool⟩ := BitFormula.adjacent_test (recordAddresses w) (by omega)
    (by intro h; rw [h, List.length_nil] at hp; exact (Nat.ne_of_gt (Nat.two_pow_pos w)) hp.symm)
  obtain ⟨Q, p, hcount, hmatrix, hperm⟩ := compile_reversible_program out P hP
  obtain ⟨D, hD, hacc⟩ := append_permutation (α := slots (lists w 1)) C Q p hmatrix
  let out' : Fin (n+s) := work 0 hs
  refine ⟨s, D, out', ?_, ?_⟩
  · rw [hD, hcount]
    simpa [distinctnessBits, hp, Nat.mul_assoc] using hcost
  · intro x
    obtain ⟨v, hpermute, hsorted, hprob⟩ := hC x
    rw [hacc]
    have flag (y : Basis n) (hy : y ∘ out = v) : p (padBasis y s) out' = true ↔ bundleDistinct w x := by
      have hh := (hperm (padBasis y s) (fun _ => false) (fun i hi => padBasis_work y i hi)).2 0 hs
      simp only [padBasis_left] at hh
      change p (padBasis y s) out' = BitFormula.run (y ∘ out) P (fun _ => false) 0 at hh
      rw [hh, hy, hbool]
      exact adjacent_of_sorted w x v hpermute hsorted
    have hexact : (∑ y : Basis n, if p (padBasis y s) out' then outcomeWeight C (prepare0 input x) y else 0) =
        ∑ y : Basis n, if bundleDistinct w x then outcomeWeight C (prepare0 input x) y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∘ out = v
      · simp only [flag y hy]
      · simp only [outcomeWeight_zero_of_exact C (prepare0 input x) out v hprob y hy, ite_self]
    rw [hexact]
    by_cases hx : bundleDistinct w x <;> simp [hx, outcomeWeight_total]

/-- Every exact sorter has superlinear multiqubit-gate count. -/
theorem exact_sorting_lower_bound {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input out : slots (lists w 1) ↪ Fin n),
        Sorts w C input out → quantumLowerBound w c σ (multiGateCount C) := by
  obtain ⟨c, σ, hc, hσ, hd⟩ := exact_distinctness_lower_bound (unionLibrary library reversibleLibrary) hvol
  have hg := (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  refine ⟨c/2, σ, by positivity, hσ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hd, hg.eventually_ge_atTop (40 / c)] with w hw hd hg
  intro n C input out hC
  obtain ⟨s, D, out', hcost, hdec⟩ := sorting_distinctness_reduction hw C input out hC
  have hlow := hd (n+s) D (padInput input s) out' hdec
  have hle : (multiGateCount D : ℝ) ≤ multiGateCount C + 20 * (distinctnessBits w : ℝ) := by exact_mod_cast hcost
  have hlog := distinctness_log_ge hw
  change (40 / c : ℝ) ≤ (w : ℝ)^σ at hg
  have hpow := hg.trans (Real.rpow_le_rpow (Nat.cast_nonneg w) hlog hσ.le)
  have hc' : (40 : ℝ) ≤ c * (Real.logb 2 (distinctnessBits w))^σ :=
    (div_le_iff₀ hc).mp hpow |>.trans_eq (mul_comm _ _)
  have hN := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (distinctnessBits w))
  unfold quantumLowerBound at hlow ⊢
  nlinarith only [hle, hN, hlow]

end Superlinear.ExactQuantum
