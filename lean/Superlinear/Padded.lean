module

public import Superlinear.PaddedStatement
public import Superlinear.Zeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Superlinear

theorem padded_card {N : Nat} (h : N ≠ 0) : Fintype.card (PaddedWires N) = N := by
  rw [Fintype.card_sum, Fintype.card_fin, cube_card, Nat.add_sub_of_le (Nat.pow_log_le_self 2 h)]

theorem padded_involutive (N : Nat) : paddedZeta N * paddedZeta N = 1 := by
  simp [paddedZeta, Matrix.fromBlocks_multiply, zeta_involutive, Matrix.fromBlocks_one]

private def restrictLeft (a : Form (ι ⊕ κ)) : Form ι := fun i => a (.inl i)

private theorem restrict_input [DecidableEq ι] [DecidableEq κ] (a : Form (ι ⊕ κ))
    (ha : a ∈ insert 0 (Set.range input)) :
    restrictLeft a ∈ insert 0 (Set.range (input (ι := ι))) := by
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
  · exact Set.mem_insert _ _
  · cases i with
    | inl i =>
      have eq : restrictLeft (input (.inl i : ι ⊕ κ)) = input i := by
        funext j
        simp [restrictLeft, input]
      rw [eq]
      exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
    | inr i =>
      have eq : restrictLeft (input (.inr i : ι ⊕ κ)) = 0 := by
        funext j
        simp [restrictLeft, input]
      rw [eq]
      exact Set.mem_insert _ _

/-- Restricting the other input block to zero and selecting the first outputs
preserves the XOR budget, even if the original circuit mixes the blocks. -/
theorem left_block_restrict [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι F₂} {B : Matrix ι κ F₂} {C : Matrix κ ι F₂} {D : Matrix κ κ F₂}
    {g : Nat} (h : XORWithin (Matrix.fromBlocks A B C D) g) : XORWithin A g := by
  obtain ⟨n, hn, wires, p, hw⟩ := h
  obtain ⟨out, proof, hout⟩ := Program.map restrictLeft restrict_input
    (fun a b c (hc : AddGate a b c) => show AddGate (restrictLeft a) (restrictLeft b)
      (restrictLeft c) from congrArg restrictLeft hc) p
  exact ⟨n, hn, out, proof, fun i => hout _ (hw (.inl i))⟩

theorem padded_restrict {N g : Nat} (h : XORWithin (paddedZeta N) g) :
    XORWithin (zeta (Nat.log 2 N)) g :=
  left_block_restrict h

private theorem scale_le (N : Nat) (hN : 2 ≤ N) :
    (N : ℝ) * √(Real.logb 2 N) ≤ 4 * (2 : ℝ)^(Nat.log 2 N) * √(Nat.log 2 N : ℝ) := by
  let k := Nat.log 2 N
  have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hwidth : (N : ℝ) ≤ (2 : ℝ)^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < N by exact_mod_cast (show 0 < N by omega)) hwidth
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hlog' : Real.logb 2 N ≤ 4 * (k : ℝ) := by push_cast at hlog; linarith
  have hroot := Real.sqrt_le_sqrt hlog'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at hroot
  calc
    _ ≤ (2 : ℝ)^(k+1) * (2 * √(k : ℝ)) :=
      mul_le_mul hwidth hroot (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem padded_synthesis_lower (h : ZetaAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ g : Nat,
      (CliffordWithin (paddedZeta N) g → c * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ)) ∧
      (LinearWithin (paddedZeta N) g → c * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ)) := by
  obtain ⟨c, hc, k₀, h⟩ := h
  refine ⟨c / 16, by positivity, max 2 (2^k₀), fun N hN g => ?_⟩
  have hk : k₀ ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) ((le_max_right _ _).trans hN)
  have scale := mul_le_mul_of_nonneg_left (scale_le N ((le_max_left _ _).trans hN))
    (show 0 ≤ c / 16 by positivity)
  have cliff : CliffordWithin (paddedZeta N) g → c / 16 * (N : ℝ) * √(Real.logb 2 N) ≤ (g : ℝ) := by
    intro hg
    have bound := h _ hk _ (padded_restrict (clifford_to_xor hg))
    push_cast at bound
    linarith only [bound, scale]
  exact ⟨cliff, fun hg => cliff (linear_to_clifford hg)⟩

end Superlinear
