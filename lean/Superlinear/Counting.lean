module

public import Superlinear.Linear
public import Superlinear.WorstCaseStatement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

namespace Superlinear

private abbrev Register (ι : Type*) (budget : Nat) := (ι ⊕ Unit) ⊕ Fin budget
private abbrev Tape (ι : Type*) (budget : Nat) :=
  Fin budget → Register ι budget × Register ι budget
private abbrev Code (ι : Type*) (budget : Nat) := Tape ι budget × (ι → Register ι budget)

private def initialRegister [DecidableEq ι] : Register ι budget → Form ι
  | .inl (.inl i) => input i
  | .inl (.inr _) | .inr _ => 0

/-- All programs of size at most the budget can use this fixed register layout.
Future gate registers start at zero and the claimed encoding never reads them. -/
private def evalTape [DecidableEq ι] (t : Tape ι budget) : Nat → Register ι budget → Form ι
  | 0 => initialRegister
  | k + 1 => fun r =>
    if h : k < budget then
      if r = .inr ⟨k, h⟩ then evalTape t k (t ⟨k, h⟩).1 + evalTape t k (t ⟨k, h⟩).2
      else evalTape t k r
    else evalTape t k r

private def valid (k : Nat) : Register ι budget → Prop
  | .inl _ => True
  | .inr j => j.val < k

private theorem tape_prefix [DecidableEq ι] (t u : Tape ι budget) (k : Nat)
    (h : ∀ j : Fin budget, j.val < k → t j = u j) :
    evalTape t k = evalTape u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun j hj => h j (by omega))
    funext r
    by_cases hk : k < budget
    · simp [evalTape, hk, prev, h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · simp [evalTape, hk, prev]

private theorem register_unchanged [DecidableEq ι] (t : Tape ι budget)
    (k : Nat) (r : Register ι budget) (h : valid k r) :
    evalTape t (k + 1) r = evalTape t k r := by
  by_cases hk : k < budget
  · have ne : r ≠ .inr ⟨k, hk⟩ := by
      intro eq
      subst r
      exact Nat.lt_irrefl _ h
    simp [evalTape, hk, ne]
  · simp [evalTape, hk]

private theorem register_retained [DecidableEq ι] (t : Tape ι budget)
    (r : Register ι budget) {k l : Nat} (h : valid k r) (hle : k ≤ l) :
    evalTape t l r = evalTape t k r := by
  induction l, hle using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    have hv : valid l r := by
      cases r with
      | inl _ => trivial
      | inr _ => exact Nat.lt_of_lt_of_le h hkl
    rw [register_unchanged t l r hv, ih]

private theorem tape_of_program [DecidableEq ι] {n budget : Nat} {wires : Set (Form ι)}
    (p : Program AddGate (insert 0 (Set.range input)) n wires) (hn : n ≤ budget) :
    ∃ t : Tape ι budget, ∀ a ∈ wires,
      ∃ r, valid n r ∧ evalTape t n r = a := by
  induction p with
  | start =>
    refine ⟨fun _ => (.inl (.inr ()), .inl (.inr ())), fun a ha => ?_⟩
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
    · exact ⟨.inl (.inr ()), trivial, rfl⟩
    · exact ⟨.inl (.inl i), trivial, rfl⟩
  | @step n wires a b c p ha hb gate ih =>
    obtain ⟨t, code⟩ := ih (by omega)
    obtain ⟨ra, hva, hea⟩ := code a ha
    obtain ⟨rb, hvb, heb⟩ := code b hb
    let j : Fin budget := ⟨n, by omega⟩
    let u : Tape ι budget := Function.update t j (ra, rb)
    have prev : evalTape u n = evalTape t n := by
      apply tape_prefix
      intro i hi
      have ne : i ≠ j := fun eq => (Nat.lt_irrefl n) (by simp [eq, j] at hi)
      simp [u, ne]
    refine ⟨u, fun w hw => ?_⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · refine ⟨.inr j, Nat.lt_succ_self n, ?_⟩
      have hlt : n < budget := j.isLt
      have ht : u j = (ra, rb) := by simp [u]
      simp [evalTape, hlt, show (⟨n, hlt⟩ : Fin budget) = j from rfl, ht, prev, hea, heb,
        show w = a + b from gate]
    · obtain ⟨r, hr, eq⟩ := code w hw
      have valid' : valid (n + 1) r := by
        cases r with
        | inl _ => trivial
        | inr _ => exact Nat.lt_succ_of_lt hr
      exact ⟨r, valid', by rw [register_unchanged u n r hr, prev, eq]⟩

private def decode [DecidableEq ι] (c : Code ι budget) : Matrix ι ι F₂ :=
  Matrix.of fun i => evalTape c.1 budget (c.2 i)

private theorem code_of_xor [DecidableEq ι] (A : Matrix ι ι F₂) (budget : Nat)
    (h : XORWithin A budget) : ∃ c : Code ι budget, decode c = A := by
  classical
  obtain ⟨n, hn, wires, p, hw⟩ := h
  obtain ⟨t, ht⟩ := tape_of_program p hn
  choose r vr er using fun i => ht (A i) (hw i)
  refine ⟨(t, r), ?_⟩
  apply Matrix.ext
  intro i j
  change evalTape t budget (r i) j = _
  rw [register_retained t (r i) (vr i) hn, er i]

open Matrix

private theorem description_count {T : Type*} (A : T → Matrix (Fin n) (Fin n) F₂)
    (hi : Function.Injective A) (h : ∀ t, CliffordWithin (A t) g) :
    Nat.card T ≤ (n + 1 + 4*g)^(8*g+n) := by
  classical
  have codes (t : T) : ∃ c : Code (Fin n) (4*g), decode c = A t :=
    code_of_xor (A t) (4*g) (clifford_to_xor (h t))
  choose f hf using codes
  have hif : Function.Injective f := by
    intro x y eq
    apply hi
    rw [← hf x, ← hf y, eq]
  have count := Nat.card_le_card_of_injective f hif
  rw [Nat.card_eq_fintype_card (α := Code (Fin n) (4*g))] at count
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit] at count
  rw [← pow_two, ← pow_mul, ← pow_add, show 2 * (4*g) = 8*g by omega] at count
  exact count

private theorem gl_card (n : Nat) :
    Nat.card (GL (Fin n) F₂) = ∏ j : Fin n, (2^n - 2^(j : Nat)) := by
  rw [Matrix.card_GL_field, ZMod.card]

/-- A finite form of the worst-case counting bound. The right-hand side is
the cardinality of GL(n,2), while the left counts budget-4g XOR descriptions. -/
theorem worst_case_of_count (n g : Nat)
    (h : (n + 1 + 4*g)^(8*g+n) <
      ∏ j : Fin n, (2^n - 2^(j : Nat))) :
    ∃ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 ∧ ¬ CliffordWithin A g := by
  classical
  by_contra! hAll
  have count := description_count (fun A : GL (Fin n) F₂ => A.val)
    (fun _ _ h => Units.ext h) (fun A => hAll _ (Matrix.GeneralLinearGroup.det_ne_zero A))
  rw [gl_card] at count
  exact (not_lt_of_ge count) h

private theorem count_lower (n : Nat) (hn : 1 ≤ n) :
    2^((n-1)*n) ≤ ∏ j : Fin n, (2^n - 2^(j : Nat)) := by
  calc
    _ = ∏ _ : Fin n, 2^(n-1) := by simp [pow_mul]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro i _
      have hi : (i : Nat) ≤ n-1 := by omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      have hpow : 2^n = 2^(n-1) * 2 := by
        nth_rw 1 [show n = (n-1)+1 by omega]
        rw [pow_succ]
      omega

private theorem log_small (k : Nat) (h : 8 ≤ k) : 16 * (k+1) ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem budget_count (n : Nat) (hn : 256 ≤ n) :
    let g := n^2 / (128 * (Nat.log 2 n + 1))
    (n + 1 + 4*g)^(8*g+n) * 2^(n^2/16) ≤ ∏ j : Fin n, (2^n - 2^(j : Nat)) := by
  dsimp only
  let k := Nat.log 2 n
  let g := n^2 / (128 * (k+1))
  have hk : 8 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hsmall : 16 * (k+1) ≤ n := (log_small k hk).trans
    (Nat.pow_log_le_self _ (by omega))
  have gbound : (128 * (k+1)) * g ≤ n^2 := by
    simpa [g, Nat.mul_comm] using Nat.div_mul_le_self (n^2) (128*(k+1))
  have h4g : 4*g ≤ n^2 := by
    refine (Nat.mul_le_mul_right g ?_).trans gbound
    omega
  have hn' : n + 1 ≤ n^2 := by
    have q := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
    rw [pow_two]
    omega
  have hcap : n + 1 + 4*g ≤ 2^(2*k+3) := by
    have hpow : n ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
    calc
      _ ≤ 2 * n^2 := by omega
      _ ≤ 2 * (2^(k+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow _)
      _ = _ := by
        rw [← pow_mul, ← pow_succ']
        congr 1
        omega
  have hexp : (2*k+3)*(8*g+n) + n^2/16 ≤ (n-1)*n := by
    have gl := Nat.mul_le_mul_left 3 gbound
    have nl := Nat.mul_le_mul_right n hsmall
    have scaled : 16 * ((2*k+3)*(8*g+n)) ≤ 6 * n^2 := by
      calc
        _ ≤ 16 * (3*(k+1)*(8*g+n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = 3 * ((128*(k+1))*g) + 3 * ((16*(k+1))*n) := by ring
        _ ≤ _ := by rw [pow_two] at gl ⊢; omega
    have hn2 : 2*n ≤ n^2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right n (show 2 ≤ n by omega)
    have hdiff : (n-1)*n + n = n^2 := by
      rw [← Nat.add_one_mul, show n-1+1 = n by omega, pow_two]
    have hdiv := Nat.div_mul_le_self (n^2) 16
    omega
  calc
    _ ≤ (2^(2*k+3))^(8*g+n) * 2^(n^2/16) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcap _)
    _ = 2^((2*k+3)*(8*g+n) + n^2/16) := by
      rw [← (pow_mul 2 (2*k+3) (8*g+n))]
      exact (pow_add _ _ _).symm
    _ ≤ 2^((n-1)*n) := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ _ := count_lower n (by omega)

/-- The fraction of invertible targets at the displayed CNOT budget is at most
2 to the power −⌊n²/16⌋. This integer inequality also covers an empty cheap set. -/
theorem cheap_cliffords_rare (n : Nat) (hn : 256 ≤ n) :
    let g := n^2 / (128 * (Nat.log 2 n + 1))
    Nat.card {A : GL (Fin n) F₂ // CliffordWithin A.val g} * 2^(n^2/16) ≤
      Nat.card (GL (Fin n) F₂) := by
  let g := n^2 / (128 * (Nat.log 2 n + 1))
  have count := description_count (fun A : {A : GL (Fin n) F₂ // CliffordWithin A.val g} =>
      A.val.val) (fun _ _ eq => Subtype.ext (Units.ext eq)) Subtype.property
  rw [gl_card]
  exact (Nat.mul_le_mul_right _ count).trans (budget_count n hn)

/-- An explicit budget of order n²/log₂(n) that some invertible matrix exceeds. -/
theorem worst_case_clifford (n : Nat) (hn : 256 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 ∧
      ¬ CliffordWithin A (n^2 / (128 * (Nat.log 2 n + 1))) := by
  let g := n^2 / (128 * (Nat.log 2 n + 1))
  have hpow : 1 < 2^(n^2/16) := by
    apply one_lt_pow₀ (by decide)
    have h := Nat.mul_le_mul_right n (show 1 ≤ n by omega)
    rw [pow_two]
    omega
  apply worst_case_of_count n g
  exact (lt_mul_of_one_lt_right (by positivity) hpow).trans_le (budget_count n hn)

/-- The lower bound applies even with free local Cliffords. -/
theorem worst_case_lower (n : Nat) (hn : 256 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 ∧
      worstCaseScale n / 256 < (cliffordCost A : ℝ) := by
  obtain ⟨A, hd, hncl⟩ := worst_case_clifford n hn
  refine ⟨A, hd, ?_⟩
  let k := Nat.log 2 n
  let d := 128 * (k+1)
  have hc : n^2 / d < cliffordCost A := by
    exact Nat.lt_of_not_ge (fun h => hncl ((clifford_minimum_iff hd _).2 h))
  have hmul := (Nat.div_lt_iff_lt_mul (show 0 < d by dsimp [d]; omega)).1 hc
  have castmul : (n : ℝ)^2 < (cliffordCost A : ℝ) * (d : ℝ) := by exact_mod_cast hmul
  have hn0 : n ≠ 0 := by omega
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < (2 : ℝ)^k by positivity)
    (show (2 : ℝ)^k ≤ n by exact_mod_cast Nat.pow_log_le_self 2 hn0)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have h1 : (1 : ℝ) ≤ k := by
    exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ≤ n by omega))
  have hdenom : (d : ℝ) ≤ 256 * Real.logb 2 n := by
    unfold d
    push_cast
    linarith
  have lt := castmul.trans_le (mul_le_mul_of_nonneg_left hdenom (by positivity))
  have hpos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  rw [worstCaseScale, div_div, div_lt_iff₀ (by positivity)]
  simpa only [mul_assoc, mul_comm (Real.logb 2 (n : ℝ))] using lt

/-- The counting argument and the cited upper bound give matching worst-case
orders for both synthesis models on the basis permutations. -/
theorem worst_case_order (upper : PMHLinearUpperBound) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : Nat, ∀ n ≥ n₀,
      (∀ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 →
        (cliffordCost A : ℝ) ≤ (linearCost A : ℝ) ∧
        (linearCost A : ℝ) ≤ C * worstCaseScale n) ∧
      (∃ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 ∧
        worstCaseScale n / 256 < (cliffordCost A : ℝ)) := by
  obtain ⟨C, hC, n₀, h⟩ := upper
  refine ⟨C, hC, max 256 n₀, fun n hn => ⟨?_, ?_⟩⟩
  · intro A hA
    exact ⟨by exact_mod_cast (minimum_comparisons A hA).2.2, h n ((le_max_right _ _).trans hn) A hA⟩
  · exact worst_case_lower n ((le_max_left _ _).trans hn)

end Superlinear
