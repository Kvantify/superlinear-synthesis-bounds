module

public import Superlinear.ZetaStatement
public import Superlinear.Linear
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Superlinear

theorem cube_card (k : Nat) : Fintype.card (Cube k) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Bool × Cube k) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

theorem zeta_entry (k : Nat) (s t : Cube k) :
    zeta k s t = if ∀ i, cubeBit k t i = true → cubeBit k s i = true then 1 else 0 := by
  induction k with
  | zero => simp [zeta]
  | succ k ih =>
    obtain ⟨b, s⟩ := s
    obtain ⟨d, t⟩ := t
    cases b <;> cases d <;> simp [zeta, cubeBit, Fin.forall_fin_succ, ih]

private def liftCX (b : Bool) (g : CX ι) : CX (Bool × ι) :=
  ⟨(b, g.control), (b, g.target), fun h => g.distinct (congrArg Prod.snd h)⟩

private def topCX (i : ι) : CX (Bool × ι) :=
  ⟨(false, i), (true, i), fun h => Bool.false_ne_true (congrArg Prod.fst h)⟩

private def runCX [DecidableEq ι] [Add V] (gs : List (CX ι)) (x : ι → V) : ι → V :=
  gs.foldl (fun x g => g.apply x) x

private theorem run_lift [DecidableEq ι] [Add V] (gs : List (CX ι))
    (x : Bool × ι → V) (b d : Bool) (i : ι) :
    runCX (gs.map (liftCX b)) x (d, i) =
      if d = b then runCX gs (fun j => x (d, j)) i else x (d, i) := by
  induction gs generalizing x with
  | nil => by_cases h : d = b <;> simp [runCX, h]
  | cons g gs ih =>
    simp only [runCX, List.map_cons, List.foldl_cons]
    change runCX (gs.map (liftCX b)) ((liftCX b g).apply x) (d, i) = _
    rw [ih]
    by_cases h : d = b
    · subst d
      have eq : (fun j => (liftCX b g).apply x (b, j)) =
          g.apply (fun j => x (b, j)) := by
        funext j
        simp [CX.apply, liftCX, Prod.mk.injEq]
      simp only [eq_self, ite_true, eq, runCX]
    · simp [CX.apply, liftCX, Prod.mk.injEq, h]

private theorem run_top [DecidableEq ι] [Add V] (is : List ι) (h : is.Nodup)
    (x : Bool × ι → V) (b : Bool) (i : ι) :
    runCX (is.map topCX) x (b, i) =
      if b && decide (i ∈ is) then x (b, i) + x (false, i) else x (b, i) := by
  induction is generalizing x with
  | nil => simp [runCX]
  | cons j js ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp h
    simp only [runCX, List.map_cons, List.foldl_cons]
    change runCX (js.map topCX) ((topCX j).apply x) (b, i) = _
    rw [ih hu]
    cases b
    · simp [CX.apply, topCX]
    · by_cases hi : i = j
      · subst i
        simp [CX.apply, topCX, hn]
      · simp [CX.apply, topCX, hi, Prod.mk.injEq]

private def cubes : (k : Nat) → List (Cube k)
  | 0 => [()]
  | k + 1 => (cubes k).map (false, ·) ++ (cubes k).map (true, ·)

private theorem mem_cubes (k : Nat) (i : Cube k) : i ∈ cubes k := by
  induction k with
  | zero => cases i; simp [cubes]
  | succ k ih =>
    obtain ⟨b, i⟩ := i
    cases b <;> simp [cubes, List.mem_map, ih i]

private theorem cubes_nodup (k : Nat) : (cubes k).Nodup := by
  induction k with
  | zero => simp [cubes]
  | succ k ih =>
    change ((cubes k).map (false, ·) ++ (cubes k).map (true, ·)).Nodup
    rw [List.nodup_append]
    refine ⟨ih.map (fun _ _ h => congrArg Prod.snd h),
      ih.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    simp

private theorem cubes_length (k : Nat) : (cubes k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((cubes k).map (false, ·) ++ (cubes k).map (true, ·)).length = _
    rw [List.length_append, List.length_map, List.length_map, ih, pow_succ]
    omega

/-- An in-place subset zeta circuit in membership-bit order. -/
def zetaCircuit : (k : Nat) → List (CX (Cube k))
  | 0 => []
  | k + 1 =>
      (zetaCircuit k).map (liftCX false) ++
      (zetaCircuit k).map (liftCX true) ++
      (cubes k).map topCX

theorem zetaCircuit_length (k : Nat) : 2 * (zetaCircuit k).length = k * 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [zetaCircuit]
    rw [List.length_append, List.length_append, List.length_map, List.length_map,
      List.length_map, cubes_length, pow_succ]
    calc
      _ = 2 * (2 * (zetaCircuit k).length) + 2 * 2^k := by ring
      _ = _ := by rw [ih]; ring

private theorem run_apply [DecidableEq ι] [Add V] (gs : List (CX ι))
    (x : ι → κ → V) (i : ι) (j : κ) :
    runCX gs x i j = runCX gs (fun r => x r j) i := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change runCX gs (g.apply x) i j = runCX gs (g.apply fun r => x r j) i
    rw [ih]
    congr 1
    funext r
    simp [CX.apply]
    split <;> rfl

private theorem run_zero [DecidableEq ι] [AddZeroClass V] (gs : List (CX ι)) :
    runCX gs (0 : ι → V) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have eq : g.apply (0 : ι → V) = 0 := by
      funext i
      simp [CX.apply]
    change runCX gs (g.apply 0) = 0
    rw [eq, ih]

theorem zetaCircuit_rows (k : Nat) :
    linearRows (zetaCircuit k) = zeta k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext ⟨b, i⟩ ⟨d, j⟩
    change runCX (zetaCircuit (k+1)) (input (ι := Bool × Cube k)) (b, i) (d, j) = _
    rw [zetaCircuit]
    unfold runCX
    rw [List.foldl_append, List.foldl_append]
    change runCX ((cubes k).map topCX)
      (runCX ((zetaCircuit k).map (liftCX true))
        (runCX ((zetaCircuit k).map (liftCX false)) (input (ι := Bool × Cube k)))) (b, i) (d, j) = _
    rw [run_top _ (cubes_nodup k)]
    have coeff (a : Bool) :
        runCX (zetaCircuit k) (fun s => input (ι := Bool × Cube k) (a, s)) i (d, j) =
          if a = d then zeta k i j else 0 := by
      rw [run_apply]
      by_cases h : a = d
      · have eq : (fun r => input (ι := Bool × Cube k) (a, r) (d, j)) =
            fun r => input r j := by
          funext r
          simp [input, Prod.mk.injEq, h]
        rw [eq]
        have entry : runCX (zetaCircuit k) (input (ι := Cube k)) i j = zeta k i j :=
          congrFun (congrFun ih i) j
        rw [run_apply] at entry
        simpa only [h, ite_true] using entry
      · have eq : (fun r => input (ι := Bool × Cube k) (a, r) (d, j)) = 0 := by
          funext r
          simp [input, Prod.mk.injEq, h]
        simp [eq, h, run_zero]
    have lane (a : Bool) :
        runCX ((zetaCircuit k).map (liftCX true))
          (runCX ((zetaCircuit k).map (liftCX false)) (input (ι := Bool × Cube k)))
          (a, i) (d, j) = if a = d then zeta k i j else 0 := by
      rw [run_lift]
      cases a
      · simpa only [Bool.false_eq_true, ite_false, run_lift, eq_self, ite_true] using coeff false
      · have eq : (fun s => runCX ((zetaCircuit k).map (liftCX false)) input (true, s)) =
            fun s => input (true, s) := by
          funext s
          rw [run_lift]
          simp
        simpa only [eq_self, ite_true, eq] using coeff true
    cases b <;> cases d <;> simp [lane, zeta, mem_cubes]

open scoped Kronecker

private def zetaBit : Matrix Bool Bool F₂ :=
  Matrix.of fun s t => if t && !s then 0 else 1

theorem zeta_involutive (k : Nat) : zeta k * zeta k = 1 := by
  induction k with
  | zero =>
    have h : zeta 0 = 1 := by ext ⟨⟩ ⟨⟩; rfl
    rw [h, one_mul]
  | succ k ih =>
    have h : zeta (k+1) = zetaBit ⊗ₖ zeta k := by
      apply Matrix.ext
      intro ⟨s, i⟩ ⟨t, j⟩
      cases s <;> cases t <;> simp [Matrix.kroneckerMap, zetaBit, zeta]
    have hbit : zetaBit * zetaBit = 1 := by
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;> decide
    rw [h, ← Matrix.mul_kronecker_mul, hbit, ih, Matrix.one_kronecker_one]

theorem zeta_upper (k : Nat) : LinearWithin (zeta k) (k * 2^k / 2) := by
  refine ⟨zetaCircuit k, ?_, zetaCircuit_rows k⟩
  have h := zetaCircuit_length k
  omega

theorem zeta_lower (h : ZetaAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (CliffordWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) ∧
      (LinearWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) := by
  obtain ⟨c, hc, k₀, h⟩ := h
  refine ⟨c / 4, by positivity, k₀, fun k hk g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have bound := h k hk (4 * g) (clifford_to_xor hg)
    push_cast at bound
    linarith
  · have bound := h k hk (4 * g) (clifford_to_xor (linear_to_clifford hg))
    push_cast at bound
    linarith

theorem zeta_cost_range (h : ZetaAdditiveLowerBound) :
    (∀ k, cliffordCost (zeta k) ≤ linearCost (zeta k) ∧ linearCost (zeta k) ≤ k * 2^k / 2) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀,
      c * (2 : ℝ)^k * √(k : ℝ) ≤ (cliffordCost (zeta k) : ℝ) := by
  have inv (k : Nat) : (zeta k).det ≠ 0 := Matrix.det_ne_zero_of_right_inverse (zeta_involutive k)
  refine ⟨fun k => ⟨(minimum_comparisons (zeta k) (inv k)).2.2, ?_⟩, ?_⟩
  · exact Nat.sInf_le (s := {g | LinearWithin (zeta k) g}) (zeta_upper k)
  · obtain ⟨c, hc, k₀, bounds⟩ := zeta_lower h
    exact ⟨c, hc, k₀, fun k hk => (bounds k hk _).1 (clifford_minimum (inv k))⟩

end Superlinear
