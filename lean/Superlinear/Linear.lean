module

public import Superlinear.Transfer
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Transvection

public section

namespace Superlinear

open Matrix

private def flip (g : CX ι) : CX ι := ⟨g.target, g.control, Ne.symm g.distinct⟩

private def elementary [DecidableEq ι] (g : CX ι) : Matrix ι ι F₂ :=
  1 + Matrix.single g.target g.control 1

private theorem elementary_mul [Fintype ι] [DecidableEq ι] (g : CX ι)
    (A : Matrix ι κ F₂) : elementary g * A = Matrix.of (g.apply A) := by
  ext i j
  by_cases hi : i = g.target
  · subst i
    simp [elementary, Matrix.add_mul, CX.apply, Matrix.single_mul_apply_same]
  · simp [elementary, Matrix.add_mul, CX.apply, hi]

private theorem elementary_transpose [DecidableEq ι] (g : CX ι) :
    (elementary (flip g)).transpose = elementary g := by
  simp [elementary, flip, Matrix.transpose_single]

private theorem elementary_sq [Fintype ι] [DecidableEq ι] (g : CX ι) :
    elementary g * elementary g = 1 := by
  have zero : ∀ x : F₂, x + x = 0 := by decide
  have h : Matrix.single g.target g.control (1 : F₂) +
      Matrix.single g.target g.control 1 = (0 : Matrix ι ι F₂) := by
    ext i j
    exact zero _
  rw [elementary, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, one_mul, mul_one,
    Matrix.single_mul_single_of_ne 1 _ _ _ g.distinct, one_mul, add_zero, add_assoc, h, add_zero]

private def block [DecidableEq ι] (X Z : Matrix ι ι F₂) : Tableau ι :=
  ⟨fun i j => if j.2 = 0 then X i j.1 else 0,
   fun i j => if j.2 = 1 then Z i j.1 else 0⟩

private theorem identity_block [DecidableEq ι] :
    identity (ι := ι) = block 1 1 := by
  ext i j
  · by_cases h : j.2 = 0 <;> simp [identity, block, input, Matrix.one_apply, Prod.ext_iff,
      h, eq_comm (a := (0 : Fin 2)) (b := j.2)]
  · by_cases h : j.2 = 1 <;> simp [identity, block, input, Matrix.one_apply, Prod.ext_iff,
      h, eq_comm (a := (1 : Fin 2)) (b := j.2)]

private theorem cnot_block [Fintype ι] [DecidableEq ι] (g : CX ι)
    (X Z : Matrix ι ι F₂) :
    (CliffordGate.cnot g).apply (block X Z) =
      block (elementary g * X) (elementary (flip g) * Z) := by
  rw [elementary_mul, elementary_mul]
  ext i j
  · by_cases hj : j.2 = 0 <;> by_cases hi : i = g.target <;>
      simp [block, CliffordGate.apply, CX.apply, hj, hi]
  · by_cases hj : j.2 = 1 <;> by_cases hi : i = g.control <;>
      simp [block, CliffordGate.apply, CX.apply, flip, hj, hi]

private theorem run_block [Fintype ι] [DecidableEq ι] (gs : List (CX ι))
    (X Z : Matrix ι ι F₂) (h : Z.transpose * X = 1) :
    BasisTableau (gs.foldl (fun rows g => Matrix.of (g.apply rows)) X)
      ((gs.map CliffordGate.cnot).foldl (fun a g => g.apply a) (block X Z)) := by
  induction gs generalizing X Z with
  | nil =>
    refine ⟨fun _ _ => by simp [block], fun _ _ => by simp [block],
      fun _ _ => by simp [block], ?_⟩
    change (Matrix.of fun i j => (block X Z).z i (j, 1)).transpose * X = 1
    have hz : (Matrix.of fun i j => (block X Z).z i (j, 1)) = Z := by
      ext i j
      simp [block]
    rw [hz, h]
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons, cnot_block]
    rw [← elementary_mul]
    apply ih
    rw [Matrix.transpose_mul, elementary_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (elementary g), elementary_sq, one_mul, h]

theorem linear_to_clifford [Fintype ι] [DecidableEq ι] {A : Matrix ι ι F₂} {g : Nat}
    (h : LinearWithin A g) : CliffordWithin A g := by
  obtain ⟨gs, hg, rfl⟩ := h
  have cost (hs : List (CX ι)) : cnotCost (hs.map CliffordGate.cnot) = hs.length := by
    induction hs with
    | nil => rfl
    | cons g gs ih => simpa [cnotCost, CliffordGate.cost, Nat.add_comm] using ih
  refine ⟨gs.map CliffordGate.cnot, (cost gs).le.trans hg, ?_⟩
  unfold linearRows cliffordRows
  rw [identity_block]
  have hi : Matrix.of (input (ι := ι)) = 1 := by
    ext i j
    simp [input, Matrix.one_apply]
  rw [hi]
  exact run_block gs 1 1 (by simp)

private theorem fold_mul [Fintype ι] [DecidableEq ι] (gs : List (CX ι))
    (X Y : Matrix ι ι F₂) :
    gs.foldl (fun rows g => Matrix.of (g.apply rows)) (X * Y) =
      gs.foldl (fun rows g => Matrix.of (g.apply rows)) X * Y := by
  induction gs generalizing X with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [← elementary_mul g (X * Y), ← elementary_mul g X, ← Matrix.mul_assoc, ih]

private theorem input_eq_one [DecidableEq ι] : Matrix.of (input (ι := ι)) = 1 := by
  ext i j
  simp [input, Matrix.one_apply]

private theorem linearRows_append [Fintype ι] [DecidableEq ι] (gs hs : List (CX ι)) :
    linearRows (gs ++ hs) = linearRows hs * linearRows gs := by
  simp only [linearRows, List.foldl_append, input_eq_one]
  nth_rw 1 [← Matrix.one_mul (List.foldl _ _ gs)]
  rw [fold_mul]

theorem linear_realizable [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂)
    (hA : A.det ≠ 0) : ∃ g, LinearWithin A g := by
  suffices ∃ gs : List (CX ι), linearRows gs = A by
    obtain ⟨gs, hgs⟩ := this
    exact ⟨gs.length, gs, le_rfl, hgs⟩
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ A hA
  · intro d hd
    refine ⟨[], ?_⟩
    change Matrix.of input = diagonal d
    rw [input_eq_one]
    have hn (i : ι) : d i ≠ 0 := by
      intro hi
      apply hd
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hbit : ∀ x : F₂, x ≠ 0 → x = 1 := by decide
    simp [show d = 1 from funext (fun i => hbit _ (hn i))]
  · intro t
    have bit : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
    rcases bit t.c with h | h
    · exact ⟨[], by simp [linearRows, input_eq_one, Matrix.TransvectionStruct.toMatrix, h]⟩
    · let g : CX ι := ⟨t.j, t.i, Ne.symm t.hij⟩
      refine ⟨[g], ?_⟩
      simp only [linearRows, List.foldl_cons, List.foldl_nil, input_eq_one, ← elementary_mul,
        Matrix.mul_one, elementary, g, Matrix.TransvectionStruct.toMatrix, Matrix.transvection, h]
  · intro A B _ _ hA hB
    obtain ⟨gs, hgs⟩ := hA
    obtain ⟨hs, hhs⟩ := hB
    exact ⟨hs ++ gs, by rw [linearRows_append, hgs, hhs]⟩

theorem clifford_minimum [Fintype ι] [DecidableEq ι] {A : Matrix ι ι F₂}
    (hA : A.det ≠ 0) : CliffordWithin A (cliffordCost A) := by
  obtain ⟨g, hg⟩ := linear_realizable A hA
  exact Nat.sInf_mem (show {g | CliffordWithin A g}.Nonempty from ⟨g, linear_to_clifford hg⟩)

theorem clifford_minimum_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι F₂}
    (hA : A.det ≠ 0) (g : Nat) : CliffordWithin A g ↔ cliffordCost A ≤ g := by
  constructor
  · exact fun h => Nat.sInf_le (s := {g | CliffordWithin A g}) h
  · intro h
    obtain ⟨gs, hg, ha⟩ := clifford_minimum hA
    exact ⟨gs, hg.trans h, ha⟩

theorem minimum_comparisons [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂)
    (hA : A.det ≠ 0) :
    xorCost A ≤ linearCost A ∧ xorCost A ≤ 4 * cliffordCost A ∧
      cliffordCost A ≤ linearCost A := by
  have hn : {g | LinearWithin A g}.Nonempty := linear_realizable A hA
  have lin : LinearWithin A (linearCost A) := Nat.sInf_mem hn
  have cl := clifford_minimum hA
  exact ⟨Nat.sInf_le (s := {g | XORWithin A g}) (linear_to_xor lin),
    Nat.sInf_le (s := {g | XORWithin A g}) (clifford_to_xor cl),
    Nat.sInf_le (s := {g | CliffordWithin A g}) (linear_to_clifford lin)⟩

end Superlinear
