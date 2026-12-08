module

public import Superlinear.QuantumReversibleGates
import Mathlib.Logic.Equiv.Fin.Basic

public section

namespace Superlinear.ExactQuantum
open scoped Kronecker

variable {ι κ : Type*} {library : ι → Gate} {extra : κ → Gate} {n s : ℕ}

/-- Disjoint union of two gate libraries. -/
abbrev unionLibrary (a : ι → Gate) (b : κ → Gate) : ι ⊕ κ → Gate := Sum.elim a b

private def liftL (g : Placement library n) : Placement (unionLibrary library extra) n := ⟨.inl g.symbol, g.wires⟩
private def liftR (g : Placement extra n) : Placement (unionLibrary library extra) n := ⟨.inr g.symbol, g.wires⟩

private theorem left_circuitMatrix (C : Circuit library n) :
    circuitMatrix (fun t => (unionLibrary library extra t).matrix) (C.map liftL) =
      circuitMatrix (fun t => (library t).matrix) C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [List.map_cons, circuitMatrix, circuitMatrix, ih]
    rfl

private theorem right_circuitMatrix (C : Circuit extra n) :
    circuitMatrix (fun t => (unionLibrary library extra t).matrix) (C.map liftR) =
      circuitMatrix (fun t => (extra t).matrix) C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [List.map_cons, circuitMatrix, circuitMatrix, ih]
    rfl

abbrev padRegister (n s : ℕ) : Fin n ⊕ Fin s ≃ Fin (n+s) := finSumFinEquiv

abbrev padInput {α : Type*} (input : α ↪ Fin n) (s : ℕ) : α ↪ Fin (n+s) :=
  input.trans (leftRegister (padRegister n s))

noncomputable def padBasis (x : Basis n) (s : ℕ) : Basis (n+s) :=
  (splitRegister (padRegister n s)).symm (x, fun _ => false)

@[simp] theorem padBasis_left (x : Basis n) (s : ℕ) (i : Fin n) :
    padBasis x s (Fin.castAdd s i) = x i :=
  congrFun (congrArg Prod.fst ((splitRegister (padRegister n s)).apply_symm_apply (x, fun _ => false))) i

@[simp] theorem padBasis_work (x : Basis n) (i : ℕ) (hi : i < s) :
    padBasis x s (work i hi) = false :=
  congrFun (congrArg Prod.snd ((splitRegister (padRegister n s)).apply_symm_apply (x, fun _ => false))) ⟨i, hi⟩

private abbrev padCircuit (s : ℕ) (C : Circuit library n) : Circuit library (n+s) :=
  C.map (embedPlacement (leftRegister (padRegister n s)))

private theorem split_padCircuit (C : Circuit library n) (s : ℕ) :
    let e := splitRegister (padRegister n s)
    Matrix.reindex e e (circuitMatrix (fun t => (library t).matrix) (padCircuit s C)) =
      circuitMatrix (fun t => (library t).matrix) C ⊗ₖ (1 : Operator s ℂ) := by
  classical
  let e := Matrix.reindexAlgEquiv ℂ ℂ (splitRegister (padRegister n s))
  induction C with
  | nil =>
    change e 1 = (1 : Operator n ℂ) ⊗ₖ (1 : Operator s ℂ)
    rw [map_one, Matrix.one_kronecker_one]
  | cons g C ih =>
    change e (circuitMatrix _ ((g :: C).map (embedPlacement (leftRegister (padRegister n s))))) = _
    rw [List.map_cons, circuitMatrix, map_mul, circuitMatrix]
    change Matrix.reindex _ _ (circuitMatrix _ (padCircuit s C)) *
      Matrix.reindex _ _ (extend (embedPlacement (leftRegister (padRegister n s)) g) (library g.symbol).matrix) = _
    rw [ih, reindex_extend_left, ← Matrix.mul_kronecker_mul, one_mul]

private theorem pad_outcomeWeight {α : Type*} (C : Circuit library n) (input : α ↪ Fin n)
    (x : α → Bool) (y : Basis n) (z : Basis s) :
    outcomeWeight (padCircuit s C) (prepare0 (padInput input s) x)
        ((splitRegister (padRegister n s)).symm (y, z)) =
      if z = (fun _ => false) then outcomeWeight C (prepare0 input x) y else 0 := by
  classical
  let e := splitRegister (padRegister n s)
  have he : circuitMatrix (fun t => (library t).matrix) (padCircuit s C) (e.symm (y, z))
      (prepare0 (padInput input s) x) =
    circuitMatrix (fun t => (library t).matrix) C y (prepare0 input x) *
      (1 : Operator s ℂ) z (fun _ => false) := by
    calc
      _ = Matrix.reindex e e (circuitMatrix (fun t => (library t).matrix) (padCircuit s C))
          (y, z) (e (prepare0 (padInput input s) x)) := by
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      _ = _ := by
        rw [split_padCircuit]
        exact congrArg (fun v => (circuitMatrix (fun t => (library t).matrix) C ⊗ₖ (1 : Operator s ℂ))
          (y, z) v) (split_prepare0 (padRegister n s) input x)
  rw [outcomeWeight, he, Matrix.one_apply]
  by_cases hz : z = fun _ => false <;> simp [hz, outcomeWeight]

/-- Add clean workspace, append a basis permutation, and measure its flag. -/
theorem append_permutation {α : Type*} (C : Circuit library n) (Q : Circuit extra (n+s))
    (p : Equiv.Perm (Basis (n+s))) (hp : circuitMatrix (fun t => (extra t).matrix) Q = permutationOperator p) :
    ∃ D : Circuit (unionLibrary library extra) (n+s),
      multiGateCount D = multiGateCount C + multiGateCount Q ∧
        ∀ (input : α ↪ Fin n) (x : α → Bool) (out : Fin (n+s)),
          acceptance D out (prepare0 (padInput input s) x) =
            ∑ y : Basis n, if p (padBasis y s) out then outcomeWeight C (prepare0 input x) y else 0 := by
  classical
  let L : Circuit (unionLibrary library extra) (n+s) := (padCircuit s C).map liftL
  let R : Circuit (unionLibrary library extra) (n+s) := Q.map liftR
  refine ⟨L ++ R, ?_, ?_⟩
  · rw [multiGateCount_append]
    simp [L, R, multiGateCount, List.countP_map, liftL, liftR, embedPlacement, Function.comp_def]
    rfl
  · intro input x out
    unfold acceptance
    simp only [L, R, circuitMatrix_append, left_circuitMatrix, right_circuitMatrix, hp]
    rw [acceptance_after_permutation, ← Equiv.sum_comp (splitRegister (padRegister n s)).symm,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [pad_outcomeWeight, padBasis]
      rfl
    · intro z _ hz
      simp [pad_outcomeWeight, hz]
    · simp

theorem prepend_permutation (C : Circuit library n) (Q : Circuit extra n) (p : Equiv.Perm (Basis n))
    (hp : circuitMatrix (fun t => (extra t).matrix) Q = permutationOperator p) :
    ∃ D : Circuit (unionLibrary library extra) n,
      multiGateCount D = multiGateCount C + multiGateCount Q ∧
      ∀ (out : Fin n) (x : Basis n), acceptance D out x = acceptance C out (p x) := by
  refine ⟨Q.map liftR ++ C.map liftL, ?_, ?_⟩
  · rw [multiGateCount_append, add_comm]
    simp [multiGateCount, List.countP_map, liftL, liftR, Function.comp_def]
    rfl
  · intro out x
    unfold acceptance
    simp only [circuitMatrix_append, left_circuitMatrix, right_circuitMatrix, hp, mul_permutationOperator_apply]

/-- Initialize a larger input with the supplied bits at distinct addresses and fixed bits elsewhere. -/
@[expose] noncomputable def fillInputs {α β : Type*} (p : α ↪ β) (fixed : β → Bool)
    (x : α → Bool) : β → Bool := by
  classical
  exact fun q => if h : q ∈ Set.range p then x (Classical.choose h) else fixed q

@[simp] theorem fillInputs_on {α β : Type*} (p : α ↪ β) (fixed : β → Bool) (x : α → Bool) (i : α) :
    fillInputs p fixed x (p i) = x i := by
  have h : p i ∈ Set.range p := ⟨i, rfl⟩
  simp only [fillInputs, dite_eq_left h]
  exact congrArg x (p.injective (Classical.choose_spec h))

theorem fillInputs_off {α β : Type*} (p : α ↪ β) (fixed : β → Bool) (x : α → Bool) (i : β)
    (hi : i ∉ Set.range p) : fillInputs p fixed x i = fixed i := by
  simp only [fillInputs, dite_eq_right hi]

/-- Fixed input bits cost no multiqubit gates. -/
theorem fixed_input_reduction {α β : Type*} [Fintype β] (C : Circuit library n)
    (input : β ↪ Fin n) (p : α ↪ β) (fixed : β → Bool) :
    ∃ D : Circuit (unionLibrary library reversibleLibrary) n,
      multiGateCount D = multiGateCount C ∧
        ∀ out x, acceptance D out (prepare0 (p.trans input) x) =
          acceptance C out (prepare0 input (fillInputs p fixed x)) := by
  classical
  let S := (Finset.univ.filter (fun i : β => i ∉ Set.range p ∧ fixed i = true)).map input
  obtain ⟨Q, q, hcost, hmatrix, hflip⟩ := single_qubit_flips S
  obtain ⟨D, hD, hacc⟩ := prepend_permutation C Q q hmatrix
  refine ⟨D, by rw [hD, hcost, Nat.add_zero], ?_⟩
  intro out x
  rw [hacc]
  congr 1
  funext k
  rw [hflip]
  by_cases hk : k ∈ Set.range input
  · obtain ⟨i, rfl⟩ := hk
    rw [prepare0_on]
    have hS : input i ∈ S ↔ i ∉ Set.range p ∧ fixed i = true := by
      simp [S]
    by_cases hi : i ∈ Set.range p
    · obtain ⟨j, rfl⟩ := hi
      have he : input (p j) ∉ S := mt hS.mp (fun h => h.1 ⟨j, rfl⟩)
      rw [ite_eq_right he, fillInputs_on]
      exact prepare0_on (p.trans input) x j
    · have hnot : input i ∉ Set.range (p.trans input) := by
        rintro ⟨j, hj⟩
        exact hi ⟨j, input.injective hj⟩
      rw [prepare0_off _ _ _ hnot, fillInputs_off _ _ _ _ hi]
      cases hb : fixed i <;> simp [hS, hi, hb]
  · have hs : k ∉ S := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact hk ⟨i, hi⟩
    have hp : k ∉ Set.range (p.trans input) := fun ⟨i, hi⟩ => hk ⟨p i, hi⟩
    rw [ite_eq_right hs, prepare0_off _ _ _ hp, prepare0_off _ _ _ hk]

end Superlinear.ExactQuantum
