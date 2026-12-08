module

public import Superlinear.QuantumRegisterMeasurement
public import Mathlib.LinearAlgebra.Matrix.Permutation

public section

namespace Superlinear.ExactQuantum

variable {ι : Type*} {library : ι → Gate} {n : ℕ}

/-- The matrix of a basis permutation sends the column for `x` to the row for `p x`. -/
@[expose] noncomputable def permutationOperator (p : Equiv.Perm (Basis n)) : Operator n ℂ :=
  Matrix.permMatrixHom p

theorem permutationOperator_apply (p : Equiv.Perm (Basis n)) (x y : Basis n) :
    permutationOperator p y x = if y = p x then 1 else 0 := by
  classical
  have he : p.symm y = x ↔ y = p x := p.symm_apply_eq
  simp [permutationOperator, Matrix.permMatrixHom_apply, PEquiv.toMatrix_apply, he, Equiv.Perm.inv_def]

theorem permutationOperator_unitary (p : Equiv.Perm (Basis n)) : permutationOperator p ∈ unitary _ := by
  classical
  have hstar : star (permutationOperator p) = (Matrix.permMatrixHom (R := ℂ)) p⁻¹ := by
    simp [permutationOperator, Matrix.permMatrixHom_apply, Matrix.star_eq_conjTranspose]
  exact ⟨by rw [hstar, permutationOperator, ← map_mul, inv_mul_cancel, map_one],
    by rw [hstar, permutationOperator, ← map_mul, mul_inv_cancel, map_one]⟩

/-- Apply a local basis permutation to the selected wires. -/
@[expose] noncomputable def extendBasisPermutation (g : Placement library n)
    (p : Equiv.Perm (Basis (library g.symbol).arity)) : Equiv.Perm (Basis n) :=
  ((splitBasis g).trans (p.prodCongr (Equiv.refl _))).trans (splitBasis g).symm

theorem extendBasisPermutation_apply (g : Placement library n)
    (p : Equiv.Perm (Basis (library g.symbol).arity)) (x : Basis n) :
    extendBasisPermutation g p x = replaceBits g x (p (x ∘ g.wires)) := by
  symm
  apply (replaceBits_eq_iff g _ _ _).mpr
  have h := (splitBasis g).apply_symm_apply ((p.prodCongr (Equiv.refl _)) (splitBasis g x))
  constructor
  · intro q hq
    exact congrFun (congrArg Prod.snd h) ⟨q, hq⟩
  · exact congrArg Prod.fst h

theorem extend_permutationOperator (g : Placement library n)
    (p : Equiv.Perm (Basis (library g.symbol).arity)) :
    extend g (permutationOperator p) = permutationOperator (extendBasisPermutation g p) := by
  classical
  ext y x
  rw [permutationOperator_apply, extendBasisPermutation_apply]
  change (if ∀ q, q ∉ Set.range g.wires → y q = x q then
    permutationOperator p (y ∘ g.wires) (x ∘ g.wires) else 0) = _
  rw [permutationOperator_apply, ← ite_and]
  have h : y = replaceBits g x (p (x ∘ g.wires)) ↔
      (∀ q, q ∉ Set.range g.wires → y q = x q) ∧ y ∘ g.wires = p (x ∘ g.wires) :=
    eq_comm.trans (replaceBits_eq_iff g _ _ _)
  simp only [h]

/-- A reversible basis computation permutes amplitude rows when appended to a circuit. -/
theorem permutationOperator_mul_apply (p : Equiv.Perm (Basis n)) (A : Operator n ℂ) (x y : Basis n) :
    (permutationOperator p * A : Operator n ℂ) y x = A (p.symm y) x := by
  classical
  rw [Matrix.mul_apply]
  simp only [permutationOperator_apply, ← Equiv.symm_apply_eq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem mul_permutationOperator_apply (p : Equiv.Perm (Basis n)) (A : Operator n ℂ) (x y : Basis n) :
    (A * permutationOperator p : Operator n ℂ) y x = A y (p x) := by
  classical
  rw [Matrix.mul_apply]
  simp only [permutationOperator_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Permutations give the expected measurement on any subset of the input basis states. -/
theorem acceptance_after_permutation (C : Circuit library n) (p : Equiv.Perm (Basis n))
    (x : Basis n) (out : Fin n) :
    (∑ y : Basis n, if y out then Complex.normSq
      ((permutationOperator p * circuitMatrix (fun s => (library s).matrix) C : Operator n ℂ) y x) else 0) =
    ∑ y : Basis n, if p y out then outcomeWeight C x y else 0 := by
  classical
  rw [← Equiv.sum_comp p]
  simp only [permutationOperator_mul_apply, Equiv.symm_apply_apply, outcomeWeight]

end Superlinear.ExactQuantum
