module

public import Superlinear.QuantumPathSum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

public section

namespace Superlinear.ExactQuantum

open scoped Kronecker

variable {ι : Type*} {library : ι → Gate} {n : ℕ}

/-- A product of single-qubit matrices, expressed in the computational basis. -/
@[expose] def localProduct {α K : Type*} [Fintype α] [CommMonoid K]
    (L : α → Matrix Bool Bool K) : Matrix (α → Bool) (α → Bool) K :=
  Matrix.of fun y x => ∏ q, L q (y q) (x q)

theorem localProduct_mul {α K : Type*} [Fintype α] [DecidableEq α] [CommSemiring K]
    (L M : α → Matrix Bool Bool K) :
    localProduct (fun q => L q * M q) = localProduct L * localProduct M := by
  classical
  ext y x
  simp only [localProduct, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem localProduct_one {α K : Type*} [Fintype α] [CommSemiring K] :
    localProduct (fun _ : α => (1 : Matrix Bool Bool K)) = 1 := by
  classical
  ext y x
  by_cases h : y = x
  · subst y; simp [localProduct, Matrix.one_apply]
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

abbrev OffWires (g : Placement library n) := {q : Fin n // q ∉ Set.range g.wires}

@[expose] noncomputable def splitWires (g : Placement library n) :
    Fin (library g.symbol).arity ⊕ OffWires g ≃ Fin n := by
  classical
  exact ((Equiv.ofInjective g.wires g.wires.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun q => q ∈ Set.range g.wires))

@[simp] private theorem splitWires_on (g : Placement library n) (i : Fin (library g.symbol).arity) :
    splitWires g (.inl i) = g.wires i := rfl

@[simp] private theorem splitWires_off (g : Placement library n) (q : OffWires g) :
    splitWires g (.inr q) = q.val := rfl

/-- Separate the qubits acted on by a gate from the qubits it leaves alone. -/
@[expose] noncomputable def splitBasis (g : Placement library n) :
    Basis n ≃ Basis (library g.symbol).arity × (OffWires g → Bool) :=
  (Equiv.arrowCongr (splitWires g).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem splitBasis_left (g : Placement library n) (x : Basis n) :
    (splitBasis g x).1 = x ∘ g.wires := rfl

@[simp] theorem splitBasis_right (g : Placement library n) (x : Basis n) :
    (splitBasis g x).2 = fun q => x q.val := rfl

theorem reindex_extend {K : Type*} [CommSemiring K] (g : Placement library n)
    (A : Operator (library g.symbol).arity K) :
    Matrix.reindex (splitBasis g) (splitBasis g) (extend g A) = A ⊗ₖ 1 := by
  classical
  ext y x
  obtain ⟨y, rfl⟩ := (splitBasis g).surjective y
  obtain ⟨x, rfl⟩ := (splitBasis g).surjective x
  have h : (fun q : OffWires g => y q.val) = (fun q => x q.val) ↔
      ∀ q, q ∉ Set.range g.wires → y q = x q := by
    constructor
    · intro he q hq
      exact congrFun he ⟨q, hq⟩
    · intro he
      funext q
      exact he q.val q.property
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change extend g A y x = A (splitBasis g y).1 (splitBasis g x).1 *
    (1 : Matrix (OffWires g → Bool) (OffWires g → Bool) K) (splitBasis g y).2 (splitBasis g x).2
  rw [splitBasis_left, splitBasis_left, splitBasis_right, splitBasis_right, Matrix.one_apply]
  change (if ∀ q, q ∉ Set.range g.wires → y q = x q then A (y ∘ g.wires) (x ∘ g.wires) else 0) = _
  by_cases hx : ∀ q, q ∉ Set.range g.wires → y q = x q
  · rw [ite_eq_left (h.mpr hx), mul_one]
    exact ite_eq_left hx
  · simp only [hx, mt h.mp hx, ite_false, mul_zero]

private theorem reindex_localProduct {K : Type*} [CommSemiring K] (g : Placement library n)
    (L : Fin n → Matrix Bool Bool K) :
    Matrix.reindex (splitBasis g) (splitBasis g) (localProduct L) =
      localProduct (fun i => L (g.wires i)) ⊗ₖ localProduct (fun q : OffWires g => L q.val) := by
  classical
  ext y x
  obtain ⟨y, rfl⟩ := (splitBasis g).surjective y
  obtain ⟨x, rfl⟩ := (splitBasis g).surjective x
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change localProduct L y x = localProduct (fun i => L (g.wires i)) (splitBasis g y).1
    (splitBasis g x).1 * localProduct (fun q : OffWires g => L q.val) (splitBasis g y).2 (splitBasis g x).2
  simp only [splitBasis_left, splitBasis_right, localProduct, Matrix.of_apply, Function.comp_apply]
  rw [← (splitWires g).prod_comp (fun q => L q (y q) (x q)), Fintype.prod_sum_type]
  simp only [splitWires_on, splitWires_off]

@[expose] noncomputable def outsideLayer {K : Type*} [One K] [Zero K]
    (g : Placement library n) (L : Fin n → Matrix Bool Bool K) : Fin n → Matrix Bool Bool K := by
  classical
  exact fun q => if q ∈ Set.range g.wires then 1 else L q

/-- The pending one-qubit gates on the placement can be absorbed into the local
table. Every other pending one-qubit operation can be commuted past the gate. -/
theorem absorb_localProduct {K : Type*} [CommSemiring K] (g : Placement library n)
    (A : Operator (library g.symbol).arity K) (L : Fin n → Matrix Bool Bool K) :
    extend g A * localProduct L = localProduct (outsideLayer g L) *
      extend g (A * localProduct fun i => L (g.wires i)) := by
  classical
  let e := Matrix.reindexAlgEquiv K K (splitBasis g)
  apply e.injective
  simp only [e, map_mul, Matrix.coe_reindexAlgEquiv, reindex_extend, reindex_localProduct,
    ← Matrix.mul_kronecker_mul]
  have hon : (fun i => outsideLayer g L (g.wires i)) = fun _ => 1 := by
    funext i
    simp [outsideLayer]
  have hoff : (fun q : OffWires g => outsideLayer g L q.val) = fun q => L q.val := by
    funext q
    simp [outsideLayer, q.property]
  rw [hon, hoff, localProduct_one]
  simp

private def onlyWire (g : Placement library n) (h : (library g.symbol).arity = 1) :
    Fin (library g.symbol).arity := ⟨0, by omega⟩

/-- The one-qubit layer corresponding to a single placement of arity one. -/
@[expose] noncomputable def singleLayer {K : Type*} [Zero K] [One K]
    (g : Placement library n) (A : Operator (library g.symbol).arity K)
    (h : (library g.symbol).arity = 1) : Fin n → Matrix Bool Bool K :=
  fun q => if q = g.wires ⟨0, by omega⟩ then Matrix.of (fun y x => A (fun _ => y) (fun _ => x)) else 1

theorem extend_arity_one {K : Type*} [CommSemiring K] (g : Placement library n)
    (A : Operator (library g.symbol).arity K) (h : (library g.symbol).arity = 1) :
    extend g A = localProduct (singleLayer g A h) := by
  classical
  let e := Matrix.reindexAlgEquiv K K (splitBasis g)
  apply e.injective
  simp only [e, Matrix.coe_reindexAlgEquiv, reindex_extend, reindex_localProduct]
  have hoff : (fun q : OffWires g => singleLayer g A h q.val) = fun _ => 1 := by
    funext q
    have hn : q.val ≠ g.wires (onlyWire g h) := fun he => q.property ⟨_, he.symm⟩
    simp [singleLayer, show q.val ≠ g.wires ⟨0, by omega⟩ from hn]
  rw [hoff, localProduct_one]
  congr 1
  ext y x
  let _ : Unique (Fin (library g.symbol).arity) := ⟨⟨onlyWire g h⟩, fun i => Fin.ext (by omega)⟩
  have hy : (fun _ => y (onlyWire g h)) = y := funext fun i => congrArg y (Unique.eq_default i).symm
  have hx : (fun _ => x (onlyWire g h)) = x := funext fun i => congrArg x (Unique.eq_default i).symm
  rw [localProduct, Matrix.of_apply, Fintype.prod_unique]
  change A y x = singleLayer g A h (g.wires (onlyWire g h)) (y (onlyWire g h)) (x (onlyWire g h))
  have he : g.wires (onlyWire g h) = g.wires ⟨0, by omega⟩ := rfl
  simp only [singleLayer, ite_eq_left he, Matrix.of_apply]
  exact (congrArg₂ A hy hx).symm

/-- A zero-qubit gate contributes a scalar phase and acts as the identity on the register. -/
theorem extend_arity_zero {K : Type*} [CommSemiring K] (g : Placement library n)
    (A : Operator (library g.symbol).arity K) (h : (library g.symbol).arity = 0) :
    extend g A = A (fun _ => false) (fun _ => false) • (1 : Operator n K) := by
  classical
  ext y x
  have hr : ∀ q : Fin n, q ∉ Set.range g.wires := fun _ ⟨i, _⟩ => by have := i.isLt; omega
  have he : (∀ q, q ∉ Set.range g.wires → y q = x q) ↔ y = x :=
    ⟨fun h' => funext fun q => h' q (hr q), fun h' q _ => congrFun h' q⟩
  have hs : ∀ z : Basis (library g.symbol).arity, z = fun _ => false := by
    intro z
    funext i
    have := i.isLt
    omega
  by_cases hxy : y = x
  · change (if ∀ q, q ∉ Set.range g.wires → y q = x q then _ else 0) = _
    rw [ite_eq_left (he.mpr hxy)]
    simp only [Matrix.smul_apply, Matrix.one_apply, hxy, ite_true, smul_eq_mul, mul_one, hs]
  · simp only [extend, Matrix.of_apply, mt he.mp hxy, ite_false, Matrix.smul_apply, Matrix.one_apply,
      hxy, smul_eq_mul, mul_zero]

end Superlinear.ExactQuantum
