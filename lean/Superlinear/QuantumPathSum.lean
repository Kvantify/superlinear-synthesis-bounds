module

public import Superlinear.ExactQuantumCircuit
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Superlinear.ExactQuantum

variable {ι : Type*} {library : ι → Gate} {n : ℕ}

/-- Replace the bits on the gate's ordered wires and retain the other bits. -/
@[expose] noncomputable def replaceBits (g : Placement library n) (x : Basis n)
    (z : Basis (library g.symbol).arity) : Basis n := by
  classical
  exact fun q => if h : q ∈ Set.range g.wires then z (Classical.choose h) else x q

@[simp] theorem replaceBits_on (g : Placement library n) (x : Basis n)
    (z : Basis (library g.symbol).arity) (i : Fin (library g.symbol).arity) :
    replaceBits g x z (g.wires i) = z i := by
  have hm : g.wires i ∈ Set.range g.wires := ⟨i, rfl⟩
  simp [replaceBits, hm]

@[simp] theorem replaceBits_off (g : Placement library n) (x : Basis n)
    (z : Basis (library g.symbol).arity) {q : Fin n} (hq : q ∉ Set.range g.wires) :
    replaceBits g x z q = x q := by
  simp [replaceBits, hq]

theorem replaceBits_eq_iff (g : Placement library n) (x y : Basis n)
    (z : Basis (library g.symbol).arity) :
    replaceBits g x z = y ↔ (∀ q, q ∉ Set.range g.wires → y q = x q) ∧ y ∘ g.wires = z := by
  constructor
  · intro h
    refine ⟨fun q hq => ?_, funext fun i => ?_⟩
    · rw [← h, replaceBits_off _ _ _ hq]
    · rw [Function.comp_apply, ← h, replaceBits_on]
  · rintro ⟨h, hz⟩
    ext q
    by_cases hq : q ∈ Set.range g.wires
    · obtain ⟨i, rfl⟩ := hq
      rw [replaceBits_on]
      exact (congrFun hz i).symm
    · rw [replaceBits_off _ _ _ hq, h q hq]

private theorem extend_eq_sum {K : Type*} [Semiring K] (g : Placement library n)
    (A : Operator (library g.symbol).arity K) (y x : Basis n) :
    extend g A y x = ∑ z : Basis (library g.symbol).arity,
      if replaceBits g x z = y then A z (x ∘ g.wires) else 0 := by
  classical
  rw [Finset.sum_eq_single (y ∘ g.wires)]
  · simp [extend, replaceBits_eq_iff]
  · intro z _ hne
    have h : replaceBits g x z ≠ y := fun h' => hne ((replaceBits_eq_iff g x y z).mp h').2.symm
    simp [h]
  · simp

theorem sum_extend {K : Type*} [Semiring K] (g : Placement library n)
    (A : Operator (library g.symbol).arity K) (x : Basis n) (f : Basis n → K) :
    (∑ y : Basis n, f y * extend g A y x) =
      ∑ z : Basis (library g.symbol).arity, f (replaceBits g x z) * A z (x ∘ g.wires) := by
  classical
  simp_rw [extend_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (replaceBits g x z)]
  · simp
  · intro y _ hne
    simp [Ne.symm hne]
  · simp

/-- A path chooses only the bits at gate outputs. Wires not touched by a gate
keep their previous bit, so a path has no extra choices for those wires. -/
@[expose] def Path : Circuit library n → Type
  | [] => Unit
  | g :: C => Basis (library g.symbol).arity × Path C

instance pathFintype : ∀ C : Circuit library n, Fintype (Path C)
  | [] => inferInstanceAs (Fintype Unit)
  | g :: C =>
    letI := pathFintype C
    inferInstanceAs (Fintype (Basis (library g.symbol).arity × Path C))

@[expose] noncomputable def finalBasis (x : Basis n) : (C : Circuit library n) → Path C → Basis n
  | [], _ => x
  | g :: C, p => finalBasis (replaceBits g x p.1) C p.2

@[expose] noncomputable def pathWeight {K : Type*} [Semiring K]
    (table : ∀ s, Operator (library s).arity K) (x : Basis n) :
    (C : Circuit library n) → Path C → K
  | [], _ => 1
  | g :: C, p => pathWeight table (replaceBits g x p.1) C p.2 * table g.symbol p.1 (x ∘ g.wires)

/-- The sparse path sum equals the circuit matrix entry. -/
theorem circuitMatrix_eq_pathSum {K : Type*} [Semiring K] (table : ∀ s, Operator (library s).arity K)
    (C : Circuit library n) (x y : Basis n) :
    circuitMatrix table C y x =
      ∑ p : Path C, if y = finalBasis x C p then pathWeight table x C p else 0 := by
  classical
  induction C generalizing x y with
  | nil =>
    change (1 : Operator n K) y x = ∑ _ : Unit, if y = x then 1 else 0
    simp [Matrix.one_apply]
  | cons g C ih =>
    rw [circuitMatrix, Matrix.mul_apply, sum_extend]
    change (∑ z, circuitMatrix table C y (replaceBits g x z) * table g.symbol z (x ∘ g.wires)) =
      ∑ p : Basis (library g.symbol).arity × Path C,
        if y = finalBasis x (g :: C) p then pathWeight table x (g :: C) p else 0
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : y = finalBasis (replaceBits g x z) C p <;> simp [finalBasis, pathWeight, h]

end Superlinear.ExactQuantum
