module

public import Superlinear.QuantumRegisterMeasurement
import Mathlib.LinearAlgebra.Matrix.Kronecker

public section

namespace Superlinear.ExactQuantum
open scoped Kronecker

variable {ι : Type*} {library : ι → Gate} {n m a : ℕ}

@[expose] def embedPlacement (e : Fin m ↪ Fin n) (g : Placement library m) : Placement library n :=
  ⟨g.symbol, g.wires.trans e⟩

@[expose] def leftRegister (e : Fin m ⊕ Fin a ≃ Fin n) : Fin m ↪ Fin n :=
  Function.Embedding.inl.trans e.toEmbedding

@[expose] def rightRegister (e : Fin m ⊕ Fin a ≃ Fin n) : Fin a ↪ Fin n :=
  Function.Embedding.inr.trans e.toEmbedding

@[expose] def splitRegister (e : Fin m ⊕ Fin a ≃ Fin n) : Basis n ≃ Basis m × Basis a :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem splitRegister_fst (e : Fin m ⊕ Fin a ≃ Fin n) (x : Basis n) :
    (splitRegister e x).1 = x ∘ leftRegister e := rfl

@[simp] theorem splitRegister_snd (e : Fin m ⊕ Fin a ≃ Fin n) (x : Basis n) :
    (splitRegister e x).2 = x ∘ rightRegister e := rfl

theorem reindex_extend_left {K : Type*} [CommSemiring K] (e : Fin m ⊕ Fin a ≃ Fin n)
    (g : Placement library m) (A : Operator (library g.symbol).arity K) :
    Matrix.reindex (splitRegister e) (splitRegister e) (extend (embedPlacement (leftRegister e) g) A) =
      extend g A ⊗ₖ 1 := by
  classical
  ext y x
  obtain ⟨y, rfl⟩ := (splitRegister e).surjective y
  obtain ⟨x, rfl⟩ := (splitRegister e).surjective x
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change extend (embedPlacement (leftRegister e) g) A y x =
    extend g A (splitRegister e y).1 (splitRegister e x).1 *
      (1 : Operator a K) (splitRegister e y).2 (splitRegister e x).2
  simp only [splitRegister_fst, splitRegister_snd, extend, Matrix.of_apply, Matrix.one_apply]
  have hr (q : Fin m) : leftRegister e q ∈ Set.range (embedPlacement (leftRegister e) g).wires ↔
      q ∈ Set.range g.wires := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (leftRegister e).injective hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  have hs (q : Fin a) : rightRegister e q ∉ Set.range (embedPlacement (leftRegister e) g).wires := by
    rintro ⟨i, hi⟩
    cases (e.injective hi : Sum.inl (g.wires i) = Sum.inr q)
  have he : (∀ q, q ∉ Set.range (embedPlacement (leftRegister e) g).wires → y q = x q) ↔
      (∀ q : Fin m, q ∉ Set.range g.wires → (y ∘ leftRegister e) q = (x ∘ leftRegister e) q) ∧
      y ∘ rightRegister e = x ∘ rightRegister e := by
    constructor
    · intro h
      exact ⟨fun q hq => h _ (mt (hr q).mp hq), funext fun q => h _ (hs q)⟩
    · rintro ⟨h, h'⟩ q hq
      obtain ⟨i, rfl⟩ := e.surjective q
      rcases i with i | i
      · exact h i (mt (hr i).mpr hq)
      · exact congrFun h' i
  by_cases hq : y ∘ rightRegister e = x ∘ rightRegister e
  · simp only [he, hq, and_true, ite_true, mul_one]
    rfl
  · simp only [he, hq, and_false, ite_false, mul_zero]

private def swapRegister (e : Fin m ⊕ Fin a ≃ Fin n) : Fin a ⊕ Fin m ≃ Fin n :=
  (Equiv.sumComm _ _).trans e

theorem reindex_extend_right {K : Type*} [CommSemiring K] (e : Fin m ⊕ Fin a ≃ Fin n)
    (g : Placement library a) (A : Operator (library g.symbol).arity K) :
    Matrix.reindex (splitRegister e) (splitRegister e) (extend (embedPlacement (rightRegister e) g) A) =
      1 ⊗ₖ extend g A := by
  classical
  ext y x
  obtain ⟨y, rfl⟩ := (splitRegister e).surjective y
  obtain ⟨x, rfl⟩ := (splitRegister e).surjective x
  have h := congrArg (fun M => M (splitRegister (swapRegister e) y) (splitRegister (swapRegister e) x))
    (reindex_extend_left (swapRegister e) g A)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
  change extend (embedPlacement (rightRegister e) g) A y x =
    extend g A (y ∘ rightRegister e) (x ∘ rightRegister e) *
      (1 : Operator m K) (y ∘ leftRegister e) (x ∘ leftRegister e) at h
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change extend (embedPlacement (rightRegister e) g) A y x =
    (1 : Operator m K) (y ∘ leftRegister e) (x ∘ leftRegister e) *
      extend g A (y ∘ rightRegister e) (x ∘ rightRegister e)
  rw [mul_comm, ← h]

/-- Separate gates which act on two disjoint registers. Chronological order within
each register is preserved. -/
theorem partition_circuit (e : Fin m ⊕ Fin a ≃ Fin n) (C : Circuit library n)
    (hs : ∀ g ∈ C, (∃ h, g = embedPlacement (leftRegister e) h) ∨
      (∃ h, g = embedPlacement (rightRegister e) h)) :
    ∃ (L : Circuit library m) (R : Circuit library a), multiGateCount L ≤ multiGateCount C ∧
      ∀ {K : Type*} [CommSemiring K] (table : ∀ s, Operator (library s).arity K),
        Matrix.reindex (splitRegister e) (splitRegister e) (circuitMatrix table C) =
          circuitMatrix table L ⊗ₖ circuitMatrix table R := by
  classical
  induction C with
  | nil =>
    refine ⟨[], [], le_rfl, ?_⟩
    intro K _ table
    let r := Matrix.reindexAlgEquiv K K (splitRegister e)
    change r (1 : Operator n K) = (1 : Operator m K) ⊗ₖ (1 : Operator a K)
    rw [map_one, Matrix.one_kronecker_one]
  | cons g C ih =>
    obtain ⟨L, R, hcount, hmatrix⟩ := ih (fun g hg => hs g (List.mem_cons_of_mem _ hg))
    rcases hs g (by simp) with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · refine ⟨g :: L, R, ?_, ?_⟩
      · by_cases hp : 2 ≤ (library g.symbol).arity <;>
          simp [multiGateCount, embedPlacement, hp] at hcount ⊢ <;> omega
      · intro K _ table
        let r := Matrix.reindexAlgEquiv K K (splitRegister e)
        change r (circuitMatrix table (embedPlacement (leftRegister e) g :: C)) = _
        rw [circuitMatrix, map_mul]
        change Matrix.reindex (splitRegister e) (splitRegister e) (circuitMatrix table C) *
          Matrix.reindex (splitRegister e) (splitRegister e) (extend (embedPlacement (leftRegister e) g)
            (table g.symbol)) = _
        rw [hmatrix, reindex_extend_left, ← Matrix.mul_kronecker_mul, mul_one, circuitMatrix]
    · refine ⟨L, g :: R, ?_, ?_⟩
      · by_cases hp : 2 ≤ (library g.symbol).arity <;>
          simp [multiGateCount, embedPlacement, hp] at hcount ⊢ <;> omega
      · intro K _ table
        let r := Matrix.reindexAlgEquiv K K (splitRegister e)
        change r (circuitMatrix table (embedPlacement (rightRegister e) g :: C)) = _
        rw [circuitMatrix, map_mul]
        change Matrix.reindex (splitRegister e) (splitRegister e) (circuitMatrix table C) *
          Matrix.reindex (splitRegister e) (splitRegister e) (extend (embedPlacement (rightRegister e) g)
            (table g.symbol)) = _
        rw [hmatrix, reindex_extend_right, ← Matrix.mul_kronecker_mul, mul_one, circuitMatrix]

theorem split_prepare0 {α : Type*} (e : Fin m ⊕ Fin a ≃ Fin n)
    (input : α ↪ Fin m) (x : α → Bool) :
    splitRegister e (prepare0 (input.trans (leftRegister e)) x) = (prepare0 input x, fun _ => false) := by
  classical
  apply Prod.ext
  · funext q
    have hmem : leftRegister e q ∈ Set.range (input.trans (leftRegister e)) ↔ q ∈ Set.range input := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, (leftRegister e).injective hi⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, rfl⟩
    simp only [splitRegister_fst, Function.comp_apply, prepare0]
    by_cases h : q ∈ Set.range input
    · have h' := hmem.mpr h
      rw [dite_eq_left h', dite_eq_left h]
      congr 1
      apply input.injective
      exact ((leftRegister e).injective (Classical.choose_spec h')).trans (Classical.choose_spec h).symm
    · rw [dite_eq_right (mt hmem.mp h), dite_eq_right h]
  · funext q
    have h : rightRegister e q ∉ Set.range (input.trans (leftRegister e)) := by
      rintro ⟨i, hi⟩
      cases (e.injective hi : Sum.inl (input i) = Sum.inr q)
    simp only [prepare0, splitRegister_snd, Function.comp_apply, dite_eq_right h]

/-- An idle register can be discarded after separating all gates by their support. -/
theorem acceptance_partition {α : Type*} (e : Fin m ⊕ Fin a ≃ Fin n)
    (C : Circuit library n) (L : Circuit library m) (R : Circuit library a)
    (hmatrix : Matrix.reindex (splitRegister e) (splitRegister e)
      (circuitMatrix (fun s => (library s).matrix) C) =
        circuitMatrix (fun s => (library s).matrix) L ⊗ₖ circuitMatrix (fun s => (library s).matrix) R)
    (input : α ↪ Fin m) (out : Fin m) (x : α → Bool) :
    acceptance C (leftRegister e out) (prepare0 (input.trans (leftRegister e)) x) =
      acceptance L out (prepare0 input x) := by
  classical
  unfold acceptance
  rw [← (splitRegister e).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have hentry (z : Basis a) :
      circuitMatrix (fun s => (library s).matrix) C ((splitRegister e).symm (y, z))
        (prepare0 (input.trans (leftRegister e)) x) =
      circuitMatrix (fun s => (library s).matrix) L y (prepare0 input x) *
        circuitMatrix (fun s => (library s).matrix) R z (fun _ => false) := by
    calc
      _ = Matrix.reindex (splitRegister e) (splitRegister e) (circuitMatrix (fun s => (library s).matrix) C)
          (y, z) (splitRegister e (prepare0 (input.trans (leftRegister e)) x)) := by
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      _ = _ := by rw [hmatrix, split_prepare0]; rfl
  have hread (z : Basis a) : (splitRegister e).symm (y, z) (leftRegister e out) = y out := by
    exact congrFun (congrArg Prod.fst ((splitRegister e).apply_symm_apply (y, z))) out
  simp_rw [hread, hentry, map_mul]
  cases y out
  · simp
  · simp only [ite_true, ← Finset.mul_sum]
    rw [show (∑ z, Complex.normSq (circuitMatrix (fun s => (library s).matrix) R z (fun _ => false))) = 1
      from outcomeWeight_total R (fun _ => false)]
    exact mul_one _

end Superlinear.ExactQuantum
