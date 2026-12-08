module

public import Superlinear.Fourier
public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Superlinear

private theorem program_continue {V : Type*} {gate : V → V → V → Prop}
    {init inputs wires₁ wires₂ : Set V} {n₁ n₂ : Nat}
    (p₁ : Program gate init n₁ wires₁) (hin : inputs ⊆ wires₁)
    (p₂ : Program gate inputs n₂ wires₂) :
    ∃ out, Program gate init (n₁ + n₂) out ∧ wires₁ ⊆ out ∧ wires₂ ⊆ out := by
  induction p₂ with
  | start => exact ⟨wires₁, p₁, Set.Subset.rfl, hin⟩
  | @step n wires a b c p ha hb hgate ih =>
    obtain ⟨out, proof, h₁, h₂⟩ := ih
    refine ⟨insert c out, proof.step (h₂ ha) (h₂ hb) hgate,
      fun _ h => Program.mem_step (h₁ h), fun z hz => ?_⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Set.mem_insert _ _
    · exact Program.mem_step (h₂ hz)

private theorem program_keeps_inputs {V : Type*} {gate : V → V → V → Prop}
    {init wires : Set V} {n : Nat} (p : Program gate init n wires) : init ⊆ wires := by
  induction p with
  | start => exact Set.Subset.rfl
  | step _ _ _ _ ih => exact fun _ h => Program.mem_step (ih h)

private def substitute [Fintype I] (A : Matrix I J F₄) (a : I → F₄) : J → F₄ :=
  fun j => ∑ i, a i * A i j

private theorem substitute_input [Fintype I] [DecidableEq I] (A : Matrix I J F₄) (i : I) :
    substitute A (fieldInput i) = A i := by
  funext j
  simp [substitute, fieldInput, ite_mul]

private theorem substitute_zero [Fintype I] (A : Matrix I J F₄) :
    substitute A 0 = 0 := by
  funext j
  simp [substitute]

private theorem substitute_gate [Fintype I] (A : Matrix I J F₄)
    (a b c : I → F₄) (h : WeightedGate F₄ a b c) :
    WeightedGate F₄ (substitute A a) (substitute A b) (substitute A c) := by
  obtain ⟨x, y, rfl⟩ := h
  refine ⟨x, y, ?_⟩
  funext j
  simp [substitute, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul]

/-- Composing two weighted programs adds their gate counts. -/
theorem weighted_mul [Fintype I] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J F₄} {B : Matrix O I F₄} {r s : Nat}
    (ha : WeightedWithin A r) (hb : WeightedWithin B s) : WeightedWithin (B * A) (r+s) := by
  obtain ⟨i, hi, wires₁, p₁, har⟩ := ha
  obtain ⟨j, hj, wires₂, p₂, hbr⟩ := hb
  have zero_mem : (0 : J → F₄) ∈ wires₁ := program_keeps_inputs p₁ (Set.mem_insert _ _)
  have hinit (a : I → F₄) (h : a ∈ insert 0 (Set.range fieldInput)) :
      substitute A a ∈ wires₁ := by
    rcases Set.mem_insert_iff.mp h with rfl | ⟨t, rfl⟩
    · simpa only [substitute_zero] using zero_mem
    · simpa only [substitute_input] using har t
  obtain ⟨middle, p, hm⟩ :=
    Program.map (substitute A) hinit (substitute_gate A) p₂
  obtain ⟨out, proof, _, hout⟩ := program_continue p₁ Set.Subset.rfl p
  refine ⟨_, Nat.add_le_add hi hj, out, proof, fun o => ?_⟩
  have eq : (B*A) o = substitute A (B o) := rfl
  rw [eq]
  exact hout (hm _ (hbr o))

/-- Embed a binary XOR circuit coefficientwise into the four-element field. -/
theorem weighted_of_xor [DecidableEq I] {A : Matrix O I F₂} {s : Nat}
    (h : XORWithin A s) : WeightedWithin (A.map (algebraMap F₂ F₄)) s := by
  obtain ⟨n, hn, wires, p, hw⟩ := h
  let f (a : Form I) : I → F₄ := fun i => algebraMap F₂ F₄ (a i)
  have init (a : Form I) (ha : a ∈ insert 0 (Set.range input)) :
      f a ∈ insert 0 (Set.range fieldInput) := by
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨j, rfl⟩
    · have eq : f 0 = 0 := by funext i; simp [f]
      rw [eq]
      exact Set.mem_insert _ _
    · have eq : f (input j) = fieldInput j := by
        funext i
        by_cases hi : j = i <;> simp [f, hi, input, fieldInput]
      rw [eq]
      exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
  have gate (a b c : Form I) (h : AddGate a b c) :
      WeightedGate F₄ (f a) (f b) (f c) := by
    change c = a + b at h
    subst c
    exact ⟨1, 1, funext (fun i => by simp [f])⟩
  obtain ⟨out, proof, keeps⟩ := Program.map f init gate p
  exact ⟨n, hn, out, proof, fun o => keeps (A o) (hw o)⟩

private theorem scale_rows [DecidableEq I] (s : Finset I) (a : I → F₄) :
    ∃ out, Program (WeightedGate F₄) (insert 0 (Set.range fieldInput)) s.card out ∧
      ∀ i ∈ s, a i • fieldInput i ∈ out := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Program.start, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w, p, h⟩ := ih
    have wire : fieldInput i ∈ w :=
      program_keeps_inputs p (Set.mem_insert_of_mem _ (Set.mem_range_self i))
    have step : Program (WeightedGate F₄) (insert 0 (Set.range fieldInput)) (s.card+1)
        (insert (a i • fieldInput i) w) := p.step wire wire ⟨a i, 0, by simp⟩
    refine ⟨_, by simpa only [Finset.card_insert_of_notMem hi] using step, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hm
    · exact Set.mem_insert _ _
    · exact Program.mem_step (h j hm)

/-- Multiplying every coordinate by a fixed scalar uses at most one gate per coordinate. -/
theorem weighted_diagonal [Fintype I] [DecidableEq I] (a : I → F₄) :
    WeightedWithin (Matrix.diagonal a) (Fintype.card I) := by
  obtain ⟨out, p, hw⟩ := scale_rows Finset.univ a
  refine ⟨_, le_rfl, out, p, fun i => ?_⟩
  have eq : Matrix.diagonal a i = a i • fieldInput i := by
    funext j
    by_cases h : i = j <;> simp [Matrix.diagonal, fieldInput, h]
  rw [eq]
  exact hw i (Finset.mem_univ _)


/-- Substitute zero for the unused inputs and select any set of outputs.
An injective input index map prevents different inputs from being identified. -/
theorem weighted_submatrix [DecidableEq I] [DecidableEq J]
    {A : Matrix O I F₄} {g : Nat} (h : WeightedWithin A g) (out : P → O) (inp : J ↪ I) :
    WeightedWithin (A.submatrix out inp) g := by
  classical
  obtain ⟨n, hn, wires, prog, hrows⟩ := h
  let f (a : I → F₄) : J → F₄ := fun j => a (inp j)
  have init (a : I → F₄) (ha : a ∈ insert 0 (Set.range fieldInput)) :
      f a ∈ insert 0 (Set.range fieldInput) := by
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
    · exact Set.mem_insert _ _
    · by_cases hi : ∃ j, inp j = i
      · obtain ⟨j, rfl⟩ := hi
        have eq : f (fieldInput (inp j)) = fieldInput j := by
          funext u
          simp [f, fieldInput, inp.injective.eq_iff]
        rw [eq]
        exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
      · have eq : f (fieldInput i) = 0 := by
          funext j
          have neq : i ≠ inp j := fun eq => hi ⟨j, eq.symm⟩
          simp [f, fieldInput, neq]
        rw [eq]
        exact Set.mem_insert _ _
  have gate (a b c : I → F₄) (hc : WeightedGate F₄ a b c) :
      WeightedGate F₄ (f a) (f b) (f c) := by
    obtain ⟨x, y, rfl⟩ := hc
    exact ⟨x, y, rfl⟩
  obtain ⟨w, proof, keeps⟩ := Program.map f init gate prog
  exact ⟨n, hn, w, proof, fun o => keeps (A (out o)) (hrows (out o))⟩


private def embedBlock [DecidableEq B] {I : B → Type*} (b : B)
    (a : I b → F₄) : (Σ i, I i) → F₄ :=
  fun i => if h : i.1 = b then a (h ▸ i.2) else 0

private theorem embedBlock_inputs [DecidableEq B] {I : B → Type*} [∀ b, DecidableEq (I b)]
    (b : B) (a : I b → F₄) (ha : a ∈ insert 0 (Set.range fieldInput)) :
    embedBlock b a ∈ insert 0 (Set.range fieldInput) := by
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
  · have eq : embedBlock b (0 : I b → F₄) = 0 := by
      funext ⟨c,j⟩
      by_cases h : c = b <;> simp [embedBlock, h]
    rw [eq]
    exact Set.mem_insert _ _
  · have eq : embedBlock b (fieldInput i) = fieldInput (⟨b,i⟩ : Σ b, I b) := by
      funext ⟨c,j⟩
      by_cases h : c = b
      · subst c
        simp [embedBlock, fieldInput]
      · have ne : (⟨b,i⟩ : Σ b, I b) ≠ ⟨c,j⟩ := fun eq => h (congrArg Sigma.fst eq.symm)
        simp [embedBlock, fieldInput, h, ne]
    rw [eq]
    exact Set.mem_insert_of_mem _ (Set.mem_range_self _)

private theorem embedBlock_gate [DecidableEq B] {I : B → Type*}
    (b : B) (u v w : I b → F₄) (h : WeightedGate F₄ u v w) :
    WeightedGate F₄ (embedBlock b u) (embedBlock b v) (embedBlock b w) := by
  obtain ⟨x, y, rfl⟩ := h
  refine ⟨x, y, ?_⟩
  funext ⟨c,j⟩
  by_cases h : c = b <;> simp [embedBlock, h]

private theorem weighted_blocks_aux [DecidableEq B] {I O : B → Type*} [∀ b, DecidableEq (I b)]
    (A : ∀ b, Matrix (O b) (I b) F₄) (g : B → Nat) (s : Finset B)
    (h : ∀ b, WeightedWithin (A b) (g b)) :
    ∃ n ≤ ∑ b ∈ s, g b, ∃ w,
      Program (WeightedGate F₄) (insert 0 (Set.range fieldInput)) n w ∧
        ∀ b ∈ s, ∀ o, embedBlock b (A b o) ∈ w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, _, Program.start, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨n, hn, w, p, hw⟩ := ih
    obtain ⟨m, hm, wb, pb, hbout⟩ := h b
    obtain ⟨wb', pb', keep_b⟩ :=
      Program.map (embedBlock b) (embedBlock_inputs b) (embedBlock_gate b) pb
    obtain ⟨out, proof, keep_old, keep_new⟩ :=
      program_continue p (program_keeps_inputs p) pb'
    refine ⟨n+m, ?_, out, proof, fun c hc o => ?_⟩
    · rw [Finset.sum_insert hb, Nat.add_comm]
      exact Nat.add_le_add hm hn
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact keep_new (keep_b _ (hbout o))
      · exact keep_old (hw c hc o)

/-- A finite collection of disjoint output blocks can use independent
programs, charging the sum of their gate counts. -/
theorem weighted_blocks [Fintype B] [DecidableEq B] {I O : B → Type*}
    [∀ b, DecidableEq (I b)] (A : ∀ b, Matrix (O b) (I b) F₄) (g : B → Nat)
    (h : ∀ b, WeightedWithin (A b) (g b)) :
    WeightedWithin (Matrix.blockDiagonal' A) (∑ b, g b) := by
  obtain ⟨n, hn, w, p, hw⟩ := weighted_blocks_aux A g Finset.univ h
  refine ⟨n, hn, w, p, fun ⟨b,o⟩ => ?_⟩
  have eq : (Matrix.blockDiagonal' A) ⟨b,o⟩ = embedBlock b (A b o) := by
    funext ⟨c,j⟩
    by_cases h : c = b
    · subst c
      simp [embedBlock, Matrix.blockDiagonal'_apply_eq]
    · simp [embedBlock, h, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]
  rw [eq]
  exact hw b (Finset.mem_univ _) o


end Superlinear
