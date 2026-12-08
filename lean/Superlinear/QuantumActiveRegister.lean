module

public import Superlinear.QuantumRegisterSplit

public section

namespace Superlinear.ExactQuantum

variable {ι : Type*} {library : ι → Gate} {n : ℕ}

private def chargedWires (C : Circuit library n) : Finset (Fin n) :=
  C.foldr (fun g s => if 2 ≤ (library g.symbol).arity then Finset.univ.map g.wires ∪ s else s) ∅

private theorem chargedWires_card (C : Circuit library n) (r : ℕ)
    (hr : ∀ s, (library s).arity ≤ r) : (chargedWires C).card ≤ r * multiGateCount C := by
  induction C with
  | nil => simp [chargedWires, multiGateCount]
  | cons g C ih =>
    by_cases h : 2 ≤ (library g.symbol).arity
    · have hset : chargedWires (g :: C) = Finset.univ.map g.wires ∪ chargedWires C := by
        simp [chargedWires, h]
      have hcount : multiGateCount (g :: C) = multiGateCount C + 1 := by simp [multiGateCount, h]
      rw [hset, hcount, Nat.mul_succ]
      have hcu := Finset.card_union_le (Finset.univ.map g.wires) (chargedWires C)
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcu
      have hgate := hr g.symbol
      omega
    · simpa [chargedWires, multiGateCount, h] using ih

private theorem mem_chargedWires (C : Circuit library n) (g : Placement library n)
    (hg : g ∈ C) (h : 2 ≤ (library g.symbol).arity) (i : Fin (library g.symbol).arity) :
    g.wires i ∈ chargedWires C := by
  induction C with
  | nil => simp at hg
  | cons u C ih =>
    rw [List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [chargedWires, h]
    · by_cases hu : 2 ≤ (library u.symbol).arity
      · simpa only [chargedWires, List.foldr_cons, ite_eq_left hu] using
          Finset.mem_union_right (Finset.univ.map u.wires) (ih hg)
      · simpa [chargedWires, hu] using ih hg

private noncomputable def splitOfFinset (S : Finset (Fin n)) :
    Fin (Fintype.card ↥S) ⊕ Fin (Fintype.card {q : Fin n // q ∉ S}) ≃ Fin n :=
  (((Fintype.equivFin ↥S).symm).sumCongr ((Fintype.equivFin {q : Fin n // q ∉ S}).symm)).trans
    (Equiv.sumCompl (· ∈ S))

private theorem range_left (S : Finset (Fin n)) : Set.range (leftRegister (splitOfFinset S)) = S := by
  ext q
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (((Fintype.equivFin ↥S).symm i).property),
    fun h => ⟨Fintype.equivFin ↥S ⟨q, h⟩, by
      change ((Fintype.equivFin ↥S).symm (Fintype.equivFin ↥S ⟨q, h⟩)).val = q
      simp⟩⟩

private theorem range_right (S : Finset (Fin n)) : Set.range (rightRegister (splitOfFinset S)) = (S : Set _ )ᶜ := by
  ext q
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (((Fintype.equivFin {q : Fin n // q ∉ S}).symm i).property),
    fun h => ⟨Fintype.equivFin {q : Fin n // q ∉ S} ⟨q, h⟩, by
      change ((Fintype.equivFin {q : Fin n // q ∉ S}).symm
        (Fintype.equivFin {q : Fin n // q ∉ S} ⟨q, h⟩)).val = q
      simp⟩⟩

private noncomputable def pullEmbedding {α β γ : Type*} (e : β ↪ γ) (f : α ↪ γ)
    (h : ∀ i, f i ∈ Set.range e) : α ↪ β :=
  (f.codRestrict _ h).trans (Equiv.ofInjective e e.injective).symm.toEmbedding

private theorem pullEmbedding_trans {α β γ : Type*} (e : β ↪ γ) (f : α ↪ γ)
    (h : ∀ i, f i ∈ Set.range e) : (pullEmbedding e f h).trans e = f := by
  ext i
  exact congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply ((f.codRestrict _ h) i))

private theorem embed_of_support {m : ℕ} (e : Fin m ↪ Fin n) (g : Placement library n)
    (h : ∀ i, g.wires i ∈ Set.range e) : ∃ t, g = embedPlacement e t := by
  refine ⟨⟨g.symbol, pullEmbedding e g.wires h⟩, ?_⟩
  have he := pullEmbedding_trans e g.wires h
  cases g
  simp only [embedPlacement] at *
  rw [he]

private theorem place_on_one_register (S : Finset (Fin n)) (C : Circuit library n)
    (hS : chargedWires C ⊆ S) (g : Placement library n) (hg : g ∈ C) :
    (∃ h, g = embedPlacement (leftRegister (splitOfFinset S)) h) ∨
      (∃ h, g = embedPlacement (rightRegister (splitOfFinset S)) h) := by
  by_cases hp : 2 ≤ (library g.symbol).arity
  · left
    apply embed_of_support
    intro i
    rw [range_left]
    exact hS (mem_chargedWires C g hg hp i)
  by_cases h : ∀ i, g.wires i ∈ S
  · left
    apply embed_of_support
    intro i
    rw [range_left]
    exact h i
  · right
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply embed_of_support
    intro j
    have hij : i = j := by apply Fin.ext; have := i.isLt; have := j.isLt; omega
    rw [range_right, ← hij]
    exact hi

/-- An exact decision circuit can discard every ancillary qubit except the output and
those touched by multiqubit gates. -/
theorem prune_ancillas {α : Type*} [Fintype α] (C : Circuit library n)
    (input : α ↪ Fin n) (out : Fin n) (r : ℕ) (hr : ∀ s, (library s).arity ≤ r) :
    ∃ (m : ℕ) (D : Circuit library m) (in' : α ↪ Fin m) (out' : Fin m),
      m ≤ Fintype.card α + r * multiGateCount C + 1 ∧ multiGateCount D ≤ multiGateCount C ∧
        ∀ x, acceptance C out (prepare0 input x) = acceptance D out' (prepare0 in' x) := by
  classical
  let S := insert out (Finset.univ.map input ∪ chargedWires C)
  let e := splitOfFinset S
  have hS : chargedWires C ⊆ S := fun q h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  obtain ⟨D, idle, hgate, hmatrix⟩ := partition_circuit e C (place_on_one_register S C hS)
  have hin (i : α) : input i ∈ Set.range (leftRegister e) := by
    change input i ∈ Set.range (leftRegister (splitOfFinset S))
    rw [range_left]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hout : out ∈ Set.range (leftRegister e) := by
    change out ∈ Set.range (leftRegister (splitOfFinset S))
    rw [range_left]
    exact Finset.mem_insert_self _ _
  obtain ⟨out', hout'⟩ := hout
  refine ⟨_, D, pullEmbedding (leftRegister e) input hin, out', ?_, hgate, ?_⟩
  · rw [Fintype.card_coe]
    have hi := Finset.card_insert_le out (Finset.univ.map input ∪ chargedWires C)
    have hu := Finset.card_union_le (Finset.univ.map input) (chargedWires C)
    have hc := chargedWires_card C r hr
    rw [Finset.card_map, Finset.card_univ] at hu
    exact hi.trans (Nat.add_le_add_right (hu.trans (Nat.add_le_add_left hc _)) _)
  · intro x
    rw [← hout']
    have h := acceptance_partition e C D idle (hmatrix _) (pullEmbedding (leftRegister e) input hin) out' x
    rwa [pullEmbedding_trans] at h

end Superlinear.ExactQuantum
