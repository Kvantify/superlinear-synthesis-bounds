module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

public section

namespace Superlinear.ExactQuantum

/-- Relabeling by an embedding only adds isolated vertices outside its image. -/
theorem acyclic_map_embedding {V W : Type*} (e : V ↪ W) {G : SimpleGraph V} (h : G.IsAcyclic) :
    (G.map e).IsAcyclic := by
  let ψ := (Equiv.ofInjective e e.injective).symm
  let hom : (G.map e).induce (Set.range e) →g G :=
    ⟨ψ, fun {a b} hab => by
      have ha : e (ψ a) = a.val := congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply a)
      have hb : e (ψ b) = b.val := congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply b)
      apply (SimpleGraph.map_adj_apply (f := e)).mp
      rw [ha, hb]
      exact hab⟩
  intro v p hp
  have adj_range {a b : W} (hab : (G.map e).Adj a b) : a ∈ Set.range e ∧ b ∈ Set.range e := by
    obtain ⟨a', b', _, ha, hb⟩ := (SimpleGraph.map_adj e G a b).mp hab
    exact ⟨⟨a',ha⟩, ⟨b',hb⟩⟩
  have hs : ∀ a ∈ p.support, a ∈ Set.range e := by
    have hs' {a b : W} (q : (G.map e).Walk a b) (ha : a ∈ Set.range e) :
        ∀ x ∈ q.support, x ∈ Set.range e := by
      induction q with
      | nil => simpa
      | cons hstep q ih =>
        intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        exact hx.elim (fun he => he ▸ ha) (fun hm => ih (adj_range hstep).2 x hm)
    exact hs' p (adj_range (p.adj_snd hp.not_nil)).1
  let q := p.induce (Set.range e) hs
  have hq : q.IsCycle := by
    have hmap : (q.map (SimpleGraph.Embedding.induce _).toHom).IsCycle := by
      simpa [q] using hp
    exact hmap.of_map
  exact h (q.map hom) (hq.map (f := hom) ψ.injective)

abbrev GraphVertex (α : Type*) (m : ℕ) := Option α ⊕ Fin m

abbrev graphRoot {α : Type*} {m : ℕ} : GraphVertex α m := .inl none
abbrev graphPosition {α : Type*} {m : ℕ} (i : Fin m) : GraphVertex α m := .inr i
abbrev graphValue {α : Type*} {m : ℕ} (a : α) : GraphVertex α m := .inl (some a)

/-- The input reduction has a root--position and a position--value edge for every record. -/
@[expose] def recordGraph {α : Type*} {m : ℕ} (f : Fin m → α) : SimpleGraph (GraphVertex α m) where
  Adj u v := match u, v with
    | .inl a, .inr i | .inr i, .inl a => a = none ∨ a = some (f i)
    | _, _ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
  loopless := ⟨by intro u; cases u <;> exact not_false⟩

private theorem bridge_of_cut {V : Type*} (G : SimpleGraph V) (u v : V) (P : V → Prop)
    (hu : P u) (hv : ¬P v)
    (h : ∀ a b, G.Adj a b → (P a ↔ P b) ∨ s(a,b) = s(u,v)) : G.IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have preserve {a b : V} (p : (G.deleteEdges {s(u,v)}).Walk a b) : P a ↔ P b := by
    induction p with
    | nil => exact Iff.rfl
    | cons hstep p ih =>
      obtain ⟨hg, hn⟩ := SimpleGraph.deleteEdges_adj.mp hstep
      exact ((h _ _ hg).resolve_right (fun he => hn (Set.mem_singleton_iff.mpr he))).trans ih
  exact hv ((preserve p).mp hu)

private theorem bridge_root {α : Type*} {m : ℕ} {f : Fin m → α}
    (hf : Function.Injective f) (i : Fin m) : (recordGraph f).IsBridge s(graphPosition i,graphRoot) := by
  let P (v : GraphVertex α m) := v = graphPosition i ∨ v = graphValue (f i)
  apply bridge_of_cut _ _ _ P (.inl rfl) (by simp [P])
  have step (a : Option α) (j : Fin m) (h : a = none ∨ a = some (f j)) :
      (P (.inl a) ↔ P (graphPosition j)) ∨ s(.inl a,graphPosition j) = s(graphPosition i,graphRoot) := by
    rcases h with rfl | rfl
    · by_cases hj : j = i
      · right
        subst j
        exact Sym2.eq_swap
      · left
        simp [P, hj]
    · left
      simp [P, hf.eq_iff]
  rintro (a | j) (b | k) h
  · exact h.elim
  · exact step a k h
  · rcases step b j h with hh | hh
    · exact .inl hh.symm
    · exact .inr (Sym2.eq_swap.trans hh)
  · exact h.elim

private theorem bridge_value {α : Type*} {m : ℕ} {f : Fin m → α}
    (hf : Function.Injective f) (i : Fin m) : (recordGraph f).IsBridge s(graphValue (f i),graphPosition i) := by
  let P (v : GraphVertex α m) := v = graphValue (f i)
  apply bridge_of_cut _ _ _ P rfl (by simp [P])
  have step (a : Option α) (j : Fin m) (h : a = none ∨ a = some (f j)) :
      (P (.inl a) ↔ P (graphPosition j)) ∨ s(.inl a,graphPosition j) = s(graphValue (f i),graphPosition i) := by
    rcases h with rfl | rfl
    · left
      simp [P]
    · by_cases hj : j = i
      · exact .inr (by subst j; rfl)
      · left
        simp [P, hf.eq_iff, hj]
  rintro (a | j) (b | k) h
  · exact h.elim
  · exact step a k h
  · rcases step b j h with hh | hh
    · exact .inl hh.symm
    · exact .inr (Sym2.eq_swap.trans hh)
  · exact h.elim

theorem acyclic_recordGraph_of_inj {α : Type*} {m : ℕ} {f : Fin m → α}
    (hf : Function.Injective f) : (recordGraph f).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  rintro (a | i) (b | j) h
  · exact h.elim
  · change a = none ∨ a = some (f j) at h
    rcases h with rfl | rfl
    · rw [Sym2.eq_swap]
      exact bridge_root hf j
    · exact bridge_value hf j
  · change b = none ∨ b = some (f i) at h
    rcases h with rfl | rfl
    · exact bridge_root hf i
    · rw [Sym2.eq_swap]
      exact bridge_value hf i
  · exact h.elim

theorem recordGraph_four_cycle {α : Type*} {m : ℕ} {f : Fin m → α} {i j : Fin m}
    (hij : i ≠ j) (he : f i = f j) :
    ∃ p : (recordGraph f).Walk graphRoot graphRoot, p.IsCycle ∧ p.length = 4 := by
  have a : (recordGraph f).Adj graphRoot (graphPosition i) := .inl rfl
  have b : (recordGraph f).Adj (graphPosition i) (graphValue (f i)) := .inr rfl
  have c : (recordGraph f).Adj (graphValue (f i)) (graphPosition j) := .inr (congrArg some he)
  have d : (recordGraph f).Adj (graphPosition j) graphRoot := .inl rfl
  let p := SimpleGraph.Walk.cons a (.cons b (.cons c (.cons d .nil)))
  refine ⟨p, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, show 3 ≤ 4 by decide⟩, rfl⟩
  rw [SimpleGraph.Walk.isPath_def]
  simp [p, hij]

theorem acyclic_recordGraph_iff {α : Type*} {m : ℕ} (f : Fin m → α) :
    (recordGraph f).IsAcyclic ↔ Function.Injective f := by
  refine ⟨fun h i j he => ?_, acyclic_recordGraph_of_inj⟩
  by_contra hn
  obtain ⟨p, hp, _⟩ := recordGraph_four_cycle hn he
  exact h p hp

theorem root_reachable_of_support {α : Type*} {m : ℕ} {f : Fin m → α}
    (v : GraphVertex α m) (hv : v ∈ (recordGraph f).support) : (recordGraph f).Reachable graphRoot v := by
  rcases v with v | i
  · cases v with
    | none => exact SimpleGraph.Reachable.rfl
    | some v =>
      obtain ⟨u, h⟩ := hv
      rcases u with u | i
      · exact h.elim
      · have hr : (recordGraph f).Adj graphRoot (graphPosition i) := .inl rfl
        exact hr.reachable.trans h.symm.reachable
  · have hr : (recordGraph f).Adj graphRoot (graphPosition i) := .inl rfl
    exact hr.reachable

theorem connected_support_of_root {α : Type*} (G : SimpleGraph α) (r : α) (hr : r ∈ G.support)
    (h : ∀ v ∈ G.support, G.Reachable r v) : (G.induce G.support).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨r, hr⟩, ?_⟩
  intro v
  obtain ⟨p⟩ := h v v.property
  have hp {a b : α} (q : G.Walk a b) (ha : a ∈ G.support) : ∀ t ∈ q.support, t ∈ G.support := by
    induction q with
    | nil => simpa
    | cons hstep q ih =>
      intro t ht
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
      exact ht.elim (fun he => he ▸ ha) (ih hstep.mem_support_right t)
  exact ⟨p.induce _ (hp p hr)⟩

end Superlinear.ExactQuantum
