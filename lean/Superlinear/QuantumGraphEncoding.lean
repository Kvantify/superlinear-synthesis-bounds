import Superlinear.QuantumBundlePorts
import Superlinear.DistinctnessGraph

namespace Superlinear.ExactQuantum
open OAI.LinearAlgebra.MatrixExponent

theorem graphBits_card (w : ℕ) : Fintype.card (EdgePorts w) = graphBits w := by
  simp only [EdgePorts, LabelPorts, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option, card_slots, wd_word, graphBits]
  ring

private noncomputable def labelHalves (w : ℕ) : slots (word (2*w)) ≃ Fin w ⊕ Fin w :=
  (Fintype.equivFinOfCardEq ((card_slots (word (2*w))).trans (wd_word _))).trans
    ((finCongr (two_mul w)).trans finSumFinEquiv.symm)

/-- In the encoding, the first bit tags values. The root and position labels
are distinguished by their first half; the position index is in the second half. -/
noncomputable def vertexBits (w : ℕ) : GraphVertex (Val (word (2*w))) (2^w) → VertexLabel w
  | .inl none, none => false
  | .inl none, some p => Sum.elim (fun _ => true) (fun _ => false) (labelHalves w p)
  | .inl (some _), none => true
  | .inl (some v), some p => bits (word (2*w)) v p
  | .inr _, none => false
  | .inr i, some p => Sum.elim (fun _ => false) (fun j : Fin w => i.val.testBit j) (labelHalves w p)

theorem vertexBits_injective {w : ℕ} (hw : 0 < w) : Function.Injective (vertexBits w) := by
  let j₀ : Fin w := ⟨0, hw⟩
  let p₀ := some ((labelHalves w).symm (.inl j₀))
  have hroot (i : Fin (2^w)) : vertexBits w graphRoot p₀ ≠ vertexBits w (graphPosition i) p₀ := by
    simp [p₀, vertexBits]
  rintro (a | i) (b | j) h
  · cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => have h' := congrFun h none; simp [vertexBits] at h'
    | some a =>
      cases b with
      | none => have h' := congrFun h none; simp [vertexBits] at h'
      | some b =>
        congr 2
        apply (bits _).injective
        funext p
        exact congrFun h (some p)
  · cases a with
    | none => exact (hroot j (congrFun h p₀)).elim
    | some a => have h' := congrFun h none; simp [vertexBits] at h'
  · cases b with
    | none => exact (hroot i (congrFun h.symm p₀)).elim
    | some b => have h' := congrFun h none; simp [vertexBits] at h'
  · congr 1
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < w
    · have h' := congrFun h (some ((labelHalves w).symm (.inr ⟨k, hk⟩)))
      simpa [vertexBits] using h'
    · have hk' : 2^w ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)
      rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hk'), Nat.testBit_lt_two_pow (j.isLt.trans_le hk')]

private def recordEndpoint {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) : Bool → Bool → GraphVertex α m
  | false, false => graphRoot
  | true, true => graphValue (f i)
  | _, _ => graphPosition i

/-- Turn the list of records into the two listed undirected edges per position. -/
noncomputable def graphEncoding (w : ℕ) (x : slots (lists w 1) → Bool) : EdgePorts w → Bool :=
  fun (i, e, side, p) => vertexBits w (recordEndpoint (bundleRecord w x) i e side) p

private theorem recordGraph_edges {α : Type*} {m : ℕ} (f : Fin m → α) :
    (recordGraph f).edgeSet = Set.range (fun k : Fin m × Bool =>
      s(recordEndpoint f k.1 k.2 false, recordEndpoint f k.1 k.2 true)) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    constructor
    · intro he
      have ha := (SimpleGraph.mem_edgeSet _).mp he
      rcases u with a | i <;> rcases v with b | j
      · exact ha.elim
      · change a = none ∨ a = some (f j) at ha
        rcases ha with rfl | rfl
        · exact ⟨(j,false), rfl⟩
        · exact ⟨(j,true), Sym2.eq_swap⟩
      · change b = none ∨ b = some (f i) at ha
        rcases ha with rfl | rfl
        · exact ⟨(i,false), Sym2.eq_swap⟩
        · exact ⟨(i,true), rfl⟩
      · exact ha.elim
    · rintro ⟨⟨i, e⟩, he⟩
      rw [← he]
      cases e
      · exact (SimpleGraph.mem_edgeSet _).mpr (.inl rfl)
      · exact (SimpleGraph.mem_edgeSet _).mpr (.inr rfl)

theorem graphOfInputs_encoding {w : ℕ} (hw : 0 < w) (x : slots (lists w 1) → Bool) :
    graphOfInputs w (graphEncoding w x) =
      (recordGraph (bundleRecord w x)).map (vertexBits w) := by
  let e : GraphVertex (Val (word (2*w))) (2^w) ↪ VertexLabel w := ⟨vertexBits w, vertexBits_injective hw⟩
  let G := recordGraph (bundleRecord w x)
  have he : Sym2.map e '' G.edgeSet = Set.range (fun k : Fin (2^w) × Bool =>
      s((fun p => graphEncoding w x (k.1,k.2,false,p)), (fun p => graphEncoding w x (k.1,k.2,true,p)))) := by
    rw [show G.edgeSet = _ from recordGraph_edges _]
    ext pair
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, rfl⟩
  change SimpleGraph.fromEdgeSet _ = G.map e
  have hset := SimpleGraph.edgeSet_map e G
  change (G.map e).edgeSet = Sym2.map e '' G.edgeSet at hset
  rw [← he, ← hset, SimpleGraph.fromEdgeSet_edgeSet]

theorem graphEncoding_acyclic_iff {w : ℕ} (hw : 0 < w) (x : slots (lists w 1) → Bool) :
    (graphOfInputs w (graphEncoding w x)).IsAcyclic ↔ bundleDistinct w x := by
  rw [graphOfInputs_encoding hw, bundleDistinct_iff_injective, ← acyclic_recordGraph_iff]
  let e : GraphVertex (Val (word (2*w))) (2^w) ↪ VertexLabel w := ⟨vertexBits w, vertexBits_injective hw⟩
  exact ⟨SimpleGraph.IsAcyclic.of_map e, acyclic_map_embedding e⟩

/-- Each original bit appears exactly once, in the value endpoint of its second edge. -/
def graphLivePorts (w : ℕ) : slots (lists w 1) ↪ EdgePorts w :=
  ⟨fun p => ((bundlePorts w p).1, true, true, some (bundlePorts w p).2), by
    intro p q h
    apply (bundlePorts w).injective
    exact Prod.ext (congrArg (fun u : EdgePorts w => u.1) h)
      (Option.some.inj (congrArg (fun u : EdgePorts w => u.2.2.2) h))⟩

@[simp] theorem graphEncoding_live (w : ℕ) (x : slots (lists w 1) → Bool) (p : slots (lists w 1)) :
    graphEncoding w x (graphLivePorts w p) = x p := by
  change bits (word (2*w)) (bundleRecord w x (bundlePorts w p).1) (bundlePorts w p).2 = x p
  simp [bundleRecord]

theorem graphEncoding_fixed (w : ℕ) (x : slots (lists w 1) → Bool) (p : EdgePorts w)
    (hp : p ∉ Set.range (graphLivePorts w)) : graphEncoding w x p = graphEncoding w (fun _ => false) p := by
  rcases p with ⟨i, e, k, p⟩
  cases e <;> cases k <;> cases p <;> try rfl
  rename_i p
  have hr : (i, true, true, some p) ∈ Set.range (graphLivePorts w) := by
    refine ⟨(bundlePorts w).symm (i,p), ?_⟩
    change (((bundlePorts w) ((bundlePorts w).symm (i,p))).1, true, true,
      some ((bundlePorts w) ((bundlePorts w).symm (i,p))).2) = _
    rw [Equiv.apply_symm_apply]
  exact (hp hr).elim

theorem graphEncoding_promise {w : ℕ} (hw : 0 < w) (x : slots (lists w 1) → Bool) :
    TreeOrFourCycle (graphOfInputs w (graphEncoding w x)) := by
  rw [graphOfInputs_encoding hw]
  let e : GraphVertex (Val (word (2*w))) (2^w) ↪ VertexLabel w := ⟨vertexBits w, vertexBits_injective hw⟩
  let f := bundleRecord w x
  let G := recordGraph f
  let H := G.map e
  change TreeOrFourCycle H
  let L : Set (VertexLabel w) := Set.range fun v : Option (Val (word (2*w))) => e (.inl v)
  let R : Set (VertexLabel w) := Set.range fun i : Fin (2^w) => e (.inr i)
  have hb : H.IsBipartiteWith L R := by
    constructor
    · apply Set.disjoint_left.mpr
      rintro s ⟨v, hv⟩ ⟨i, hi⟩
      cases (e.injective (hv.trans hi.symm) : Sum.inl v = Sum.inr i)
    · intro a b hab
      obtain ⟨u, v, h, rfl, rfl⟩ := (SimpleGraph.map_adj e G _ _).mp hab
      rcases u with u | i <;> rcases v with v | j
      · exact h.elim
      · exact .inl ⟨⟨u, rfl⟩, ⟨j, rfl⟩⟩
      · exact .inr ⟨⟨i, rfl⟩, ⟨v, rfl⟩⟩
      · exact h.elim
  refine ⟨hb.isBipartite, ?_⟩
  let hom : G →g H := ⟨e, fun h => (SimpleGraph.map_adj_apply (f := e)).mpr h⟩
  by_cases hf : Function.Injective f
  · left
    have hroot : e graphRoot ∈ H.support := by
      let i : Fin (2^w) := ⟨0, Nat.two_pow_pos w⟩
      exact (hom.map_rel (show G.Adj graphRoot (graphPosition i) from .inl rfl)).mem_support_left
    refine ⟨connected_support_of_root H (e graphRoot) hroot ?_, (acyclic_map_embedding e
      (acyclic_recordGraph_of_inj hf)).induce _⟩
    intro v hv
    obtain ⟨t, ht⟩ := hv
    obtain ⟨u, b, hab, rfl, _⟩ := (SimpleGraph.map_adj e G v t).mp ht
    obtain ⟨walk⟩ := root_reachable_of_support u hab.mem_support_left
    exact ⟨walk.map hom⟩
  · right
    unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i, j, heq, hne⟩ := hf
    obtain ⟨p, hp, hn⟩ := recordGraph_four_cycle hne heq
    exact ⟨e graphRoot, p.map hom, hp.map (f := hom) e.injective, by simpa using hn⟩

end Superlinear.ExactQuantum
