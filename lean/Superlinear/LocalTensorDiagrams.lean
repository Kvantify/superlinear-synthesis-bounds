import Superlinear.TrivalentTables

namespace Superlinear.ExactQuantum
open OAI.LinearAlgebra.MatrixExponent

variable {F : Type} {a b c : Wire}

noncomputable def splitSlots (s : slots c ↪ slots a) :
    slots c ⊕ {i : slots a // i ∉ Set.range s} ≃ slots a := by
  classical
  exact ((Equiv.ofInjective s s.injective).sumCongr (.refl _)).trans (Equiv.sumCompl _)

@[simp] theorem splitSlots_on (s : slots c ↪ slots a) (i : slots c) :
    splitSlots s (.inl i) = s i := rfl

@[simp] theorem splitSlots_off (s : slots c ↪ slots a) (i : {i : slots a // i ∉ Set.range s}) :
    splitSlots s (.inr i) = i.val := rfl

/-- Within an exterior bundle, replace the bits on the selected ordered wires. -/
noncomputable def updateVal (s : slots c ↪ slots a) (x : Val a) (z : slots c → Bool) : Val a :=
  (bits a).symm (Sum.elim z (fun i => bits a x i.val) ∘ (splitSlots s).symm)

private theorem bits_updateVal (s : slots c ↪ slots a) (x : Val a) (z : slots c → Bool)
    (i : slots c ⊕ {i : slots a // i ∉ Set.range s}) :
    bits a (updateVal s x z) (splitSlots s i) = Sum.elim z (fun j => bits a x j.val) i := by
  unfold updateVal
  rw [Equiv.apply_symm_apply]
  simp

@[simp] theorem updateVal_on (s : slots c ↪ slots a) (x : Val a) (z : slots c → Bool) (i : slots c) :
    bits a (updateVal s x z) (s i) = z i := by
  simpa only [splitSlots_on, Sum.elim_inl] using bits_updateVal s x z (.inl i)

@[simp] theorem updateVal_off (s : slots c ↪ slots a) (x : Val a) (z : slots c → Bool)
    (i : slots a) (hi : i ∉ Set.range s) : bits a (updateVal s x z) i = bits a x i := by
  simpa only [splitSlots_off, Sum.elim_inr] using bits_updateVal s x z (.inr ⟨i, hi⟩)

private noncomputable def attachSource (s : slots c ↪ slots a) (E : Type) :
    slots c ⊕ (slots a ⊕ E) ≃ slots a ⊕ (slots c ⊕ E) :=
  (Equiv.refl _).sumCongr (((splitSlots s).symm.sumCongr (.refl E)).trans
    (((Equiv.sumComm _ _).sumCongr (.refl E)).trans (Equiv.sumAssoc _ _ _))) |>.trans
      ((Equiv.sumAssoc _ _ _).symm.trans ((splitSlots s).sumCongr (.refl _)))

private def attachTarget (a c : Wire) (E : Type) :
    slots c ⊕ (slots a ⊕ E) ≃ slots a ⊕ (slots c ⊕ E) :=
  ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumComm _ _).sumCongr (.refl E))).trans
    (Equiv.sumAssoc _ _ _)

/-- Insert a table on a subset of a diagram's exterior inputs. All other input
ports stay exterior and require no extra vertex. -/
noncomputable abbrev prependTable (G : Diagram F a b) (s : slots c ↪ slots a)
    (k : Val c → Val c → F) : Diagram F a b where
  V := Unit ⊕ G.V
  E := slots c ⊕ G.E
  table := Sum.elim (fun _ => ⟨c, c, k⟩) G.table
  src := (Equiv.sumSigmaDistrib _).trans (((Equiv.uniqueSigma _).sumCongr G.src).trans
    (attachSource s G.E))
  dst := (Equiv.sumSigmaDistrib _).trans (((Equiv.uniqueSigma _).sumCongr G.dst).trans
    (attachTarget b c G.E))

@[simp] theorem card_prependTable (G : Diagram F a b) (s : slots c ↪ slots a)
    (k : Val c → Val c → F) : Fintype.card (prependTable G s k).V = 1 + Fintype.card G.V := by
  simpa only [Fintype.card_unit] using (Fintype.card_sum (α := Unit) (β := G.V))

private theorem read_attachSource (G : Diagram F a b) (s : slots c ↪ slots a)
    (x : Val a) (z : slots c → Bool) (t : G.E → Bool) (i : slots a ⊕ G.E) :
    Sum.elim (bits a x) (Sum.elim z t) (attachSource s G.E (.inr i)) =
      Sum.elim (bits a (updateVal s x z)) t i := by
  rcases i with i | i
  · obtain ⟨i, rfl⟩ := (splitSlots s).surjective i
    change _ = bits a (updateVal s x z) (splitSlots s i)
    rw [bits_updateVal]
    cases i <;>
      simp only [attachSource, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.symm_apply_apply] <;> rfl
  · rfl

private theorem read_attachTarget (G : Diagram F a b) (y : Val b) (z : slots c → Bool)
    (t : G.E → Bool) (i : slots b ⊕ G.E) :
    Sum.elim (bits b y) (Sum.elim z t) (attachTarget b c G.E (.inr i)) =
      Sum.elim (bits b y) t i := by
  cases i <;> rfl

theorem eval_prependTable [Field F] (G : Diagram F a b) (s : slots c ↪ slots a)
    (k : Val c → Val c → F) (x : Val a) (y : Val b) :
    (prependTable G s k).eval x y = ∑ z : slots c → Bool,
      k ((bits c).symm (bits a x ∘ s)) ((bits c).symm z) * G.eval (updateVal s x z) y := by
  classical
  let : DecidableEq (slots c ⊕ G.E) := Classical.decEq _
  unfold Diagram.eval
  simp_rw [Finset.mul_sum]
  let e := (Equiv.sumArrowEquivProdArrow (slots c) G.E Bool).symm
  have he := (e.sum_comp (fun z => ∏ v, (prependTable G s k).vertex x y z v)).symm
  refine he.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_sum_type]
  congr 1
  · simp only [Fintype.prod_unique]
    rfl
  · apply Finset.prod_congr rfl
    intro v _
    unfold Diagram.vertex
    apply congrArg₂ (G.table v).2.2
    · exact congrArg (bits (G.table v).1).symm
        (funext fun i => read_attachSource G s x z t (G.src ⟨v, i⟩))
    · exact congrArg (bits (G.table v).2.1).symm
        (funext fun i => read_attachTarget G y z t (G.dst ⟨v, i⟩))

structure LocalTensor (F : Type) (a : Wire) where
  wire : Wire
  placement : slots wire ↪ slots a
  entries : Val wire → Val wire → F

noncomputable def prependTables (G : Diagram F a b) : List (LocalTensor F a) → Diagram F a b
  | [] => G
  | g :: gs => prependTable (prependTables G gs) g.placement g.entries

theorem card_prependTables (G : Diagram F a b) (gs : List (LocalTensor F a)) :
    Fintype.card (prependTables G gs).V = gs.length + Fintype.card G.V := by
  induction gs with
  | nil => rw [prependTables, List.length_nil, Nat.zero_add]
  | cons g gs ih => rw [prependTables, card_prependTable, ih, List.length_cons]; omega

theorem arity_prependTables (G : Diagram F a b) (gs : List (LocalTensor F a)) (r : ℕ)
    (hG : ∀ v, G.arity v ≤ r) (hg : ∀ g ∈ gs, 2 * wd g.wire ≤ r) :
    ∀ v, (prependTables G gs).arity v ≤ r := by
  induction gs with
  | nil => exact hG
  | cons g gs ih =>
    change ∀ v : Unit ⊕ (prependTables G gs).V, _
    rintro (_ | v)
    · have h := hg g (by simp)
      change wd g.wire + wd g.wire ≤ r
      omega
    · exact ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) v

private def pairSlots (a b : Wire) : slots (.pair (.pair a a) (.pair b b)) ≃
    slots (.pair (.pair a b) (.pair a b)) :=
  Equiv.sumSumSumComm _ _ _ _

/-- A unary-readout table for each pair of corresponding output wires. -/
def pairReadout (a : Wire) (f : slots a → Bool → Bool → F) : Diagram F (.pair a a) .unit :=
  match a with
  | .unit => (Diagram.empty F).rename (Equiv.sumEmpty Empty Empty).symm (.refl _)
  | .bit => Diagram.single (fun x _ => f () x.1 x.2)
  | .pair a b =>
    let left := pairReadout a (fun i => f (.inl i))
    let right := pairReadout b (fun i => f (.inr i))
    (left.par right).rename (pairSlots a b) (Equiv.sumEmpty Empty Empty)

theorem pairReadout_card (a : Wire) (f : slots a → Bool → Bool → F) :
    Fintype.card (pairReadout a f).V = wd a := by
  induction a with
  | unit => exact Fintype.card_empty
  | bit => exact Fintype.card_unit
  | pair a b ha hb => exact (Diagram.card_par _ _).trans (congrArg₂ (· + ·) (ha _) (hb _))

theorem pairReadout_arity (a : Wire) (f : slots a → Bool → Bool → F) :
    ∀ v, (pairReadout a f).arity v ≤ 2 := by
  induction a with
  | unit => intro v; exact Empty.elim v
  | bit => intro _; exact Nat.le_refl 2
  | pair a b ha hb =>
    change ∀ v : (pairReadout a _).V ⊕ (pairReadout b _).V, _
    rintro (v | v)
    · exact ha _ v
    · exact hb _ v

theorem pairReadout_eval [Field F] (a : Wire) (f : slots a → Bool → Bool → F)
    (x y : Val a) : (pairReadout a f).eval (x, y) () = ∏ i, f i (bits a x i) (bits a y i) := by
  induction a with
  | unit => rw [pairReadout, Diagram.eval_rename, Diagram.eval_empty]; simp [slots]
  | bit => simp [pairReadout, Diagram.eval_single, bits, slots]
  | pair a b ha hb =>
    rw [pairReadout, Diagram.eval_rename]
    have hre : reindex (pairSlots a b) (x, y) = ((x.1, y.1), (x.2, y.2)) := by
      apply (bits _).injective
      funext i
      rw [bits_reindex]
      rcases i with (i | i) | (i | i) <;> rfl
    rw [hre]
    change (_ : Diagram F _ _).eval _ ((), ()) = _
    rw [Diagram.eval_par, ha, hb]
    change _ = ∏ i : slots a ⊕ slots b, _
    rw [Fintype.prod_sum_type]
    rfl

end Superlinear.ExactQuantum
