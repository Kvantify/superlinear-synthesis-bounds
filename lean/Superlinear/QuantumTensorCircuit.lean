import Superlinear.QuantumGateCompression
import Superlinear.QuantumReadoutFactors
import Superlinear.LocalTensorDiagrams

namespace Superlinear.ExactQuantum
open OAI.LinearAlgebra.MatrixExponent

variable {ι : Type*} {library : ι → Gate} {n : ℕ} {F : Type} [Field F]

private noncomputable def slotIndex (n : ℕ) : slots (word n) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def wordBasis (n : ℕ) : Val (word n) ≃ Basis n :=
  (bits (word n)).trans (Equiv.arrowCongr (slotIndex n) (Equiv.refl Bool))

private noncomputable abbrev blockLeft (g : PaidBlock library n F) :
    LocalTensor F (.pair (word n) (word n)) where
  wire := word (library g.placement.symbol).arity
  placement := ((slotIndex _).toEmbedding.trans
    (g.placement.wires.trans (slotIndex n).symm.toEmbedding)).trans Function.Embedding.inl
  entries := fun x y => g.matrix ((wordBasis (library g.placement.symbol).arity).toFun y)
    ((wordBasis (library g.placement.symbol).arity).toFun x)

omit [Field F] in
private theorem readBlock (g : PaidBlock library n F) (x y : Val (word n)) :
    (wordBasis (library g.placement.symbol).arity).toFun
      ((bits (word (library g.placement.symbol).arity)).symm
        (bits (.pair (word n) (word n)) (x, y) ∘ (blockLeft g).placement)) =
      wordBasis n x ∘ g.placement.wires := by
  funext i
  simp [wordBasis, blockLeft, bits]

omit [Field F] in
private theorem updateBlock (g : PaidBlock library n F) (x y : Val (word n))
    (z : slots (word (library g.placement.symbol).arity) → Bool) :
    updateVal (blockLeft g).placement (x, y) z =
      ((wordBasis n).symm (replaceBits g.placement (wordBasis n x)
        (z ∘ (slotIndex (library g.placement.symbol).arity).symm.toFun)), y) := by
  apply (bits (.pair (word n) (word n))).injective
  funext i
  rcases i with i | i
  · by_cases hi : slotIndex n i ∈ Set.range g.placement.wires
    · obtain ⟨j, hj⟩ := hi
      let e := slotIndex (library g.placement.symbol).arity
      have hslot : (blockLeft g).placement (e.symm j) = .inl i := by
        change Sum.inl ((slotIndex n).symm (g.placement.wires (e (e.symm j)))) = _
        rw [Equiv.apply_symm_apply, hj, Equiv.symm_apply_apply]
      rw [← hslot, updateVal_on, hslot]
      have hbit := replaceBits_on g.placement (wordBasis n x) (z ∘ e.symm) j
      rw [hj] at hbit
      simpa [bits, wordBasis] using hbit.symm
    · have hnot : Sum.inl i ∉ Set.range (blockLeft g).placement := by
        rintro ⟨j, hj⟩
        apply hi
        let e := slotIndex (library g.placement.symbol).arity
        refine ⟨e j, ?_⟩
        have he : (slotIndex n).symm (g.placement.wires (e j)) = i := Sum.inl.inj hj
        rw [← he, Equiv.apply_symm_apply]
      rw [updateVal_off _ _ _ _ hnot]
      have hbit := replaceBits_off g.placement (wordBasis n x)
        (z ∘ (slotIndex (library g.placement.symbol).arity).symm) hi
      simpa [bits, wordBasis] using hbit.symm
  · have hnot : Sum.inr i ∉ Set.range (blockLeft g).placement := by
      rintro ⟨j, hj⟩
      cases (show Sum.inl _ = Sum.inr i from hj)
    rw [updateVal_off _ _ _ _ hnot]
    rfl

private theorem eval_blockLeft (G : Diagram F (.pair (word n) (word n)) .unit)
    (g : PaidBlock library n F) (x y : Val (word n)) :
    (prependTable G (blockLeft g).placement (blockLeft g).entries).eval (x, y) () =
      ∑ u : Basis n, G.eval ((wordBasis n).symm u, y) () *
        extend g.placement g.matrix u (wordBasis n x) := by
  classical
  rw [eval_prependTable]
  rw [sum_extend]
  let e : (slots (word (library g.placement.symbol).arity) → Bool) ≃ Basis (library g.placement.symbol).arity :=
    Equiv.arrowCongr (slotIndex _) (Equiv.refl Bool)
  have he := e.sum_comp (fun u =>
    G.eval ((wordBasis n).symm (replaceBits g.placement (wordBasis n x) u), y) () *
      g.matrix u (wordBasis n x ∘ g.placement.wires))
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_comm]
  apply congrArg₂ (· * ·)
  · exact congrArg (fun v => G.eval v ()) (updateBlock g x y z)
  · have hrow : (wordBasis (library g.placement.symbol).arity).toFun
        ((bits (word (library g.placement.symbol).arity)).symm z) = e z := by
      simp [wordBasis, e]
    exact congrArg₂ (fun u v => g.matrix u v) hrow (readBlock g x y)

private noncomputable abbrev leftBlocks (G : Diagram F (.pair (word n) (word n)) .unit)
    (gs : List (PaidBlock library n F)) : Diagram F (.pair (word n) (word n)) .unit :=
  prependTables G (gs.map blockLeft)

theorem eval_leftBlocks (G : Diagram F (.pair (word n) (word n)) .unit)
    (gs : List (PaidBlock library n F)) (x y : Val (word n)) :
    (leftBlocks G gs).eval (x, y) () =
      ∑ u : Basis n, G.eval ((wordBasis n).symm u, y) () * paidMatrix gs u (wordBasis n x) := by
  classical
  induction gs generalizing x with
  | nil => simp [leftBlocks, prependTables, paidMatrix, Matrix.one_apply, mul_ite]
  | cons g gs ih =>
    change (prependTables G ((g :: gs).map blockLeft)).eval (x, y) () = _
    rw [List.map_cons, prependTables, eval_blockLeft]
    simp_rw [ih, paidMatrix, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp

private def swapInputs (G : Diagram F (.pair (word n) (word n)) .unit) :
    Diagram F (.pair (word n) (word n)) .unit :=
  G.rename (Equiv.sumComm (slots (word n)) (slots (word n))) (.refl _)

private theorem eval_swapInputs (G : Diagram F (.pair (word n) (word n)) .unit) (x y : Val (word n)) :
    (swapInputs G).eval (x, y) () = G.eval (y, x) () := by
  rw [swapInputs, Diagram.eval_rename]
  congr 1
  apply (bits _).injective
  funext i
  rw [bits_reindex]
  cases i <;> rfl

private noncomputable abbrev rightBlocks (G : Diagram F (.pair (word n) (word n)) .unit)
    (gs : List (PaidBlock library n F)) : Diagram F (.pair (word n) (word n)) .unit :=
  swapInputs (leftBlocks (swapInputs G) gs)

theorem eval_rightBlocks (G : Diagram F (.pair (word n) (word n)) .unit)
    (gs : List (PaidBlock library n F)) (x y : Val (word n)) :
    (rightBlocks G gs).eval (x, y) () =
      ∑ u : Basis n, G.eval (x, (wordBasis n).symm u) () * paidMatrix gs u (wordBasis n y) := by
  simp only [rightBlocks, eval_swapInputs, eval_leftBlocks]

omit [Field F] in
private theorem card_leftBlocks (G : Diagram F (.pair (word n) (word n)) .unit)
    (gs : List (PaidBlock library n F)) : Fintype.card (leftBlocks G gs).V = gs.length + Fintype.card G.V := by
  rw [leftBlocks, card_prependTables, List.length_map]

omit [Field F] in
private theorem arity_leftBlocks (G : Diagram F (.pair (word n) (word n)) .unit) (r : ℕ)
    (gs : List (PaidBlock library n F)) (hG : ∀ v, G.arity v ≤ r)
    (hg : ∀ g ∈ gs, 2 * (library g.placement.symbol).arity ≤ r) :
    ∀ v, (leftBlocks G gs).arity v ≤ r := by
  apply arity_prependTables G _ r hG
  intro t ht
  obtain ⟨g, hg', rfl⟩ := List.mem_map.mp ht
  simpa only [blockLeft, wd_word] using hg g hg'

private noncomputable abbrev readout (L M : Fin n → Matrix Bool Bool F) (out : Fin n) :
    Diagram F (.pair (word n) (word n)) .unit :=
  pairReadout (word n) (fun i => terminalWeight L M out (slotIndex n i))

private theorem eval_readout (L M : Fin n → Matrix Bool Bool F) (out : Fin n) (u v : Basis n) :
    (readout L M out).eval ((wordBasis n).symm u, (wordBasis n).symm v) () =
      ∏ q, terminalWeight L M out q (u q) (v q) := by
  rw [readout, pairReadout_eval]
  refine Eq.trans ?_ ((slotIndex n).prod_comp _)
  apply Finset.prod_congr rfl
  intro i _
  have h (z : Basis n) : bits (word n) ((wordBasis n).symm z) i = z (slotIndex n i) := by
    simp [wordBasis]
  rw [h, h]

private noncomputable abbrev paidDiagram (L M : Fin n → Matrix Bool Bool F) (out : Fin n)
    (gs hs : List (PaidBlock library n F)) : Diagram F (.pair (word n) (word n)) .unit :=
  leftBlocks (rightBlocks (readout L M out) hs) gs

private theorem paidDiagram_eval (L M : Fin n → Matrix Bool Bool F) (out : Fin n)
    (gs hs : List (PaidBlock library n F)) (x : Basis n) :
    (paidDiagram L M out gs hs).eval ((wordBasis n).symm x, (wordBasis n).symm x) () =
      doubledSum (localProduct L * paidMatrix gs) (localProduct M * paidMatrix hs) out x := by
  classical
  rw [paidDiagram, eval_leftBlocks, doubledSum_terminal]
  simp_rw [eval_rightBlocks, Equiv.apply_symm_apply, eval_readout, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ac_rfl

private theorem paidDiagram_card (L M : Fin n → Matrix Bool Bool F) (out : Fin n)
    (gs hs : List (PaidBlock library n F)) : Fintype.card (paidDiagram L M out gs hs).V =
      n + gs.length + hs.length := by
  rw [paidDiagram, card_leftBlocks]
  change gs.length + Fintype.card (leftBlocks (swapInputs (readout L M out)) hs).V = _
  rw [card_leftBlocks]
  change gs.length + (hs.length + Fintype.card (readout L M out).V) = _
  rw [readout, pairReadout_card, wd_word]
  omega

private theorem paidDiagram_arity (L M : Fin n → Matrix Bool Bool F) (out : Fin n)
    (gs hs : List (PaidBlock library n F)) (r : ℕ) (hr : ∀ s, (library s).arity ≤ r) :
    ∀ v, (paidDiagram L M out gs hs).arity v ≤ max 2 (2*r) := by
  have hblock (g : PaidBlock library n F) : 2 * (library g.placement.symbol).arity ≤ max 2 (2*r) :=
    (Nat.mul_le_mul_left 2 (hr g.placement.symbol)).trans (le_max_right _ _)
  apply arity_leftBlocks _ _ _ _ (fun g _ => hblock g)
  change ∀ v : (leftBlocks (swapInputs (readout L M out)) hs).V,
    (leftBlocks (swapInputs (readout L M out)) hs).arity v ≤ _
  apply arity_leftBlocks _ _ _ _ (fun g _ => hblock g)
  exact fun v => (pairReadout_arity _ _ v).trans (le_max_left _ _)

private def zeroVal : (a : Wire) → Val a
  | .unit => ()
  | .bit => false
  | .pair a b => (zeroVal a, zeroVal b)

@[simp] private theorem bits_zeroVal (a : Wire) (i : slots a) : bits a (zeroVal a) i = false := by
  induction a with
  | unit => exact i.elim
  | bit => rfl
  | pair a b ha hb => rcases i with i | i; exact ha i; exact hb i

private theorem zeroNet (a : Wire) : DNet F .unit a (fun _ => zeroVal a) (wd a) := by
  induction a with
  | unit => exact ⟨0, le_rfl, .empty⟩
  | bit => exact DNet.table F .unit .bit _ (by decide)
  | pair a b ha hb => exact (ha.par hb).pre (.unit' .unit)

private theorem prepareNet {a : Wire} (input : slots a ↪ Fin n) :
    DNet F a (word n) (fun x => (wordBasis n).symm (prepare0 input (bits a x))) n := by
  classical
  let j := input.trans (slotIndex n).symm.toEmbedding
  let m := Fintype.card {i : slots (word n) // i ∉ Set.range j}
  let f : slots (word m) ≃ {i : slots (word n) // i ∉ Set.range j} :=
    Fintype.equivOfCardEq ((card_slots (word m)).trans (wd_word m))
  let e : slots (.pair a (word m)) ≃ slots (word n) :=
    ((Equiv.refl (slots a)).sumCongr f).trans (splitSlots j)
  have hcard : wd a + m = n := by
    have h := Fintype.card_congr e
    have hleft := (card_slots (.pair a (word m))).trans (show wd (.pair a (word m)) = wd a + m by
      rw [wd, wd_word])
    exact hleft.symm.trans (h.trans ((card_slots (word n)).trans (wd_word n)))
  have hD := ((DNet.id F a).par (zeroNet (F := F) (word m))).pre (Rewire.unit' a)
  have heq : ∀ x : Val a, reindex e.symm (x, zeroVal (word m)) =
      (wordBasis n).symm (prepare0 input (bits a x)) := by
    intro x
    apply (bits (word n)).injective
    funext q
    obtain ⟨i, rfl⟩ := e.surjective q
    rw [bits_reindex, Equiv.symm_apply_apply]
    have hread (i : slots (.pair a (word m))) :
        bits (word n) ((wordBasis n).symm (prepare0 input (bits a x))) (e i) =
          prepare0 input (bits a x) (slotIndex n (e i)) := by simp [wordBasis]
    rw [hread]
    rcases i with i | i
    · have hslot : slotIndex n (e (.inl i)) = input i := by
        change slotIndex n (splitSlots j (.inl i)) = _
        rw [splitSlots_on]
        exact (slotIndex n).apply_symm_apply (input i)
      change bits a x i = _
      rw [hslot, prepare0_on]
    · have hslot : e (.inr i) = (f i).val := splitSlots_off j (f i)
      have hno : slotIndex n (e (.inr i)) ∉ Set.range input := by
        rintro ⟨p, hp⟩
        apply (f i).property
        refine ⟨p, ?_⟩
        change (slotIndex n).symm (input p) = (f i).val
        rw [hp, Equiv.symm_apply_apply, hslot]
      change bits (word m) (zeroVal (word m)) i = _
      rw [bits_zeroVal, prepare0_off _ _ _ hno]
  have h := hD.post (rewire_reindex e.symm)
  simpa only [wd_word, hcard, heq] using h

def tensorBudget (r : ℕ) : ℕ :=
  let R := max 2 (2*r)
  3 * R + (3 * R + 4) * 2 ^ R

/-- Realize the doubled circuit over the coefficient field. The initial register
preparation costs at most two vertices per qubit, and each paid gate contributes
one bounded-arity table in each copy. -/
theorem doubled_circuit_net {a : Wire} (input : slots a ↪ Fin n) (C : Circuit library n)
    (out : Fin n) (r : ℕ) (hr : ∀ s, (library s).arity ≤ r)
    (A B : ∀ s, Operator (library s).arity F) :
    ∃ m ≤ 2*n + (n + 2 * multiGateCount C) * tensorBudget r + 1,
      Net F a .unit (fun x _ => doubledSum (circuitMatrix A C) (circuitMatrix B C) out
        (prepare0 input (bits a x))) m := by
  classical
  obtain ⟨p, L, gs, hgs, hA⟩ := compress_circuit A C
  obtain ⟨q, M, hs, hhs, hB⟩ := compress_circuit B C
  obtain ⟨v, hv, hG⟩ := trivalent_diagram (paidDiagram L M out gs hs) (paidDiagram_arity L M out gs hs r hr)
  rw [paidDiagram_card, hgs, hhs, Nat.add_assoc, ← two_mul] at hv
  have hd := (prepareNet (F := F) input).comp (DNet.dup F (word n))
  obtain ⟨j, hj, hjnet⟩ := hd
  have hnet := (hjnet.comp hG).comp (Net.table .unit .unit (fun _ _ => p*q) (by decide))
  refine ⟨j+v+1, ?_, ?_⟩
  · simp only [wd_word, ← two_mul] at hj
    exact Nat.add_le_add_right (Nat.add_le_add hj hv) _
  convert hnet using 1
  funext x y
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Fintype.sum_unique, hA, hB]
  rw [show (default : Unit) = () from rfl, paidDiagram_eval]
  simp only [doubledSum, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  cases z out
  · exact (zero_mul _).symm
  · let U := (localProduct L * paidMatrix gs : Operator n F) z (prepare0 input (bits a x))
    let V := (localProduct M * paidMatrix hs : Operator n F) z (prepare0 input (bits a x))
    change (p * U) * (q * V) = (U * V) * (p * q)
    ac_rfl

end Superlinear.ExactQuantum
