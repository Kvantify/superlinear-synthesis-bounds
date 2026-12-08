import OAI.LinearAlgebra.MatrixExponent.Diagram.Present
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Superlinear.ExactQuantum
open OAI.LinearAlgebra.MatrixExponent

variable {F : Type} [Field F]

private def wireSize : Wire → ℕ
  | .unit | .bit => 1
  | .pair a b => wireSize a + wireSize b + 1

private theorem eqTest (a : Wire) (u : Val a) :
    DNet F a .bit (fun x => decide (x = u)) (wireSize a) := by
  induction a with
  | unit => exact DNet.table F .unit .bit _ (by decide)
  | bit => exact DNet.table F .bit .bit _ (by decide)
  | pair a b ha hb =>
    have h := ((ha u.1).par (hb u.2)).comp
      (DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide))
    have he : (fun x : Val (.pair a b) =>
      decide (x.1 = u.1) && decide (x.2 = u.2)) = (fun x => decide (x = u)) := by
      funext x
      simp [Prod.ext_iff]
    exact he ▸ h

private theorem weightedIndicator (a : Wire) (u : Val a) (c : F) :
    ∃ m ≤ wireSize a + 1, Net F a .unit (fun x _ => if x = u then c else 1) m := by
  obtain ⟨v, hcost, hv⟩ := eqTest (F := F) a u
  have hw : Net F .bit .unit (fun b _ => if b then c else 1) 1 :=
    .table .bit .unit _ (by decide)
  refine ⟨v + 1, by omega, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    decide_eq_true_eq] using hv.comp hw

private theorem productNet {a : Wire} {f g : Val a → F} {m n : ℕ}
    (hf : Net F a .unit (fun x _ => f x) m) (hg : Net F a .unit (fun x _ => g x) n) :
    ∃ t ≤ wd a + m + n, Net F a .unit (fun x _ => f x * g x) t := by
  obtain ⟨v, hcost, hdup⟩ := DNet.dup F a
  refine ⟨v + (m + n), by omega, ?_⟩
  have h := (hdup.comp (hf.par hg)).post (.unit' .unit)
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h

private theorem scalarNet (a : Wire) (f : Val a → F) :
    ∃ m ≤ wd a + (wd a + wireSize a + 1) * 2 ^ wd a, Net F a .unit (fun x _ => f x) m := by
  classical
  have aux (s : Finset (Val a)) :
      ∃ m ≤ wd a + (wd a + wireSize a + 1) * s.card,
        Net F a .unit (fun x _ => ∏ u ∈ s, if x = u then f u else 1) m := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v, hv, h⟩ := DNet.discard F a
      exact ⟨v, by simpa using hv, by simpa using h⟩
    | @insert u s hu ih =>
      obtain ⟨m, hm, h₁⟩ := weightedIndicator a u (f u)
      obtain ⟨n, hn, h₂⟩ := ih
      obtain ⟨v, hv, h⟩ := productNet h₁ h₂
      refine ⟨v, ?_, by simpa only [Finset.prod_insert hu] using h⟩
      rw [Finset.card_insert_of_notMem hu, Nat.mul_succ]
      omega
  obtain ⟨m, hcost, hm⟩ := aux Finset.univ
  have hcard : Fintype.card (Val a) = 2 ^ wd a := by
    rw [Fintype.card_congr (bits a)]
    simp
  refine ⟨m, by simpa only [Finset.card_univ, hcard] using hcost, ?_⟩
  simpa only [Finset.prod_ite_eq, Finset.mem_univ, ite_true] using hm

private theorem copyOut (b : Wire) :
    Net F .unit (.pair b b) (fun _ y => if y.1 = y.2 then 1 else 0) (wd b) := by
  induction b with
  | unit => simpa [wd] using (Net.empty (F := F)).post (Rewire.unit .unit)
  | bit => exact .table .unit (.pair .bit .bit) _ (by decide)
  | pair a b ha hb =>
    have h := ((ha.par hb).pre (.unit' .unit)).post (Rewire.middle a b a b)
    simpa only [wd, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using h

private theorem rawTable (a b : Wire) (k : Val a → Val b → F) :
    ∃ m ≤ 3 * wd (.pair a b) + (wd (.pair a b) + wireSize (.pair a b) + 1) *
      2 ^ wd (.pair a b), Net F a b k m := by
  obtain ⟨m, hm', hm⟩ := scalarNet (.pair a b) (fun x => k x.1 x.2)
  obtain ⟨v, hv', hv⟩ := DNet.id F a
  obtain ⟨u, hu', hu⟩ := DNet.id F b
  have hl := (hv.par (copyOut (F := F) b)).pre (.unit' a)
  have hr := (hm.par hu).post ((Rewire.unit' b).comp (Rewire.swap b .unit))
  have h := hl.comp (hr.pre (Rewire.assoc' a b b))
  refine ⟨v + wd b + (m + u), ?_, ?_⟩
  · simp only [wd] at hm' ⊢
    omega
  convert h using 1
  funext x y
  change k x y = ∑ z : Val a × (Val b × Val b),
    ((if x = z.1 then 1 else 0) * (if z.2.1 = z.2.2 then 1 else 0)) *
      (k z.1 z.2.1 * (if z.2.2 = y then 1 else 0))
  rw [Finset.sum_eq_single (x, y, y)]
  · simp
  · rintro ⟨p, q, t⟩ _ hne
    by_cases h₁ : x = p <;> by_cases h₂ : q = t <;> by_cases h₃ : t = y <;>
      simp_all [Prod.ext_iff]
  · simp

private theorem wireSize_word (n : ℕ) : wireSize (word n) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wireSize, ih]; omega

private noncomputable def widthRewire (a : Wire) : slots (word (wd a)) ≃ slots a :=
  Fintype.equivOfCardEq (by simp [wd_word])

private theorem reindex_roundtrip {a b : Wire} (e : slots a ≃ slots b) (x : Val b) :
    reindex e.symm (reindex e x) = x := by
  apply (bits b).injective
  funext i
  simp

/-- Any binary table of total arity at most `r` has a uniformly bounded trivalent realization. -/
theorem trivalent_table (a b : Wire) (k : Val a → Val b → F) {r : ℕ} (hr : wd a + wd b ≤ r) :
    ∃ m ≤ 3 * r + (3 * r + 4) * 2 ^ r, Net F a b k m := by
  let e := widthRewire a
  let f := widthRewire b
  obtain ⟨m, hm, h⟩ := rawTable (word (wd a)) (word (wd b))
    (fun x y => k (reindex e.symm x) (reindex f.symm y))
  refine ⟨m, ?_, ?_⟩
  · have hs : wd (word (wd a)) + wd (word (wd b)) = wd a + wd b := by simp [wd_word]
    have ht : wireSize (.pair (word (wd a)) (word (wd b))) = 2 * (wd a + wd b) + 3 := by
      simp only [wireSize, wireSize_word]
      omega
    rw [ht, wd, hs] at hm
    refine hm.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 hr) (Nat.mul_le_mul ?_ ?_))
    · omega
    · exact Nat.pow_le_pow_right (by decide) hr
  · simpa only [reindex_roundtrip] using
      (h.pre (rewire_reindex e)).post (rewire_reindex f)

/-- Replace every station and keep the original wiring. -/
theorem trivalent_diagram {a b : Wire} (G : Diagram F a b) {r : ℕ}
    (hG : ∀ v, G.arity v ≤ r) :
    ∃ m ≤ Fintype.card G.V * (3 * r + (3 * r + 4) * 2 ^ r), Net F a b G.eval m := by
  classical
  choose m hm hnet using fun v => trivalent_table (F := F) (G.table v).1
    (G.table v).2.1 (G.table v).2.2 (hG v)
  refine ⟨∑ v, m v, ?_, Diagram.realize (Net F) Net.empty Net.par Net.pre Net.post Net.trace G m hnet⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hm v)

end Superlinear.ExactQuantum
