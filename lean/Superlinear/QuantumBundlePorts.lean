import Superlinear.QuantumStatement
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

namespace Superlinear.ExactQuantum
open OAI.LinearAlgebra.MatrixExponent

private theorem double_pow (w : ℕ) : 2^w + 2^w = 2^(w+1) := by
  rw [pow_succ, Nat.mul_two]

/-- Record indices in left-to-right order, with the original ports inside each word. -/
def treePorts (a : Wire) : (w : ℕ) → slots (tree w a) ≃ Fin (2^w) × slots a
  | 0 => (Equiv.uniqueProd (slots a) (Fin 1)).symm
  | w+1 => ((treePorts a w).sumCongr (treePorts a w)).trans
      ((Equiv.sumProdDistrib (Fin (2^w)) (Fin (2^w)) (slots a)).symm.trans
        (((finSumFinEquiv.trans (finCongr (double_pow w))).prodCongr (Equiv.refl _))))

/-- The extra unit bundle in `lists w 1` has no ports. -/
def bundlePorts (w : ℕ) : slots (lists w 1) ≃ Fin (2^w) × slots (word (2*w)) :=
  (Equiv.sumEmpty (slots (tree w (word (2*w)))) Empty).trans (treePorts (word (2*w)) w)

def treeRecord {a : Wire} (w : ℕ) (x : Val (tree w a)) (i : Fin (2^w)) : Val a :=
  (bits a).symm fun j => bits (tree w a) x ((treePorts a w).symm (i, j))

theorem flatten_eq_ofFn {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    flatten w x = List.ofFn (treeRecord w x) := by
  induction w with
  | zero =>
    rw [flatten, List.ofFn_succ, List.ofFn_zero]
    congr 1
    exact ((bits a).symm_apply_apply x).symm
  | succ w ih =>
    rw [flatten, ih, ih, ← List.ofFn_fin_append, List.ofFn_congr (double_pow w)]
    apply congrArg List.ofFn
    funext j
    apply (bits a).injective
    funext p
    have hc : ∃ t : Fin (2^w) ⊕ Fin (2^w), j = finCongr (double_pow w) (finSumFinEquiv t) :=
      ⟨finSumFinEquiv.symm ((finCongr (double_pow w)).symm j), by simp⟩
    obtain ⟨t, rfl⟩ := hc
    rcases t with t | t
    · simp [treeRecord, treePorts, Fin.append_left, finSumFinEquiv_apply_left, bits]
    · simp [treeRecord, treePorts, Fin.append_right, finSumFinEquiv_apply_right, bits, -Fin.natAdd_eq_addNat]

def bundleRecord (w : ℕ) (x : slots (lists w 1) → Bool) (i : Fin (2^w)) : Val (word (2*w)) :=
  (bits (word (2*w))).symm fun p => x ((bundlePorts w).symm (i, p))

theorem bundleWords_eq_ofFn (w : ℕ) (x : slots (lists w 1) → Bool) :
    bundleWords w x = List.ofFn (bundleRecord w x) := by
  rw [bundleWords, flatten_eq_ofFn]
  congr 1
  funext i
  apply (bits _).injective
  funext p
  simp only [treeRecord, bundleRecord, Equiv.apply_symm_apply]
  exact congrFun ((bits (lists w 1)).apply_symm_apply x) (.inl ((treePorts (word (2*w)) w).symm (i,p)))

theorem bundleDistinct_iff_injective (w : ℕ) (x : slots (lists w 1) → Bool) :
    bundleDistinct w x ↔ Function.Injective (bundleRecord w x) := by
  change (bundleWords w x).Nodup ↔ _
  rw [bundleWords_eq_ofFn, List.nodup_ofFn]

end Superlinear.ExactQuantum
