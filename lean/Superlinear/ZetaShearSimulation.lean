module

public import Superlinear.ZetaBatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Superlinear

open scoped Kronecker

private theorem maskRank_le (k : Nat) (m : Cube k) : maskRank k m ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,m⟩ := m
    cases b
    · exact (ih m).trans (Nat.le_succ k)
    · exact Nat.succ_le_succ (ih m)

/-- The masks of one rank, used as the indices of independent copies. -/
abbrev RankMasks (k : Nat) (r : Fin (k+1)) := {m : Cube k // maskRank k m = r.val}

private def rankLayout (k : Nat) :
    (Σ m : Cube k, Cube (maskRank k m)) ≃ (Σ r : Fin (k+1), Cube r.val × RankMasks k r) where
  toFun := fun ⟨m, x⟩ =>
    ⟨⟨maskRank k m, Nat.lt_succ_of_le (maskRank_le k m)⟩, (x, ⟨m, rfl⟩)⟩
  invFun := fun ⟨_, x, m⟩ => ⟨m.val, m.property.symm ▸ x⟩
  left_inv := fun ⟨m, x⟩ => rfl
  right_inv := by
    rintro ⟨⟨r, hr⟩, x, ⟨m, hm⟩⟩
    change maskRank k m = r at hm
    subst r
    rfl

private theorem maskRank_blocks (k : Nat) (a : F₄) :
    Matrix.reindex (rankLayout k) (rankLayout k)
      (Matrix.blockDiagonal' (fun m : Cube k => axisZeta (maskRank k m) (fun _ => a))) =
      Matrix.blockDiagonal' (fun r : Fin (k+1) =>
        axisZeta r.val (fun _ => a) ⊗ₖ (1 : Matrix (RankMasks k r) (RankMasks k r) F₄)) := by
  classical
  apply Matrix.ext
  rintro ⟨r,x,m⟩ ⟨s,y,n⟩
  by_cases hrs : r = s
  · subst s
    by_cases hmn : m = n
    · subst n
      obtain ⟨rv, rvlt⟩ := r
      obtain ⟨mv, hm⟩ := m
      change maskRank k mv = rv at hm
      subst rv
      simp [Matrix.reindex, rankLayout, Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap]
    · have hval : m.val ≠ n.val := fun h => hmn (Subtype.ext h)
      change Matrix.blockDiagonal' (fun m : Cube k => axisZeta (maskRank k m) (fun _ => a))
          ⟨m.val, m.property.symm ▸ x⟩ ⟨n.val, n.property.symm ▸ y⟩ = _
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hval, Matrix.blockDiagonal'_apply_eq]
      simp [Matrix.kroneckerMap, Matrix.one_apply, hmn]
  · have hval : m.val ≠ n.val := by
      intro h
      apply hrs
      apply Fin.ext
      rw [← m.property, ← n.property, h]
    change Matrix.blockDiagonal' (fun m : Cube k => axisZeta (maskRank k m) (fun _ => a))
        ⟨m.val, m.property.symm ▸ x⟩ ⟨n.val, n.property.symm ▸ y⟩ = _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hval, Matrix.blockDiagonal'_apply_ne _ _ _ hrs]

@[expose] noncomputable def batchCount (k : Nat) (r : Fin (k+1)) : Nat :=
  ⌈(k.choose r.val : ℝ) / 2^(k-r.val)⌉₊

/-- All rank batches for the tensor power of a shear use the same original
zeta circuit, including the groups that require padding. -/
theorem tensorMaskedShear_within (k : Nat) (a : F₄) {g : Nat}
    (h : XORWithin (zeta k) g) :
    WeightedWithin (tensorMaskedShear k a) ((∑ r : Fin (k+1), batchCount k r) * (2*g+4*2^k)) := by
  classical
  let v := 2*g + 4*2^k
  let M (r : Fin (k+1)) :=
    axisZeta r.val (fun _ => a) ⊗ₖ (1 : Matrix (RankMasks k r) (RankMasks k r) F₄)
  have batches (r : Fin (k+1)) : WeightedWithin (M r) (batchCount k r * v) := by
    have split : k-r.val + r.val = k := Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)
    have h' : XORWithin (zeta (k-r.val+r.val)) g :=
      Eq.mpr (congrArg (fun n => XORWithin (zeta n) g) split) h
    have hw := weighted_rank_blocks (k-r.val) r.val a h' (RankMasks k r)
    rw [maskRank_number, cube_card, split] at hw
    exact hw
  have grouped := weighted_blocks M _ batches
  rw [← Finset.sum_mul] at grouped
  have reordered := weighted_submatrix grouped (rankLayout k) (rankLayout k).toEmbedding
  have eq : (Matrix.blockDiagonal' M).submatrix (rankLayout k) (rankLayout k) =
      Matrix.blockDiagonal' (fun m : Cube k => axisZeta (maskRank k m) (fun _ => a)) := by
    rw [← maskRank_blocks k a]
    simp
  change WeightedWithin ((Matrix.blockDiagonal' M).submatrix (rankLayout k) (rankLayout k)) _ at reordered
  rw [eq] at reordered
  have back := weighted_submatrix reordered (splitMask k) (splitMask k).toEmbedding
  have eq' : (Matrix.blockDiagonal' (fun m : Cube k => axisZeta (maskRank k m) (fun _ => a))).submatrix
      (splitMask k) (splitMask k) = tensorMaskedShear k a := by
    rw [← tensorMaskedShear_blocks]
    simp
  change WeightedWithin ((Matrix.blockDiagonal' (fun m : Cube k =>
    axisZeta (maskRank k m) (fun _ => a))).submatrix (splitMask k) (splitMask k)) _ at back
  rw [eq'] at back
  exact back

end Superlinear
