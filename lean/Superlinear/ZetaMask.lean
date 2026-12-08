module

public import Superlinear.ZetaFourierReduction
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Superlinear

/-- At each axis, either select one of the two active positions or use the
position fixed by the shear. -/
abbrev MaskedCube : Nat → Type
  | 0 => Unit
  | k + 1 => Option Bool × MaskedCube k

instance maskedDecidableEq : (k : Nat) → DecidableEq (MaskedCube k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => letI := maskedDecidableEq k; inferInstanceAs (DecidableEq (Option Bool × MaskedCube k))

instance maskedFintype : (k : Nat) → Fintype (MaskedCube k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => letI := maskedFintype k; inferInstanceAs (Fintype (Option Bool × MaskedCube k))

/-- The number of active axes in a mask. -/
abbrev maskRank : (k : Nat) → Cube k → Nat
  | 0, _ => 0
  | k + 1, (false, m) => maskRank k m
  | k + 1, (true, m) => maskRank k m + 1

private def maskOfBits : (k : Nat) → (Fin k → Bool) → Cube k
  | 0, _ => ()
  | k + 1, f => (f 0, maskOfBits k (f ∘ Fin.succ))

private theorem maskOfBits_bits (k : Nat) (m : Cube k) : maskOfBits k (cubeBit k m) = m := by
  induction k with
  | zero => cases m; rfl
  | succ k ih =>
    obtain ⟨b, m⟩ := m
    change (b, maskOfBits k (cubeBit k m)) = (b, m)
    rw [ih]

private theorem bits_maskOfBits (k : Nat) (f : Fin k → Bool) : cubeBit k (maskOfBits k f) = f := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact congrFun (ih (f ∘ Fin.succ)) i

private def maskFinset (k : Nat) (m : Cube k) : Finset (Fin k) :=
  Finset.univ.filter fun i => cubeBit k m i

private def maskFinsetEquiv (k : Nat) : Cube k ≃ Finset (Fin k) where
  toFun := maskFinset k
  invFun := fun s => maskOfBits k fun i => decide (i ∈ s)
  left_inv m := by
    have eq : (fun i => decide (i ∈ maskFinset k m)) = cubeBit k m := by
      funext i
      simp [maskFinset]
    change maskOfBits k (fun i => decide (i ∈ maskFinset k m)) = _
    rw [eq, maskOfBits_bits]
  right_inv s := by
    apply Finset.ext
    intro i
    change i ∈ maskFinset k (maskOfBits k (fun j => decide (j ∈ s))) ↔ _
    simp [maskFinset, bits_maskOfBits]

private theorem maskRank_card (k : Nat) (m : Cube k) : (maskFinset k m).card = maskRank k m := by
  have count (k : Nat) (m : Cube k) : (maskFinset k m).card =
      ∑ i : Fin k, if cubeBit k m i then 1 else 0 := by
    rw [Finset.card_eq_sum_ite (Finset.subset_univ _)]
    simp [maskFinset]
  rw [count]
  induction k with
  | zero => simp [maskRank]
  | succ k ih =>
    obtain ⟨b,m⟩ := m
    rw [Fin.sum_univ_succ]
    change (if b = true then 1 else 0) +
      (∑ i : Fin k, if cubeBit k m i then 1 else 0) = maskRank (k+1) (b,m)
    rw [ih]
    cases b <;> simp [maskRank, Nat.add_comm]

/-- Exactly binomial(k,r) blocks have r active axes. -/
theorem maskRank_number (k r : Nat) :
    Fintype.card {m : Cube k // maskRank k m = r} = k.choose r := by
  have e := (maskFinsetEquiv k).subtypeEquiv
    (p := fun m => maskRank k m = r) (q := fun s => s.card = r)
    (fun m => by change maskRank k m = r ↔ (maskFinset k m).card = r
                 rw [maskRank_card])
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

/-- Ordering the ternary cube first by mask and then by its active bits. -/
def splitMask : (k : Nat) → MaskedCube k ≃ (Σ m : Cube k, Cube (maskRank k m))
  | 0 => {
      toFun := fun _ => ⟨(), ()⟩
      invFun := fun _ => ()
      left_inv := fun ⟨⟩ => rfl
      right_inv := fun ⟨⟨⟩, ⟨⟩⟩ => rfl }
  | k + 1 => {
      toFun := fun
        | (none, x) => let y := splitMask k x; ⟨(false, y.1), y.2⟩
        | (some bit, x) => let y := splitMask k x; ⟨(true, y.1), (bit, y.2)⟩
      invFun := fun
        | ⟨(false, m), v⟩ => (none, (splitMask k).symm ⟨m, v⟩)
        | ⟨(true, m), (bit, v)⟩ => (some bit, (splitMask k).symm ⟨m, v⟩)
      left_inv := by
        rintro ⟨a, x⟩
        have eta : (⟨((splitMask k) x).1, ((splitMask k) x).2⟩ :
            Σ m : Cube k, Cube (maskRank k m)) = splitMask k x := by
          cases splitMask k x
          rfl
        cases a <;> simp only [eta, Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨⟨b, m⟩, x⟩
        cases b
        · have e := (splitMask k).apply_symm_apply ⟨m, x⟩
          exact congrArg (fun z : Σ m : Cube k, Cube (maskRank k m) =>
            (⟨(false,z.1), z.2⟩ : Σ m : Cube (k+1), Cube (maskRank (k+1) m))) e
        · obtain ⟨a, x⟩ := x
          have e := (splitMask k).apply_symm_apply ⟨m, x⟩
          exact congrArg (fun z : Σ m : Cube k, Cube (maskRank k m) =>
            (⟨(true,z.1), (a,z.2)⟩ : Σ m : Cube (k+1), Cube (maskRank (k+1) m))) e }

open scoped Kronecker

/-- The local lower shear fixes the inactive coordinate. -/
@[expose] def maskedShear (a : F₄) : Matrix (Option Bool) (Option Bool) F₄ :=
  Matrix.of fun s t => match s, t with
    | none, none => 1
    | some x, some y => zetaShear a x y
    | _, _ => 0

@[expose] def tensorMaskedShear : (k : Nat) → F₄ → Matrix (MaskedCube k) (MaskedCube k) F₄
  | 0, _ => Matrix.of fun _ _ => 1
  | k + 1, a => maskedShear a ⊗ₖ tensorMaskedShear k a

/-- The r-dimensional active block at each rank is a zeta tensor of dimension r. -/
theorem tensorMaskedShear_blocks (k : Nat) (a : F₄) :
    Matrix.reindex (splitMask k) (splitMask k) (tensorMaskedShear k a) =
      Matrix.blockDiagonal' (fun m : Cube k => axisZeta (maskRank k m) (fun _ => a)) := by
  induction k with
  | zero =>
    apply Matrix.ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  | succ k ih =>
    apply Matrix.ext
    rintro ⟨⟨b, m⟩, s⟩ ⟨⟨d, n⟩, t⟩
    cases b <;> cases d
    · change maskedShear a none none *
        (Matrix.reindex (splitMask k) (splitMask k) (tensorMaskedShear k a)) ⟨m,s⟩ ⟨n,t⟩ = _
      rw [ih]
      by_cases h : m = n
      · subst n
        simp [maskedShear, Matrix.blockDiagonal'_apply_eq, maskRank]
      · have ne : (false, m) ≠ (false, n) := fun eq => h (congrArg Prod.snd eq)
        simp [maskedShear, Matrix.blockDiagonal'_apply_ne _ _ _ h,
          Matrix.blockDiagonal'_apply_ne _ _ _ ne]
    · obtain ⟨t₀, t⟩ := t
      have ne : (false, m) ≠ (true, n) := by simp
      simp [splitMask, tensorMaskedShear, Matrix.reindex, Matrix.kroneckerMap, maskedShear,
        Matrix.blockDiagonal'_apply_ne _ _ _ ne]
    · obtain ⟨s₀, s⟩ := s
      have ne : (true, m) ≠ (false, n) := by simp
      simp [splitMask, tensorMaskedShear, Matrix.reindex, Matrix.kroneckerMap, maskedShear,
        Matrix.blockDiagonal'_apply_ne _ _ _ ne]
    · obtain ⟨s₀, s⟩ := s
      obtain ⟨t₀, t⟩ := t
      change zetaShear a s₀ t₀ *
        (Matrix.reindex (splitMask k) (splitMask k) (tensorMaskedShear k a)) ⟨m,s⟩ ⟨n,t⟩ = _
      rw [ih]
      by_cases h : m = n
      · subst n
        rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
        rfl
      · have ne : (true, m) ≠ (true, n) := fun eq => h (congrArg Prod.snd eq)
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ ne,
          mul_zero]

end Superlinear
