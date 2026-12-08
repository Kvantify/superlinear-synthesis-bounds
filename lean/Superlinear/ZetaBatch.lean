module

public import Superlinear.ZetaMask
public import Superlinear.Zeta
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Embedding

public section

namespace Superlinear

open scoped Kronecker

/-- Split the active axes from the axes that index the parallel batch. -/
def splitCube (q : Nat) : (p : Nat) → Cube (q+p) ≃ Cube p × Cube q
  | 0 => (Equiv.punitProd _).symm
  | p+1 => (Equiv.prodCongr (Equiv.refl Bool) (splitCube q p)).trans
      (Equiv.prodAssoc Bool (Cube p) (Cube q)).symm

/-- The first p axes carry a shear, while the other axes act as identities. -/
def prefixAxes (q p : Nat) (a : F₄) : Fin (q+p) → F₄ :=
  fun i => if i.val < p then a else 0

private theorem zetaShear_zero : zetaShear 0 = 1 := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [zetaShear]

private theorem zero_axisZeta (k : Nat) : axisZeta k (fun _ => 0) = 1 := by
  induction k with
  | zero => exact Matrix.ext fun ⟨⟩ ⟨⟩ => rfl
  | succ k ih => rw [axisZeta, zetaShear_zero, show (fun _ : Fin (k+1) => (0 : F₄)) ∘ Fin.succ =
        (fun _ : Fin k => 0) from rfl, ih, Matrix.one_kronecker_one]

private theorem prefixAxes_succ (q p : Nat) (a : F₄) :
    prefixAxes q (p+1) a ∘ Fin.succ = prefixAxes q p a := by
  funext i
  simp [prefixAxes]

/-- A tensor with p active axes and q inactive axes acts as the same
p-dimensional transform on 2^q independent batches. -/
theorem reindex_prefixAxes (q p : Nat) (a : F₄) :
    Matrix.reindex (splitCube q p) (splitCube q p) (axisZeta (q+p) (prefixAxes q p a)) =
      axisZeta p (fun _ => a) ⊗ₖ (1 : Matrix (Cube q) (Cube q) F₄) := by
  induction p with
  | zero =>
    have identity : axisZeta (q+0) (prefixAxes q 0 a) = 1 := by
      change axisZeta q (prefixAxes q 0 a) = 1
      have zero : prefixAxes q 0 a = fun _ : Fin q => (0 : F₄) := by
        funext i
        simp [prefixAxes]
      simpa only [zero] using zero_axisZeta q
    rw [identity]
    apply Matrix.ext
    rintro ⟨⟨⟩,s⟩ ⟨⟨⟩,t⟩
    change (1 : Matrix (Cube q) (Cube q) F₄) s t =
      1 * (1 : Matrix (Cube q) (Cube q) F₄) s t
    rw [one_mul]
  | succ p ih =>
    apply Matrix.ext
    rintro ⟨⟨b,s⟩, s'⟩ ⟨⟨c,t⟩, t'⟩
    have head : prefixAxes q (p+1) a 0 = a := by simp [prefixAxes]
    have entry := congrFun (congrFun ih (s,s')) (t,t')
    change zetaShear (prefixAxes q (p+1) a 0) b c *
        axisZeta (q+p) (prefixAxes q (p+1) a ∘ Fin.succ)
          ((splitCube q p).symm (s,s')) ((splitCube q p).symm (t,t')) = _
    rw [head, prefixAxes_succ]
    change zetaShear a b c *
        (Matrix.reindex (splitCube q p) (splitCube q p) (axisZeta (q+p) (prefixAxes q p a)))
          (s,s') (t,t') = _
    rw [entry]
    change zetaShear a b c * (axisZeta p (fun _ => a) s t * (1 : Matrix (Cube q) (Cube q) F₄) s' t') =
      (zetaShear a b c * axisZeta p (fun _ => a) s t) * (1 : Matrix (Cube q) (Cube q) F₄) s' t'
    rw [mul_assoc]

theorem weighted_batch (q p : Nat) (a : F₄) {g : Nat}
    (h : XORWithin (zeta (q+p)) g) :
    WeightedWithin (axisZeta p (fun _ => a) ⊗ₖ (1 : Matrix (Cube q) (Cube q) F₄))
      (2*g + 4*Fintype.card (Cube (q+p))) := by
  have hw := axisZeta_within (q+p) (prefixAxes q p a) h
  have hs := weighted_submatrix hw (splitCube q p).symm (splitCube q p).symm.toEmbedding
  change WeightedWithin (Matrix.reindex (splitCube q p) (splitCube q p) _) _ at hs
  rw [reindex_prefixAxes] at hs
  exact hs

/-- Batch a selected collection of p-dimensional blocks into q inactive axes,
padding the last batch. Embedding the selected blocks costs no gates. -/
theorem weighted_rank_blocks (q p : Nat) (a : F₄) {g : Nat}
    (h : XORWithin (zeta (q+p)) g) (J : Type*) [Fintype J] [DecidableEq J] :
    WeightedWithin (axisZeta p (fun _ => a) ⊗ₖ (1 : Matrix J J F₄))
      (⌈(Fintype.card J : ℝ) / 2^q⌉₊ * (2*g + 4*Fintype.card (Cube (q+p)))) := by
  classical
  let b := ⌈(Fintype.card J : ℝ) / 2^q⌉₊
  let v := 2*g + 4*Fintype.card (Cube (q+p))
  let M := axisZeta p (fun _ => a)
  have size : Fintype.card J ≤ Fintype.card (Fin b × Cube q) := by
    rw [Fintype.card_prod, Fintype.card_fin, cube_card]
    have hb : (Fintype.card J : ℝ) / (2 : ℝ)^q ≤ b := Nat.le_ceil _
    exact_mod_cast (div_le_iff₀ (by positivity)).mp hb
  let pack : J ↪ Fin b × Cube q :=
    (Fintype.equivFin J).toEmbedding.trans
      ((Fin.castLEEmb size).trans (Fintype.equivFin (Fin b × Cube q)).symm.toEmbedding)
  let entry : (Cube p × J) ↪ (Σ _ : Fin b, Cube p × Cube q) := {
    toFun := fun x => ⟨(pack x.2).1, (x.1, (pack x.2).2)⟩
    inj' := by
      intro x y he
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      have hx : x.1 = y.1 := congrArg (fun z : Cube p × Cube q => z.1) he.2
      have hy : (pack x.2).2 = (pack y.2).2 := congrArg (fun z : Cube p × Cube q => z.2) he.2
      exact Prod.ext hx (pack.injective (Prod.ext he.1 hy)) }
  let B : Fin b → Matrix (Cube p × Cube q) (Cube p × Cube q) F₄ :=
    fun _ => M ⊗ₖ (1 : Matrix (Cube q) (Cube q) F₄)
  have hb : WeightedWithin (Matrix.blockDiagonal' B) (b*v) := by
    simpa [B, v] using
      weighted_blocks B (fun _ => v) (fun _ => weighted_batch q p a h)
  have hs := weighted_submatrix hb entry entry
  have eq : (Matrix.blockDiagonal' B).submatrix entry entry = M ⊗ₖ (1 : Matrix J J F₄) := by
    apply Matrix.ext
    rintro ⟨x,i⟩ ⟨y,j⟩
    by_cases hij : i = j
    · subst j
      change Matrix.blockDiagonal' B ⟨(pack i).1, (x, (pack i).2)⟩
          ⟨(pack i).1, (y, (pack i).2)⟩ = _
      simp [B, Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap]
    · change Matrix.blockDiagonal' B ⟨(pack i).1, (x, (pack i).2)⟩
          ⟨(pack j).1, (y, (pack j).2)⟩ = _
      by_cases hh : (pack i).1 = (pack j).1
      · have tail : (pack i).2 ≠ (pack j).2 := fun e => hij (pack.injective (Prod.ext hh e))
        simp [B, hh, Matrix.kroneckerMap,
          Matrix.one_apply, hij, tail]
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hh, Matrix.kroneckerMap, Matrix.one_apply, hij]
  rw [eq] at hs
  exact hs


end Superlinear
