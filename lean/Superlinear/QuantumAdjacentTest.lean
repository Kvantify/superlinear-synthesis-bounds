module

public import Superlinear.ReversibleBoolean
public import Superlinear.QuantumDistinctnessScale
import Mathlib.Tactic.Linarith

public section

namespace Superlinear.ExactQuantum.BitFormula

variable {ι : Type*}

private def disj (a b : BitFormula ι) : BitFormula ι := .not (.conj (.not a) (.not b))

private theorem eval_disj (x : ι → Bool) (a b : BitFormula ι) :
    (disj a b).eval x = (a.eval x || b.eval x) := by
  simp [disj, eval, Bool.not_and]

private def anyFormula : List (BitFormula ι) → BitFormula ι
  | [] => .constant false
  | a :: as => disj a (anyFormula as)

private theorem eval_anyFormula (x : ι → Bool) (as : List (BitFormula ι)) :
    (anyFormula as).eval x = as.any (eval x) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [anyFormula, eval_disj, ih, List.any_cons]

private theorem xor_list_workspace (as : List (ι × ι)) :
    (anyFormula (as.map fun (a, b) => .xor (.input a) (.input b))).workspace = 7 * as.length + 1 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨i, j⟩
    simp only [List.map_cons, anyFormula, disj, workspace, List.length_cons] at ih ⊢
    omega

/-- Compare two words wired to their respective input addresses. -/
def different {l : ℕ} (a b : Fin l → ι) : BitFormula ι :=
  anyFormula ((List.ofFn fun j => (a j, b j)).map fun (i, k) => .xor (.input i) (.input k))

private theorem xor_true_iff_ne (a b : Bool) : Bool.xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem different_eval {l : ℕ} (a b : Fin l → ι) (x : ι → Bool) :
    (different a b).eval x = true ↔ x ∘ a ≠ x ∘ b := by
  classical
  rw [different, eval_anyFormula, List.any_eq_true]
  simp only [List.mem_map, List.mem_ofFn, exists_exists_and_eq_and, eval, xor_true_iff_ne]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩ heq
    exact hj (congrFun heq j)
  · intro hn
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact ⟨(a j, b j), ⟨j, rfl⟩, hj⟩

theorem different_workspace {l : ℕ} (a b : Fin l → ι) :
    (different a b).workspace = 7*l+1 := by
  rw [different, xor_list_workspace, List.length_ofFn]

/-- Test that every neighboring pair of words is unequal. -/
def adjacentFormula {l : ℕ} : List (Fin l → ι) → BitFormula ι
  | a :: b :: xs => .conj (different a b) (adjacentFormula (b :: xs))
  | _ => .constant true

theorem adjacentFormula_eval {l : ℕ} (x : ι → Bool) : ∀ as : List (Fin l → ι),
    (adjacentFormula as).eval x = true ↔ (as.map (x ∘ ·)).IsChain (· ≠ ·)
  | [] => by simp [adjacentFormula, eval]
  | [_] => by simp [adjacentFormula, eval]
  | a :: b :: xs => by
    simp only [adjacentFormula, eval, Bool.and_eq_true, List.map_cons, List.isChain_cons_cons,
      different_eval, adjacentFormula_eval x (b :: xs)]

theorem adjacentFormula_workspace {l : ℕ} : ∀ as : List (Fin l → ι),
    (adjacentFormula as).workspace ≤ (7*l+2)*as.length + 1
  | [] => by simp [adjacentFormula, workspace]
  | [_] => by simp [adjacentFormula, workspace]
  | a :: b :: xs => by
    have ih := adjacentFormula_workspace (b :: xs)
    simp only [adjacentFormula, workspace, different_workspace, List.length_cons] at ih ⊢
    simp only [Nat.mul_add, Nat.mul_one] at ih ⊢
    omega

/-- The adjacent-word tester uses only X, CNOT and Toffoli. Its designated work bit
is correct with all work bits initialized to zero. -/
theorem adjacent_test {l : ℕ} (as : List (Fin l → ι)) (hl : 1 ≤ l) (ha : as ≠ []) :
    ∃ (s : ℕ) (P : List (Instruction ι)), 0 < s ∧
      (∀ g ∈ P, g.Fits 0 s) ∧ P.countP Instruction.charged ≤ 20 * (l * as.length) ∧
      ∀ x : ι → Bool, run x P (fun _ => false) 0 = true ↔ (as.map (x ∘ ·)).IsChain (· ≠ ·) := by
  let a := adjacentFormula as
  refine ⟨a.workspace, a.compile 0, a.workspace_pos, ?_, ?_, ?_⟩
  · intro g hg
    simpa using compile_fits a 0 g hg
  · have hc := compile_cost a 0
    have hs := adjacentFormula_workspace as
    change a.workspace ≤ (7*l+2)*as.length + 1 at hs
    have hm : 1 ≤ as.length := List.length_pos_iff.mpr ha
    have hmul : as.length ≤ l * as.length := by simpa using Nat.mul_le_mul_right as.length hl
    nlinarith only [hc, hs, hm, hmul]
  · intro x
    rw [compile_correct a x 0 _ (by simp)]
    exact adjacentFormula_eval x as

end Superlinear.ExactQuantum.BitFormula
