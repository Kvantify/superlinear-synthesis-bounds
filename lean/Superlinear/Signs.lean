module

public import Statement
import Mathlib.Tactic.Abel

public section

namespace Superlinear

/-- A signed tableau stores the conjugation sign of each Hermitian Pauli generator. -/
@[ext] structure SignedTableau (ι : Type*) where
  labels : Tableau ι
  signs : ι × Fin 2 → F₂

/-- A gate's sign increment on a Hermitian Pauli depends on its labels.
The full signed tableau update adds this increment to the old sign. -/
abbrev SignRule (ι : Type*) := CliffordGate ι → Labels ι F₂ → F₂

private def signedStep [DecidableEq ι] (rule : SignRule ι) (g : CliffordGate ι)
    (a : SignedTableau ι) : SignedTableau ι :=
  ⟨g.apply a.labels, fun j =>
    a.signs j + rule g ⟨fun i => a.labels.x i j, fun i => a.labels.z i j⟩⟩

private def shift (a : SignedTableau ι) (δ : ι × Fin 2 → F₂) : SignedTableau ι :=
  ⟨a.labels, fun j => a.signs j + δ j⟩

private theorem signed_run_shift [DecidableEq ι] (rule : SignRule ι) (gs : List (CliffordGate ι))
    (a : SignedTableau ι) (δ : ι × Fin 2 → F₂) :
    gs.foldl (fun a g => signedStep rule g a) (shift a δ) =
      shift (gs.foldl (fun a g => signedStep rule g a) a) δ := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    have eq : signedStep rule g (shift a δ) = shift (signedStep rule g a) δ := by
      apply SignedTableau.ext
      · rfl
      · funext j
        simp only [signedStep, shift]
        abel
    simp only [List.foldl_cons, eq, ih]

/-- Initial local Paulis. At each wire, the Z factor flips the sign of the
X generator and the X factor flips the sign of the Z generator. -/
def initialPaulis [DecidableEq ι] (x z : ι → F₂) : SignedTableau ι :=
  ⟨identity, fun j => if j.2 = 0 then z j.1 else x j.1⟩

def SignedCliffordWithin [Fintype ι] [DecidableEq ι] (rule : SignRule ι)
    (A : Matrix ι ι F₂) (targetSigns : ι × Fin 2 → F₂) (budget : Nat) : Prop :=
  ∃ (gs : List (CliffordGate ι)) (x z : ι → F₂),
    cnotCost gs ≤ budget ∧
    let final := gs.foldl (fun a g => signedStep rule g a) (initialPaulis x z)
    BasisTableau A final.labels ∧ final.signs = targetSigns

private theorem unsigned_run [DecidableEq ι] (rule : SignRule ι) (gs : List (CliffordGate ι))
    (a : SignedTableau ι) :
    (gs.foldl (fun a g => signedStep rule g a) a).labels =
      gs.foldl (fun a g => g.apply a) a.labels := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- Prescribing all generator signs is free. The argument applies to the
sign update of any chosen lift of the unsigned gates to Clifford gates. -/
theorem signed_clifford_iff [Fintype ι] [DecidableEq ι] (rule : SignRule ι)
    (A : Matrix ι ι F₂) (targetSigns : ι × Fin 2 → F₂) (g : Nat) :
    SignedCliffordWithin rule A targetSigns g ↔ CliffordWithin A g := by
  constructor
  · rintro ⟨gs, x, z, cost, labels, _⟩
    exact ⟨gs, cost, by simpa only [unsigned_run, initialPaulis, cliffordRows] using labels⟩
  · rintro ⟨gs, cost, labels⟩
    let init : SignedTableau ι := ⟨identity, 0⟩
    let base := gs.foldl (fun a g => signedStep rule g a) init
    let δ := targetSigns - base.signs
    let x := fun i => δ (i, 1)
    let z := fun i => δ (i, 0)
    have eq : initialPaulis x z = shift init δ := by
      apply SignedTableau.ext
      · rfl
      · funext ⟨i, j⟩
        have bit : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
        rcases bit j with rfl | rfl <;> simp [initialPaulis, shift, init, x, z]
    refine ⟨gs, x, z, cost, ?_⟩
    change BasisTableau A
      (gs.foldl (fun a g => signedStep rule g a) (initialPaulis x z)).labels ∧
      (gs.foldl (fun a g => signedStep rule g a) (initialPaulis x z)).signs = targetSigns
    rw [eq, signed_run_shift]
    constructor
    · simpa only [shift, unsigned_run, init, cliffordRows] using labels
    · change (fun j => base.signs j + δ j) = targetSigns
      funext j
      simp [δ, add_sub_cancel]

end Superlinear
