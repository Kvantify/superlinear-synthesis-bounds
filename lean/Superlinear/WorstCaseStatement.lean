module

public import Statement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Superlinear

noncomputable def worstCaseScale (n : Nat) : ℝ := (n : ℝ)^2 / Real.logb 2 n

/-- The worst-case CNOT-only upper bound cited from Patel, Markov and Hayes. -/
def PMHLinearUpperBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : Nat, ∀ n ≥ n₀,
    ∀ A : Matrix (Fin n) (Fin n) F₂, A.det ≠ 0 →
      (linearCost A : ℝ) ≤ C * worstCaseScale n

end Superlinear
