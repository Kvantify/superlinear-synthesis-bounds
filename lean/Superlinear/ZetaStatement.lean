module

public import Statement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Superlinear

/-- Subsets of a k-element set, given by their membership bits. -/
abbrev Cube : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × Cube k

instance cubeDecidableEq : (k : Nat) → DecidableEq (Cube k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => letI := cubeDecidableEq k; inferInstanceAs (DecidableEq (Bool × Cube k))

instance cubeFintype : (k : Nat) → Fintype (Cube k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => letI := cubeFintype k; inferInstanceAs (Fintype (Bool × Cube k))

/-- Membership of the indexed element in the represented subset. -/
def cubeBit : (k : Nat) → Cube k → Fin k → Bool
  | 0, _, i => i.elim0
  | k + 1, (b, s), i => Fin.cases b (cubeBit k s) i

/-- The entry at row S and column T is one exactly when T is contained in S. -/
def zeta : (k : Nat) → Matrix (Cube k) (Cube k) F₂
  | 0 => Matrix.of fun _ _ => 1
  | k + 1 => Matrix.of fun (s, S) (t, T) =>
      if t && !s then 0 else zeta k S T

/-- Eventual additive lower bound furnished by Tomar's Theorem 5.5 under
its external hypotheses. The width is 2^k, so its base-two logarithm is k. -/
def ZetaAdditiveLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
    XORWithin (zeta k) g → c * (2 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)

end Superlinear
