module

public import Superlinear.ZetaStatement
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Superlinear

abbrev PaddedWires (N : Nat) := Cube (Nat.log 2 N) ⊕ Fin (N - 2^(Nat.log 2 N))

/-- The subset zeta transform on the largest power of two, with an identity
block on the remaining wires. -/
def paddedZeta (N : Nat) : Matrix (PaddedWires N) (PaddedWires N) F₂ :=
  Matrix.fromBlocks (zeta (Nat.log 2 N)) 0 0 1

end Superlinear
