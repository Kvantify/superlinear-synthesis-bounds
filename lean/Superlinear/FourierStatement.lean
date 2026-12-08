module

public import Superlinear.ZetaStatement
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Superlinear

instance irreducibleBinaryQuadratic : Fact (∀ r : F₂, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨by decide⟩

/-- The field with four elements in the polynomial basis (1, ω), with ω² = 1 + ω. -/
abbrev F₄ := QuadraticAlgebra F₂ 1 1

abbrev omega₄ : F₄ := QuadraticAlgebra.omega

/-- The coordinates of a field element in the polynomial basis. -/
def coord (z : F₄) (i : Fin 2) : F₂ := if i = 0 then z.re else z.im

/-- The two vectors in the polynomial basis. -/
def basis₄ (i : Fin 2) : F₄ := if i = 0 then 1 else omega₄

/-- Restrict scalars by replacing each field entry with its multiplication block. -/
def binaryMatrix (A : Matrix ι κ F₄) : Matrix (ι × Fin 2) (κ × Fin 2) F₂ :=
  Matrix.of fun (i, a) (j, b) => coord (A i j * basis₄ b) a

/-- Points and frequencies of the elementary abelian group of order 3^k. -/
abbrev TernaryCube : Nat → Type
  | 0 => Unit
  | k + 1 => ZMod 3 × TernaryCube k

instance ternaryDecidableEq : (k : Nat) → DecidableEq (TernaryCube k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => letI := ternaryDecidableEq k; inferInstanceAs (DecidableEq (ZMod 3 × TernaryCube k))

instance ternaryFintype : (k : Nat) → Fintype (TernaryCube k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => letI := ternaryFintype k; inferInstanceAs (Fintype (ZMod 3 × TernaryCube k))

/-- Fourier kernel ω^(u⋅v), written as a product of one factor per coordinate. -/
def fourier : (k : Nat) → Matrix (TernaryCube k) (TernaryCube k) F₄
  | 0 => Matrix.of fun _ _ => 1
  | k + 1 => Matrix.of fun (u, us) (v, vs) =>
      omega₄ ^ (u * v).val * fourier k us vs

/-- Dot product over the group coordinate field, computed modulo three. -/
def ternaryDot : (k : Nat) → TernaryCube k → TernaryCube k → ZMod 3
  | 0, _, _ => 0
  | k + 1, (u, us), (v, vs) => u * v + ternaryDot k us vs

def binaryFourier (k : Nat) := binaryMatrix (fourier k)

def fourierWidth (k : Nat) : Nat := 2 * 3^k

noncomputable def fourierScale (k : Nat) : ℝ :=
  (fourierWidth k : ℝ) * √(Real.logb 2 (fourierWidth k))

def fieldInput [DecidableEq ι] (i : ι) : ι → F₄ := fun j => if i = j then 1 else 0

def WeightedWithin [DecidableEq ι] (A : Matrix κ ι F₄) (budget : Nat) : Prop :=
  ∃ n ≤ budget, ∃ wires,
    Program (WeightedGate F₄) (insert 0 (Set.range fieldInput)) n wires ∧
    ∀ i, A i ∈ wires

/-- The forward-transform lower-bound input from the finite Fourier theorem,
specialized to this field and group. The fixed factor √(log₂ 3) is absorbed
into the constant. -/
def FourierAdditiveLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
    WeightedWithin (fourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)

end Superlinear
