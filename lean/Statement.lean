module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Lattice.Nat

/-! Circuit models for the additive and CNOT comparisons. -/

@[expose] public section

namespace Superlinear

abbrev F₂ := ZMod 2
abbrev Form (ι : Type*) := ι → F₂

def input [DecidableEq ι] (i : ι) : Form ι := fun j => if i = j then 1 else 0

/-- An append-only straight-line program. Each step retains every previously
available value and adds one value obtained from two available operands. -/
inductive Program {V : Type*} (gate : V → V → V → Prop) (inputs : Set V) :
    Nat → Set V → Prop
  | start : Program gate inputs 0 inputs
  | step {n wires a b c} : Program gate inputs n wires →
      a ∈ wires → b ∈ wires → gate a b c → Program gate inputs (n + 1) (insert c wires)

def AddGate [Add V] (a b c : V) : Prop := c = a + b

def WeightedGate (K : Type*) [Mul K] [Add K] (a b c : ι → K) : Prop :=
  ∃ x y : K, c = x • a + y • b

/-- The budget includes XOR gates only. Zero, input wires and arbitrary fan-out are free. -/
def XORWithin [DecidableEq ι] (A : Matrix κ ι F₂) (budget : Nat) : Prop :=
  ∃ n ≤ budget, ∃ wires, Program AddGate (insert 0 (Set.range (input (ι := ι)))) n wires ∧
    ∀ i, A i ∈ wires

/-- The XOR model whose free wires are just the inputs. -/
def XORWithinWithoutZero [DecidableEq ι] (A : Matrix κ ι F₂) (budget : Nat) : Prop :=
  ∃ n ≤ budget, ∃ wires, Program AddGate (Set.range (input (ι := ι))) n wires ∧
    ∀ i, A i ∈ wires

structure CX (ι : Type*) where
  control : ι
  target : ι
  distinct : control ≠ target

def CX.apply [DecidableEq ι] [Add V] (g : CX ι) (x : ι → V) : ι → V :=
  fun i => if i = g.target then x i + x g.control else x i

def linearRows [DecidableEq ι] (gs : List (CX ι)) : Matrix ι ι F₂ :=
  gs.foldl (fun rows g => Matrix.of (g.apply rows)) (Matrix.of input)

def LinearWithin [DecidableEq ι] (A : Matrix ι ι F₂) (budget : Nat) : Prop :=
  ∃ gs : List (CX ι), gs.length ≤ budget ∧ linearRows gs = A

/-- Pauli labels in X, Z order, with phases suppressed. -/
@[ext] structure Labels (ι V : Type*) where
  x : ι → V
  z : ι → V

/-- The local matrix has determinant one over the binary field. This is the
phase-free local Clifford model used in CliffordPermutations.Tableau. -/
inductive CliffordGate (ι : Type*) where
  | local (i : ι) (m : Matrix (Fin 2) (Fin 2) F₂) (invertible : m.det = 1)
  | cnot (g : CX ι)

def CliffordGate.cost : CliffordGate ι → Nat
  | .local .. => 0
  | .cnot _ => 1

def CliffordGate.apply [DecidableEq ι] [Add V] [SMul F₂ V] :
    CliffordGate ι → Labels ι V → Labels ι V
  | .local i m _, a =>
    ⟨fun j => if j = i then m 0 0 • a.x j + m 0 1 • a.z j else a.x j,
     fun j => if j = i then m 1 0 • a.x j + m 1 1 • a.z j else a.z j⟩
  | .cnot g, a =>
    ⟨g.apply a.x,
     fun j => if j = g.control then a.z j + a.z g.target else a.z j⟩

def cnotCost (gs : List (CliffordGate ι)) : Nat := (gs.map CliffordGate.cost).sum

abbrev Tableau (ι : Type*) := Labels ι (Form (ι × Fin 2))

def identity [DecidableEq ι] : Tableau ι :=
  ⟨fun i => input (i, 0), fun i => input (i, 1)⟩

def cliffordRows [DecidableEq ι] (gs : List (CliffordGate ι)) : Tableau ι :=
  gs.foldl (fun a g => g.apply a) identity

/-- The tableau of the classical reversible permutation has diagonal blocks
A and its inverse transpose. The equation below characterizes that transpose
using its pairing with A. -/
def BasisTableau [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂) (a : Tableau ι) : Prop :=
  (∀ i j, a.x i (j, 0) = A i j) ∧
  (∀ i j, a.x i (j, 1) = 0) ∧
  (∀ i j, a.z i (j, 0) = 0) ∧
  ((Matrix.of fun i j => a.z i (j, 1)).transpose * A = 1)

def CliffordWithin [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂) (budget : Nat) : Prop :=
  ∃ gs : List (CliffordGate ι), cnotCost gs ≤ budget ∧ BasisTableau A (cliffordRows gs)

/-- Minimum XOR gate count. The synthesis comparisons use this only for realizable matrices. -/
noncomputable def xorCost [DecidableEq ι] (A : Matrix κ ι F₂) : Nat :=
  sInf {g | XORWithin A g}

/-- Minimum CNOT count in a CNOT-only circuit. -/
noncomputable def linearCost [DecidableEq ι] (A : Matrix ι ι F₂) : Nat :=
  sInf {g | LinearWithin A g}

/-- Minimum paid CNOT count with free single-qubit Clifford gates. -/
noncomputable def cliffordCost [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F₂) : Nat :=
  sInf {g | CliffordWithin A g}

end Superlinear
