import Superlinear.QuantumRegisterMeasurement
import Superlinear.QuantumDistinctnessScale
import OAI.LinearAlgebra.MatrixExponent.Diagram.Permute
import OAI.LinearAlgebra.MatrixExponent.CompareExchange
import Mathlib.Data.List.Dedup
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Superlinear.ExactQuantum
open Filter OAI.LinearAlgebra.MatrixExponent

/-- The one-list consequence of the cited volume lower bound, in the upstream model. -/
def ListDistinctnessVolumeBound : Prop :=
  ∀ (F : Type) [Field F] [Finite F], ∃ σ : ℝ, 0 < σ ∧
    ∀ᶠ w : ℕ in atTop, ∀ m : ℕ, Realizes F w 1 m → (listBits w : ℝ) * (w : ℝ)^σ ≤ 3*m

/-- Element distinctness on the flattened record list, with the input port order
of the upstream tensor-network statement. -/
def bundleDistinct (w : ℕ) (x : slots (lists w 1) → Bool) : Prop :=
  (flatten w ((bits (lists w 1)).symm x).1).Nodup

/-- The little-endian binary representation of the number of distinct input records. -/
noncomputable def bundleCountBits (w : ℕ) (x : slots (lists w 1) → Bool) (i : Fin (w + 1)) : Bool :=
  (flatten w ((bits (lists w 1)).symm x).1).dedup.length.testBit i

def quantumLowerBound (w : ℕ) (c σ : ℝ) (g : ℕ) : Prop :=
  c * distinctnessBits w * (Real.logb 2 (distinctnessBits w))^σ ≤ (g : ℝ)

def bundleWords (w : ℕ) (x : slots (lists w 1) → Bool) : List (Val (word (2*w))) :=
  flatten w ((bits (lists w 1)).symm x).1

/-- Read an exact sorted permutation of the input words in unsigned (most-significant-bit first) order. -/
def Sorts {ι : Type*} {library : ι → Gate} {n : ℕ} (w : ℕ) (C : Circuit library n)
    (input out : slots (lists w 1) ↪ Fin n) : Prop :=
  ∀ x, ∃ y, (bundleWords w y).Perm (bundleWords w x) ∧ (bundleWords w y).Pairwise (· ≤ ·) ∧
    registerProbability C (prepare0 input x) out y = 1

abbrev LabelPorts (w : ℕ) := Option (slots (word (2*w)))
abbrev EdgePorts (w : ℕ) := Fin (2^w) × Bool × Bool × LabelPorts w
abbrev VertexLabel (w : ℕ) := LabelPorts w → Bool

def graphBits (w : ℕ) : ℕ := 4 * (2^w) * (2*w+1)

/-- Read both labels of each listed unordered edge. Absent labels are isolated. -/
def graphOfInputs (w : ℕ) (x : EdgePorts w → Bool) : SimpleGraph (VertexLabel w) :=
  SimpleGraph.fromEdgeSet (Set.range fun k : Fin (2^w) × Bool =>
    s((fun p => x (k.1,k.2,false,p)), (fun p => x (k.1,k.2,true,p))))

/-- The promise concerns bipartite graphs that are trees on the occurring labels
or contain a cycle of length four. -/
def TreeOrFourCycle {α : Type*} (G : SimpleGraph α) : Prop :=
  G.IsBipartite ∧ ((G.induce G.support).IsTree ∨ ∃ (v : α) (p : G.Walk v v), p.IsCycle ∧ p.length = 4)

def graphLowerBound (w : ℕ) (c σ : ℝ) (g : ℕ) : Prop :=
  c * graphBits w * (Real.logb 2 (graphBits w))^σ ≤ (g : ℝ)

def cnotCount {ι : Type*} [DecidableEq ι] {library : ι → Gate} {n : ℕ} (C : Circuit library n) (cnot : ι) : ℕ :=
  C.countP (fun g => decide (g.symbol = cnot))

/-- On every basis column the oracle preserves the record register and XORs the
distinctness bit into its target. The remaining qubits need not be measured. -/
def ImplementsDistinctOracle {ι : Type*} {library : ι → Gate} {n : ℕ} (w : ℕ)
    (C : Circuit library n) (input : (slots (lists w 1) ⊕ Unit) ↪ Fin n) : Prop :=
  ∀ x : slots (lists w 1) → Bool, ∀ b : Bool, ∀ y : Basis n,
    circuitMatrix (fun t => (library t).matrix) C y (prepare0 input (Sum.elim x (fun _ => b))) ≠ 0 →
    (fun p => y (input (.inl p))) = x ∧
      y (input (.inr ())) = Bool.xor b (@decide (bundleDistinct w x) (Classical.propDecidable _))

end Superlinear.ExactQuantum
