import Superlinear.QuantumAcyclicity
import Superlinear.QuantumConsequences

namespace Superlinear.QuantumHeadline
open Filter ExactQuantum OAI.LinearAlgebra.MatrixExponent

theorem exact_distinctness {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : slots (lists w 1) ↪ Fin n)
        (out : Fin n), Decides C input out (bundleDistinct w) →
        quantumLowerBound w c σ (multiGateCount C) :=
  exact_distinctness_lower_bound library hvol

theorem exact_distinct_count {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : slots (lists w 1) ↪ Fin n)
        (out : Fin (w + 1) ↪ Fin n),
        (∀ x, registerProbability C (prepare0 input x) out (bundleCountBits w x) = 1) →
        quantumLowerBound w c σ (multiGateCount C) :=
  exact_distinct_count_lower_bound library hvol

theorem exact_sorting {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input out : slots (lists w 1) ↪ Fin n),
        Sorts w C input out → quantumLowerBound w c σ (multiGateCount C) :=
  exact_sorting_lower_bound library hvol

theorem exact_acyclicity {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : EdgePorts w ↪ Fin n) (out : Fin n),
        (∀ x, TreeOrFourCycle (graphOfInputs w x) → acceptance C out (prepare0 input x) =
          @ite ℝ ((graphOfInputs w x).IsAcyclic) (Classical.propDecidable _) 1 0) →
        graphLowerBound w c σ (multiGateCount C) :=
  exact_acyclicity_lower_bound library hvol

theorem exact_distinctness_cnot {ι : Type*} [Finite ι] [DecidableEq ι] (library : ι → Gate)
    (cnot : ι) (h : ∀ s, 2 ≤ (library s).arity ↔ s = cnot)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : slots (lists w 1) ↪ Fin n)
        (out : Fin n), Decides C input out (bundleDistinct w) → quantumLowerBound w c σ (cnotCount C cnot) :=
  exact_distinctness_cnot_lower_bound library cnot h hvol

theorem exact_sorting_cnot {ι : Type*} [Finite ι] [DecidableEq ι] (library : ι → Gate)
    (cnot : ι) (h : ∀ s, 2 ≤ (library s).arity ↔ s = cnot)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input out : slots (lists w 1) ↪ Fin n),
        Sorts w C input out → quantumLowerBound w c σ (cnotCount C cnot) :=
  exact_sorting_cnot_lower_bound library cnot h hvol

theorem coherent_distinctness {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : (slots (lists w 1) ⊕ Unit) ↪ Fin n),
        ImplementsDistinctOracle w C input → quantumLowerBound w c σ (multiGateCount C) :=
  coherent_distinctness_lower_bound library hvol

end Superlinear.QuantumHeadline
