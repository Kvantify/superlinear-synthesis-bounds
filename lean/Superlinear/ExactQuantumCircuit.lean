module

public import Superlinear.FiniteSpecialization
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Fintype.Sigma

public section

namespace Superlinear.ExactQuantum

abbrev Basis (n : ℕ) := Fin n → Bool
abbrev Operator (n : ℕ) (K : Type*) := Matrix (Basis n) (Basis n) K

/-- A gate carries its local unitary matrix, with rows indexed by basis outputs. -/
structure Gate where
  arity : ℕ
  matrix : Operator arity ℂ
  unitary_matrix : matrix ∈ unitary (Operator arity ℂ)

/-- The embedding specifies the ordered tuple of distinct qubits on which a library gate acts. -/
structure Placement {ι : Type*} (library : ι → Gate) (n : ℕ) where
  symbol : ι
  wires : Fin (library symbol).arity ↪ Fin n

/-- The list is ordered from the first gate to the last. -/
abbrev Circuit {ι : Type*} (library : ι → Gate) (n : ℕ) := List (Placement library n)

@[expose] def multiGateCount {ι : Type*} {library : ι → Gate} {n : ℕ} (C : Circuit library n) : ℕ :=
  C.countP (fun g => decide (2 ≤ (library g.symbol).arity))

/-- A local matrix acts as the identity on the qubits outside its placement. -/
@[expose] noncomputable def extend {ι : Type*} {library : ι → Gate} {n : ℕ} {K : Type*} [Zero K]
    (g : Placement library n) (A : Operator (library g.symbol).arity K) : Operator n K := by
  classical
  exact Matrix.of fun y x =>
    if ∀ q : Fin n, q ∉ Set.range g.wires → y q = x q then A (y ∘ g.wires) (x ∘ g.wires) else 0

/-- A circuit over any coefficient ring, assigning a table to each library symbol. -/
@[expose] noncomputable def circuitMatrix {ι : Type*} {library : ι → Gate} {n : ℕ}
    {K : Type*} [Semiring K] (table : ∀ s, Operator (library s).arity K) :
    Circuit library n → Operator n K
  | [] => 1
  | g :: C => circuitMatrix table C * extend g (table g.symbol)

theorem circuitMatrix_append {ι : Type*} {library : ι → Gate} {n : ℕ}
    {K : Type*} [Semiring K] (table : ∀ s, Operator (library s).arity K)
    (C D : Circuit library n) : circuitMatrix table (C ++ D) = circuitMatrix table D * circuitMatrix table C := by
  induction C with
  | nil => simp [circuitMatrix]
  | cons g C ih => simp only [List.cons_append, circuitMatrix, ih, mul_assoc]

theorem multiGateCount_append {ι : Type*} {library : ι → Gate} {n : ℕ}
    (C D : Circuit library n) : multiGateCount (C ++ D) = multiGateCount C + multiGateCount D :=
  List.countP_append

/-- Prepare the supplied bits at their input locations and zero on every other qubit. -/
@[expose] noncomputable def prepare0 {i : Type*} {n : ℕ} (input : i ↪ Fin n) (x : i → Bool) :
    Basis n := by
  classical
  exact fun q => if h : q ∈ Set.range input then x (Classical.choose h) else false

@[simp] theorem prepare0_on {i : Type*} {n : ℕ} (input : i ↪ Fin n) (x : i → Bool) (q : i) :
    prepare0 input x (input q) = x q := by
  classical
  have h : input q ∈ Set.range input := ⟨q, rfl⟩
  simp only [prepare0, dite_eq_left h]
  exact congrArg x (input.injective (Classical.choose_spec h))

@[simp] theorem prepare0_off {i : Type*} {n : ℕ} (input : i ↪ Fin n) (x : i → Bool) (q : Fin n)
    (hq : q ∉ Set.range input) : prepare0 input x q = false := by
  simp only [prepare0, dite_eq_right hq]

/-- Coefficient-ring version of the doubled circuit: retain the accepting outputs and
join the output bits of the two circuit copies. -/
@[expose] noncomputable def doubledSum {K : Type*} [Semiring K] {n : ℕ}
    (A B : Operator n K) (out : Fin n) (x : Basis n) : K :=
  ∑ y : Basis n, if y out then A y x * B y x else 0

/-- The Born probability of the designated output qubit being one. -/
@[expose] noncomputable def acceptance {ι : Type*} {library : ι → Gate} {n : ℕ}
    (C : Circuit library n) (out : Fin n) (x : Basis n) : ℝ :=
  ∑ y : Basis n, if y out then Complex.normSq (circuitMatrix (fun s => (library s).matrix) C y x) else 0

private theorem map_extend {ι : Type*} {library : ι → Gate} {n : ℕ} {K L : Type*}
    [Semiring K] [Semiring L] (f : K →+* L) (g : Placement library n)
    (A : Operator (library g.symbol).arity K) :
    (extend g A).map f = extend g (A.map f) := by
  classical
  ext y x
  simp [extend, apply_ite f]

theorem map_circuitMatrix {ι : Type*} {library : ι → Gate} {n : ℕ} {K L : Type*}
    [Semiring K] [Semiring L] (f : K →+* L) (table : ∀ s, Operator (library s).arity K)
    (C : Circuit library n) :
    (circuitMatrix table C).map f = circuitMatrix (fun s => (table s).map f) C := by
  induction C with
  | nil => exact Matrix.map_one f (map_zero f) (map_one f)
  | cons g C ih => simp only [circuitMatrix, Matrix.map_mul, ih, map_extend]

theorem map_doubledSum {K L : Type*} [Semiring K] [Semiring L] {n : ℕ}
    (f : K →+* L) (A B : Operator n K) (out : Fin n) (x : Basis n) :
    f (doubledSum A B out x) = doubledSum (A.map f) (B.map f) out x := by
  classical
  simp [doubledSum, map_sum, apply_ite f, Matrix.map_apply]

theorem acceptance_eq_doubledSum {ι : Type*} {library : ι → Gate} {n : ℕ}
    (C : Circuit library n) (out : Fin n) (x : Basis n) :
    (acceptance C out x : ℂ) = doubledSum (circuitMatrix (fun s => (library s).matrix) C)
      (circuitMatrix (fun s => ((library s).matrix).map (starRingEnd ℂ)) C) out x := by
  rw [← map_circuitMatrix]
  simp only [acceptance, doubledSum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro y _
  cases hy : y out with
  | false => simp
  | true => simpa only [hy, ite_true, Matrix.map_apply] using
      (Complex.mul_conj (circuitMatrix (fun s => (library s).matrix) C y x)).symm

section Coefficients

variable {ι : Type*} (library : ι → Gate)

private def entry (s : ι) (conjugate : Bool) (y x : Basis (library s).arity) : ℂ :=
  if conjugate then star ((library s).matrix y x) else (library s).matrix y x

private def entryGenerators : Set ℂ :=
  Set.range fun c : Σ s : ι, Bool × Basis (library s).arity × Basis (library s).arity =>
    entry library c.1 c.2.1 c.2.2.1 c.2.2.2

/-- Gate entries and their conjugates generate a single integer algebra, independent of the circuit. -/
def coefficientRing : Subalgebra ℤ ℂ := Algebra.adjoin ℤ (entryGenerators library)

noncomputable def coefficientTable (conjugate : Bool) (s : ι) :
    Operator (library s).arity (coefficientRing library) :=
  Matrix.of fun y x => ⟨entry library s conjugate y x,
    Algebra.subset_adjoin ⟨⟨s, conjugate, y, x⟩, rfl⟩⟩

instance [Finite ι] : Algebra.FiniteType ℤ (coefficientRing library) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

theorem coefficientTable_map (conjugate : Bool) (s : ι) :
    (coefficientTable library conjugate s).map (coefficientRing library).val =
      if conjugate then (library s).matrix.map (starRingEnd ℂ) else (library s).matrix := by
  ext y x
  cases conjugate <;> rfl

/-- The same sum giving the Born probability, with coefficients in the library's algebra. -/
@[expose] noncomputable def coefficientSum {n : ℕ} (C : Circuit library n) (out : Fin n) (x : Basis n) :
    coefficientRing library := doubledSum (circuitMatrix (coefficientTable library false) C)
      (circuitMatrix (coefficientTable library true) C) out x

theorem coefficientSum_coe {n : ℕ} (C : Circuit library n) (out : Fin n) (x : Basis n) :
    ((coefficientSum library C out x : coefficientRing library) : ℂ) = (acceptance C out x : ℂ) := by
  change (coefficientRing library).val.toRingHom (coefficientSum library C out x) = _
  rw [coefficientSum, map_doubledSum, map_circuitMatrix, map_circuitMatrix, acceptance_eq_doubledSum]
  rfl

/-- A fixed finite residue field preserves every exact Boolean acceptance value. -/
theorem exact_acceptance_specializes [Finite ι] :
    ∃ J : Ideal (coefficientRing library), J.IsMaximal ∧ Finite (coefficientRing library ⧸ J) ∧
      ∀ {n : ℕ} (C : Circuit library n) (out : Fin n) (x : Basis n) (b : Bool),
        acceptance C out x = (if b then 1 else 0) →
        Ideal.Quotient.mk J (coefficientSum library C out x) = (if b then 1 else 0) := by
  obtain ⟨J, hJ, hfin⟩ := finite_specialization (coefficientRing library)
  refine ⟨J, hJ, hfin, fun C out x b h => ?_⟩
  have heq : coefficientSum library C out x = (if b then 1 else 0) := by
    apply Subtype.ext
    rw [coefficientSum_coe, h]
    cases b <;> rfl
  rw [heq]
  cases b <;> simp

end Coefficients

end Superlinear.ExactQuantum
