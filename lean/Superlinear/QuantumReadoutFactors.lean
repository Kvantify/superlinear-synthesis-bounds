module

public import Superlinear.QuantumGateCompression
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Superlinear.ExactQuantum

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- The two copies' outputs are summed together on each qubit. At the designated
output only the accepting value is retained. -/
@[expose] def terminalWeight (L M : Fin n → Matrix Bool Bool K) (out q : Fin n) (x y : Bool) : K :=
  if q = out then L q true x * M q true y else ∑ b, L q b x * M q b y

theorem terminalFactor (L M : Fin n → Matrix Bool Bool K) (out : Fin n) (x y : Basis n) :
    (∑ z : Basis n, if z out then localProduct L z x * localProduct M z y else 0) =
      ∏ q, terminalWeight L M out q (x q) (y q) := by
  classical
  let f (q : Fin n) (b : Bool) : K :=
    if q = out ∧ b = false then 0 else L q b (x q) * M q b (y q)
  have hf (q : Fin n) : (∑ b, f q b) = terminalWeight L M out q (x q) (y q) := by
    by_cases h : q = out
    · simp [f, terminalWeight, h]
    · simp [f, terminalWeight, h]
  simp_rw [← hf]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  cases hz : z out with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ out) (by simp [f, hz])
  | true =>
    simp only [ite_true, localProduct, Matrix.of_apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    by_cases hq : q = out <;> simp [f, hq, hz]

private def acceptingProjector (out : Fin n) : Operator n K :=
  Matrix.diagonal (fun y : Basis n => if y out then 1 else 0)

private theorem transpose_projector_mul (A B : Operator n K) (out : Fin n) (u v : Basis n) :
    (B.transpose * (acceptingProjector out * A) : Operator n K) v u =
      ∑ y : Basis n, if y out then A y u * B y v else 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [acceptingProjector, Matrix.diagonal_mul]
  cases y out <;> simp [mul_comm]

/-- Pull the Born readout through the terminal local layers, leaving only
independent two-bit tables at the ends of the paid-gate wires. -/
theorem doubledSum_terminal (L M : Fin n → Matrix Bool Bool K) (A B : Operator n K)
    (out : Fin n) (x : Basis n) :
    doubledSum (localProduct L * A) (localProduct M * B) out x =
      ∑ u : Basis n, ∑ v : Basis n, (∏ q, terminalWeight L M out q (u q) (v q)) * A u x * B v x := by
  have he := transpose_projector_mul (localProduct L * A) (localProduct M * B) out x x
  rw [doubledSum, ← he, Matrix.transpose_mul]
  simp only [← mul_assoc]
  let T : Operator n K := Matrix.of (fun v u => ∏ q, terminalWeight L M out q (u q) (v q))
  have hbase : (localProduct M).transpose * acceptingProjector out * localProduct L = T := by
    ext v u
    rw [mul_assoc, transpose_projector_mul, terminalFactor]
    rfl
  have hmat : (B.transpose * (localProduct M).transpose * acceptingProjector out *
      localProduct L * A) =
      B.transpose * ((localProduct M).transpose * acceptingProjector out * localProduct L) * A := by
    simp only [mul_assoc]
  rw [hmat, hbase, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Matrix.transpose_apply, T, Matrix.of_apply]
  ac_rfl

end Superlinear.ExactQuantum
