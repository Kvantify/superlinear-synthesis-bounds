module

public import Superlinear.QuantumLocalLayers

public section

namespace Superlinear.ExactQuantum

variable {ι : Type*} {library : ι → Gate} {n : ℕ}

/-- A charged gate with the pending local matrices on its input legs already absorbed. -/
structure PaidBlock (library : ι → Gate) (n : ℕ) (K : Type*) where
  placement : Placement library n
  matrix : Operator (library placement.symbol).arity K
  isPaid : 2 ≤ (library placement.symbol).arity

@[expose] noncomputable def paidMatrix {K : Type*} [CommSemiring K] :
    List (PaidBlock library n K) → Operator n K
  | [] => 1
  | g :: C => paidMatrix C * extend g.placement g.matrix

private theorem compress_from {K : Type*} [CommSemiring K]
    (table : ∀ s, Operator (library s).arity K) (C : Circuit library n)
    (starting : Fin n → Matrix Bool Bool K) :
    ∃ (phase : K) (terminal : Fin n → Matrix Bool Bool K) (blocks : List (PaidBlock library n K)),
      blocks.length = multiGateCount C ∧
      circuitMatrix table C * localProduct starting = phase • (localProduct terminal * paidMatrix blocks) := by
  induction C generalizing starting with
  | nil => exact ⟨1, starting, [], rfl, by simp [circuitMatrix, paidMatrix]⟩
  | cons g C ih =>
    let A := table g.symbol
    by_cases h0 : (library g.symbol).arity = 0
    · obtain ⟨p, L, blocks, hcount, hmatrix⟩ := ih starting
      let a := A (fun _ => false) (fun _ => false)
      refine ⟨a * p, L, blocks, ?_, ?_⟩
      · simpa [multiGateCount, List.countP_cons, h0] using hcount
      · calc
          _ = a • (circuitMatrix table C * localProduct starting) := by
            simp [circuitMatrix, extend_arity_zero g A h0, a, A]
          _ = _ := by rw [hmatrix, smul_smul]
    by_cases h1 : (library g.symbol).arity = 1
    · let start' := fun q => singleLayer g A h1 q * starting q
      obtain ⟨p, L, blocks, hcount, hmatrix⟩ := ih start'
      refine ⟨p, L, blocks, ?_, ?_⟩
      · simpa [multiGateCount, List.countP_cons, h1] using hcount
      · calc
          _ = circuitMatrix table C * localProduct start' := by
            rw [circuitMatrix, mul_assoc, extend_arity_one g A h1, ← localProduct_mul]
          _ = _ := hmatrix
    · have hpaid : 2 ≤ (library g.symbol).arity := by omega
      let start' := outsideLayer g starting
      let block : PaidBlock library n K := ⟨g, A * localProduct (fun i => starting (g.wires i)), hpaid⟩
      obtain ⟨p, L, blocks, hcount, hmatrix⟩ := ih start'
      refine ⟨p, L, block :: blocks, ?_, ?_⟩
      · simp [multiGateCount, hpaid, hcount]
      · calc
          _ = circuitMatrix table C * (localProduct start' * extend block.placement block.matrix) := by
            rw [circuitMatrix, mul_assoc, absorb_localProduct]
          _ = (circuitMatrix table C * localProduct start') * extend block.placement block.matrix := by
            rw [mul_assoc]
          _ = _ := by rw [hmatrix]; simp [paidMatrix, mul_assoc]

/-- The circuit has one bounded-arity table per multiqubit gate, a terminal local layer,
and a scalar for the zero-qubit gates. The identity holds over the coefficient ring. -/
theorem compress_circuit {K : Type*} [CommSemiring K]
    (table : ∀ s, Operator (library s).arity K) (C : Circuit library n) :
    ∃ (phase : K) (terminal : Fin n → Matrix Bool Bool K) (blocks : List (PaidBlock library n K)),
      blocks.length = multiGateCount C ∧
      circuitMatrix table C = phase • (localProduct terminal * paidMatrix blocks) := by
  obtain ⟨p, L, blocks, hcount, hmatrix⟩ := compress_from table C (fun _ => 1)
  exact ⟨p, L, blocks, hcount, by simpa [localProduct_one] using hmatrix⟩

end Superlinear.ExactQuantum
