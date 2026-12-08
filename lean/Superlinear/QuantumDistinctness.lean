import Superlinear.QuantumTensorCircuit
import Superlinear.QuantumActiveRegister
import Superlinear.QuantumDistinctCount
import Superlinear.QuantumStatement

namespace Superlinear.ExactQuantum
open Filter OAI.LinearAlgebra.MatrixExponent

theorem listDistinctnessVolumeBound_of_manyList
    (h : ∀ (F : Type) [Field F] [Finite F], ManyList (Realizes F)) : ListDistinctnessVolumeBound := by
  intro F _ _
  obtain ⟨σ, hσ, hs⟩ := h F
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hs] with w hw hbound
  intro m hm
  have hn : 1 ≤ listBits w := by change 0 < listBits w; unfold listBits; positivity
  simpa only [Nat.cast_one, one_mul] using (hbound 1 m le_rfl hn hm).le

private theorem wd_tree (w : ℕ) (a : Wire) : wd (tree w a) = 2^w * wd a := by
  induction w with
  | zero => simp [tree]
  | succ w ih => simp only [wd, ih, pow_succ]; ring

theorem wd_one_list (w : ℕ) : wd (lists w 1) = listBits w := by
  change wd (tree w (word (2*w))) + 0 = listBits w
  rw [Nat.add_zero, wd_tree, wd_word, listBits, Nat.mul_comm]

private theorem budget_linear (N n g g' r : ℕ) (hN : 1 ≤ N) (hn : n ≤ N + r*g + 1)
    (hg : g' ≤ g) :
    2*n + (n + 2*g') * tensorBudget r + 1 + N ≤
      ((2 + tensorBudget r) * (r + 4) + 1) * (N + g) := by
  let T := tensorBudget r
  change 2*n + (n + 2*g') * T + 1 + N ≤ ((2 + T) * (r + 4) + 1) * (N + g)
  have hlo : n + 2*g' + 1 ≤ (r + 4) * (N + g) := by
    have hg' := Nat.mul_le_mul_right r (show g ≤ N+g by omega)
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  calc
    _ = (2*n + 1) + (n + 2*g') * T + N := by omega
    _ ≤ (2 * (n + 2*g' + 1) + T * (n + 2*g' + 1)) + N := by
      have hs : (n+2*g') * T ≤ T * (n+2*g'+1) := by
        rw [Nat.mul_comm (n+2*g') T]
        exact Nat.mul_le_mul_left T (by omega)
      exact Nat.add_le_add_right (Nat.add_le_add (by omega) hs) N
    _ = (2 + T) * (n + 2*g' + 1) + N := by rw [Nat.add_mul]
    _ ≤ (2 + T) * ((r + 4) * (N + g)) + (N + g) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hlo) (by omega)
    _ = _ := by ring

/-- Exact element distinctness needs superlinear multiqubit-gate count for every
fixed finite library, with unrestricted zero-initialized ancillas. -/
theorem exact_distinctness_lower_bound {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : slots (lists w 1) ↪ Fin n)
        (out : Fin n), Decides C input out (bundleDistinct w) →
        quantumLowerBound w c σ (multiGateCount C) := by
  classical
  let _ := Fintype.ofFinite ι
  let r := Finset.univ.sup (fun s : ι => (library s).arity)
  have hr (s : ι) : (library s).arity ≤ r := Finset.le_sup (f := fun s : ι => (library s).arity) (Finset.mem_univ s)
  obtain ⟨J, hJ, hFinite, hspec⟩ := exact_acceptance_specializes library
  let _ : J.IsMaximal := hJ
  let F := coefficientRing library ⧸ J
  let _ : Field F := Ideal.Quotient.field J
  let _ : Finite F := hFinite
  obtain ⟨σ, hσ, hV⟩ := hvol F
  let B : ℕ := (2 + tensorBudget r) * (r + 4) + 1
  obtain ⟨c, hc, hbound⟩ := distinctness_absorb_linear_overhead (B := 3 * (B : ℝ)) hσ (by dsimp [B]; positivity)
  refine ⟨c, σ, hc, hσ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hV, hbound] with w hw hV hbound
  intro n C input out hC
  apply hbound (multiGateCount C)
  let a := lists w 1
  have hN : 1 ≤ wd a := by change 0 < wd (lists w 1); rw [wd_one_list]; unfold listBits; positivity
  obtain ⟨n', D, input', out', hn', hgate, hacc⟩ := prune_ancillas C input out r hr
  have hn' : n' ≤ wd a + r * multiGateCount C + 1 := by
    rw [← card_slots a]
    exact hn'
  let quotient := Ideal.Quotient.mk J
  let table (conj : Bool) (s : ι) : Operator (library s).arity F :=
    (coefficientTable library conj s).map quotient
  obtain ⟨m, hm, hnet⟩ := doubled_circuit_net input' D out' r hr (table false) (table true)
  have heq : (fun x : Val a => fun (_ : Unit) => doubledSum (circuitMatrix (table false) D)
      (circuitMatrix (table true) D) out' (prepare0 input' (bits a x))) =
      fun x _ => distinctPower F w 1 x := by
    funext x y
    simp only [table, ← map_circuitMatrix, ← map_doubledSum]
    change Ideal.Quotient.mk J (coefficientSum library D out' (prepare0 input' (bits a x))) = _
    let b := decide (bundleDistinct w (bits a x))
    have hb : acceptance D out' (prepare0 input' (bits a x)) = if b then 1 else 0 := by
      rw [← hacc]
      have h := hC (bits a x)
      by_cases hx : bundleDistinct w (bits a x) <;> simpa [b, hx] using h
    rw [hspec D out' _ b hb]
    have hpred : bundleDistinct w (bits a x) ↔ (flatten w x.1).Nodup := by
      rw [bundleDistinct, Equiv.symm_apply_apply]
    by_cases hx : (flatten w x.1).Nodup <;>
      simp [b, distinctPower, hpred, hx]
  have hreal : Realizes F w 1 (m + listBits w) := ⟨m, heq ▸ hnet, by simp⟩
  have hb : m + listBits w ≤ B * (distinctnessBits w + multiGateCount C) := by
    have hb := budget_linear (wd a) n' (multiGateCount C) (multiGateCount D) r hN hn' hgate
    rw [wd_one_list] at hb
    exact (Nat.add_le_add_right hm _).trans hb
  have hb' : (m + listBits w : ℝ) ≤ (B : ℝ) * (distinctnessBits w + (multiGateCount C : ℝ)) := by
    exact_mod_cast hb
  calc
    _ ≤ 3 * ((m + listBits w : ℕ) : ℝ) := hV _ hreal
    _ ≤ _ := by simpa only [Nat.cast_add, mul_assoc] using
      mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 3)

theorem flatten_length {a : Wire} (w : ℕ) (x : Val (tree w a)) : (flatten w x).length = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [flatten, List.length_append, ih, pow_succ]; omega

/-- Exact binary counting of distinct words has the same charged-gate lower bound. -/
theorem exact_distinct_count_lower_bound {ι : Type*} [Finite ι] (library : ι → Gate)
    (hvol : ListDistinctnessVolumeBound) : ∃ c σ : ℝ, 0 < c ∧ 0 < σ ∧
      ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (C : Circuit library n) (input : slots (lists w 1) ↪ Fin n)
        (out : Fin (w + 1) ↪ Fin n),
        (∀ x, registerProbability C (prepare0 input x) out (bundleCountBits w x) = 1) →
        quantumLowerBound w c σ (multiGateCount C) := by
  obtain ⟨c, σ, hc, hσ, h⟩ := exact_distinctness_lower_bound library hvol
  refine ⟨c, σ, hc, hσ, ?_⟩
  filter_upwards [h] with w hw
  intro n C input out he
  apply hw n C input (out (Fin.last w))
  have hr := decides_register_bit C input out (bundleCountBits w) (Fin.last w) he
  have hb (x : slots (lists w 1) → Bool) : bundleCountBits w x (Fin.last w) = true ↔ bundleDistinct w x :=
    dedup_length_highBit (flatten_length w _)
  intro x
  have hr' := hr x
  by_cases hx : bundleDistinct w x
  · rw [ite_eq_left ((hb x).mpr hx)] at hr'
    rwa [ite_eq_left hx]
  · rw [ite_eq_right (mt (hb x).mp hx)] at hr'
    rwa [ite_eq_right hx]

end Superlinear.ExactQuantum
