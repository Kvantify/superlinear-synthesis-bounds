module

public import Superlinear.FourierStatement
public import Superlinear.Linear
import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

public section

namespace Superlinear

theorem ternary_card (k : Nat) : Fintype.card (TernaryCube k) = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (ZMod 3 × TernaryCube k) = _
    rw [Fintype.card_prod, ZMod.card, ih, pow_succ, Nat.mul_comm]

theorem binary_fourier_card (k : Nat) :
    Fintype.card (TernaryCube k × Fin 2) = fourierWidth k := by
  simp [fourierWidth, ternary_card, Nat.mul_comm]

theorem omega₄_primitive : IsPrimitiveRoot omega₄ 3 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply QuadraticAlgebra.ext <;> decide
  · intro h
    have := congrArg QuadraticAlgebra.im h
    change (1 : F₂) = 0 at this
    exact one_ne_zero this

theorem ternary_order_in_field (k : Nat) : (Fintype.card (TernaryCube k) : F₄) = 1 := by
  rw [ternary_card, Nat.cast_pow]
  have h : ((3 : Nat) : F₄) = 1 := by apply QuadraticAlgebra.ext <;> decide
  rw [h, one_pow]

theorem fourier_entry (k : Nat) (u v : TernaryCube k) :
    fourier k u v = omega₄ ^ (ternaryDot k u v).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,u⟩ := u
    obtain ⟨b,v⟩ := v
    change omega₄ ^ (a*b).val * fourier k u v =
      omega₄ ^ (a*b + ternaryDot k u v).val
    rw [ih]
    generalize a*b = x
    generalize ternaryDot k u v = y
    fin_cases x <;> fin_cases y <;> apply QuadraticAlgebra.ext <;> decide

private abbrev KInputs (ι : Type*) [DecidableEq ι] : Set (ι → F₄) :=
  insert 0 (Set.range fieldInput)

private def extendForm (f : Form (ι × Fin 2)) : ι → F₄ :=
  fun i => algebraMap F₂ F₄ (f (i, 0))

private theorem extend_input [DecidableEq ι] (a : Form (ι × Fin 2))
    (ha : a ∈ insert 0 (Set.range input)) : extendForm a ∈ KInputs ι := by
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨⟨j, b⟩, rfl⟩
  · have eq : extendForm (0 : Form (ι × Fin 2)) = 0 := by
      funext i
      simp [extendForm]
    rw [eq]
    exact Set.mem_insert _ _
  · by_cases hb : b = 0
    · have eq : extendForm (input (j,b)) = fieldInput j := by
        funext i
        simp [extendForm, input, fieldInput, hb, Prod.mk.injEq, apply_ite]
      rw [eq]
      exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
    · have eq : extendForm (input (j,b)) = 0 := by
        funext i
        simp [extendForm, input, hb, Prod.mk.injEq]
      rw [eq]
      exact Set.mem_insert _ _

private theorem extend_gate (a b c : Form (ι × Fin 2)) (h : AddGate a b c) :
    WeightedGate F₄ (extendForm a) (extendForm b) (extendForm c) := by
  change c = a + b at h
  subst c
  refine ⟨1, 1, ?_⟩
  funext i
  simp [extendForm]

private theorem combine_readouts [DecidableEq ι] (ls : Finset κ)
    (a b : κ → ι → F₄) {n : Nat} {wires : Set (ι → F₄)}
    (p : Program (WeightedGate F₄) (KInputs ι) n wires)
    (ha : ∀ i, a i ∈ wires) (hb : ∀ i, b i ∈ wires) :
    ∃ out, Program (WeightedGate F₄) (KInputs ι) (n + ls.card) out ∧
      wires ⊆ out ∧ ∀ i ∈ ls, a i + omega₄ • b i ∈ out := by
  classical
  induction ls using Finset.induction_on generalizing n wires with
  | empty => exact ⟨wires, by simpa using p, Set.Subset.rfl, by simp⟩
  | @insert i ls hi ih =>
    let w := a i + omega₄ • b i
    have next : Program (WeightedGate F₄) (KInputs ι) (n + 1) (insert w wires) :=
      p.step (ha i) (hb i) ⟨1, omega₄, by simp [w]⟩
    obtain ⟨out, more, keeps, values⟩ :=
      ih next (fun j => Program.mem_step (ha j)) (fun j => Program.mem_step (hb j))
    refine ⟨out, ?_, fun _ hx => keeps (Program.mem_step hx), fun j hj => ?_⟩
    · simpa [Finset.card_insert_of_notMem hi, Nat.add_assoc, Nat.add_comm 1] using more
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact keeps (Set.mem_insert _ _)
      · exact values j hj

theorem scalar_extension [Fintype κ] [DecidableEq ι] {A : Matrix κ ι F₄} {s : Nat}
    (h : XORWithin (binaryMatrix A) s) :
    WeightedWithin A (s + Fintype.card κ) := by
  obtain ⟨n, hn, wires, p, hw⟩ := h
  obtain ⟨out, q, hq⟩ := Program.map extendForm extend_input extend_gate p
  let a := fun i => extendForm (binaryMatrix A (i, 0))
  let b := fun i => extendForm (binaryMatrix A (i, 1))
  obtain ⟨final, r, _, hr⟩ := combine_readouts Finset.univ a b q
    (fun i => hq _ (hw (i, 0))) (fun i => hq _ (hw (i, 1)))
  refine ⟨_, Nat.add_le_add_right hn _, final, r, fun i => ?_⟩
  have eq : a i + omega₄ • b i = A i := by
    funext j
    change algebraMap F₂ F₄ (coord (A i j * basis₄ 0) 0) +
      omega₄ * algebraMap F₂ F₄ (coord (A i j * basis₄ 0) 1) = A i j
    simp [coord, basis₄]
    simpa only [Algebra.smul_def, mul_one, mul_comm omega₄] using
      QuadraticAlgebra.re_smul_add_im_smul (A i j)
  rw [← eq]
  exact hr i (Finset.mem_univ _)

open Matrix
open scoped Kronecker

private def kernel (u v : ZMod 3) : F₄ := omega₄ ^ (u * v).val

private def conjugateFourier : (k : Nat) → Matrix (TernaryCube k) (TernaryCube k) F₄
  | 0 => Matrix.of fun _ _ => 1
  | k + 1 => Matrix.of fun (u, us) (v, vs) =>
      kernel (-u) v * conjugateFourier k us vs

private theorem kernel_orthogonal :
    (Matrix.of kernel : Matrix (ZMod 3) (ZMod 3) F₄) * (Matrix.of fun u v => kernel (-u) v) = 1 := by
  apply Matrix.ext
  intro u v
  apply QuadraticAlgebra.ext <;>
    fin_cases u <;> fin_cases v <;> decide

private theorem fourier_mul_conjugate (k : Nat) :
    fourier k * conjugateFourier k = 1 := by
  induction k with
  | zero =>
    have h : fourier 0 = 1 ∧ conjugateFourier 0 = 1 := by
      constructor <;> ext ⟨⟩ ⟨⟩ <;> rfl
    rw [h.1, h.2, one_mul]
  | succ k ih =>
    change (Matrix.of kernel ⊗ₖ fourier k) *
      (Matrix.of (fun u v => kernel (-u) v) ⊗ₖ conjugateFourier k) = 1
    rw [← Matrix.mul_kronecker_mul, kernel_orthogonal, ih, Matrix.one_kronecker_one]

/-- Distinct frequencies give distinct rows. -/
theorem fourier_rows_injective (k : Nat) :
    Function.Injective (fourier k : TernaryCube k → TernaryCube k → F₄) := by
  intro u v h
  have inv := fourier_mul_conjugate k
  have rows : (fourier k * conjugateFourier k) u u =
      (fourier k * conjugateFourier k) v u := by
    simp only [Matrix.mul_apply, congrFun h]
  rw [inv, Matrix.one_apply_eq, Matrix.one_apply] at rows
  by_contra ne
  simp [Ne.symm ne] at rows

private theorem coord_sum {V : Type*} (s : Finset V) (x : V → F₄) (i : Fin 2) :
    coord (∑ j ∈ s, x j) i = ∑ j ∈ s, coord (x j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coord]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    by_cases h : i = 0 <;> simp [coord, h]

private theorem coord_mul (x y : F₄) (i : Fin 2) :
    coord (x * y) i = ∑ b : Fin 2, coord (x * basis₄ b) i * coord y b := by
  have eq := QuadraticAlgebra.re_smul_add_im_smul y
  conv_lhs => rw [← eq]
  simp only [Fin.sum_univ_two]
  by_cases h : i = 0 <;>
    simp [coord, basis₄, h, mul_add, Algebra.mul_smul_comm, mul_comm]

private theorem binaryMatrix_mul [Fintype κ] (A : Matrix ι κ F₄) (B : Matrix κ μ F₄) :
    binaryMatrix (A * B) = binaryMatrix A * binaryMatrix B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change coord ((∑ t, A i t * B t j) * basis₄ b) a =
    ∑ t : κ × Fin 2, coord (A i t.1 * basis₄ t.2) a * coord (B t.1 j * basis₄ b) t.2
  rw [Finset.sum_mul, coord_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc, coord_mul]

private theorem binaryMatrix_one [DecidableEq ι] :
    binaryMatrix (1 : Matrix ι ι F₄) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have e : ∀ x y : Fin 2, coord (basis₄ y) x = (if x = y then 1 else 0) := by decide
  by_cases h : i = j <;> simp [binaryMatrix, Matrix.one_apply, Prod.mk.injEq, h, coord,
    show ∀ a b : Fin 2, (if a = 0 then (basis₄ b).re else (basis₄ b).im) =
      (if a = b then (1 : F₂) else 0) from e]

theorem binary_fourier_right_inverse (k : Nat) :
    ∃ B, binaryFourier k * B = 1 :=
  ⟨binaryMatrix (conjugateFourier k), by
    rw [binaryFourier, ← binaryMatrix_mul, fourier_mul_conjugate, binaryMatrix_one]⟩

theorem binary_fourier_additive_lower (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      XORWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ) := by
  obtain ⟨c, hc, k₀, h⟩ := h
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 / c) ^ 2)
  refine ⟨c / 2, by positivity, max k₀ K, fun k hk g hg => ?_⟩
  have k_ge : (K : ℝ) ≤ k := by exact_mod_cast (le_max_right k₀ K).trans hk
  have root : 2 / c < √(k : ℝ) := (Real.lt_sqrt (by positivity)).2 (hK.trans_le k_ge)
  have hcroot : 2 ≤ √(k : ℝ) * c := ((div_lt_iff₀ hc).1 root).le
  have absorb : (3 : ℝ)^k ≤ (c / 2) * (3 : ℝ)^k * √(k : ℝ) := by
    have mul := mul_le_mul_of_nonneg_right hcroot (show 0 ≤ (3 : ℝ)^k by positivity)
    linarith only [mul]
  have hw := scalar_extension hg
  rw [ternary_card] at hw
  have bound := h k ((le_max_left k₀ K).trans hk) _ hw
  push_cast at bound
  linarith only [bound, absorb]

theorem binary_fourier_synthesis_lower (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (CliffordWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) ∧
      (LinearWithin (binaryFourier k) g → c * (3 : ℝ)^k * √(k : ℝ) ≤ (g : ℝ)) := by
  obtain ⟨c, hc, k₀, h⟩ := binary_fourier_additive_lower h
  refine ⟨c / 4, by positivity, k₀, fun k hk g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have bound := h k hk (4 * g) (clifford_to_xor hg)
    push_cast at bound
    linarith
  · have bound := h k hk (4 * g) (clifford_to_xor (linear_to_clifford hg))
    push_cast at bound
    linarith

private theorem fourier_scale_le (k : Nat) (hk : 1 ≤ k) :
    fourierScale k ≤ 4 * (3 : ℝ)^k * √(k : ℝ) := by
  have pow_le : (3 : ℝ)^k ≤ (4 : ℝ)^k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have width_le : (fourierWidth k : ℝ) ≤ (2 : ℝ)^(1+2*k) := by
    push_cast [fourierWidth]
    rw [pow_add, pow_one, pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    linarith
  have log_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < fourierWidth k by unfold fourierWidth; positivity) width_le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at log_le
  have root_le : √(Real.logb 2 (fourierWidth k)) ≤ 2 * √(k : ℝ) := by
    have k_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h : Real.logb 2 (fourierWidth k) ≤ 4 * (k : ℝ) := by
      push_cast at log_le
      linarith
    have r := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at r
    exact r
  calc
    fourierScale k ≤ (fourierWidth k : ℝ) * (2 * √(k : ℝ)) :=
      mul_le_mul_of_nonneg_left root_le (by positivity)
    _ = _ := by unfold fourierWidth; push_cast; ring

theorem binary_fourier_width_bounds (h : FourierAdditiveLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ g : Nat,
      (XORWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) ∧
      (CliffordWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) ∧
      (LinearWithin (binaryFourier k) g → c * fourierScale k ≤ (g : ℝ)) := by
  obtain ⟨c, hc, k₀, h⟩ := binary_fourier_additive_lower h
  refine ⟨c / 16, by positivity, max 1 k₀, fun k hk g => ?_⟩
  have scale := mul_le_mul_of_nonneg_left
    (fourier_scale_le k ((le_max_left _ _).trans hk)) (show 0 ≤ c / 16 by positivity)
  have bound (g' : Nat) (hg : XORWithin (binaryFourier k) g') :=
    h k ((le_max_right _ _).trans hk) g' hg
  have nonneg : 0 ≤ (g : ℝ) := by positivity
  have cliff (hg : CliffordWithin (binaryFourier k) g) : c / 16 * fourierScale k ≤ (g : ℝ) := by
    have b := bound (4 * g) (clifford_to_xor hg)
    push_cast at b
    linarith only [b, scale]
  refine ⟨fun hg => ?_, cliff, fun hg => cliff (linear_to_clifford hg)⟩
  have b := bound g hg
  linarith only [b, scale, nonneg]


end Superlinear
