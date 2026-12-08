module

public import Superlinear.Fourier
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

public section

namespace Superlinear

instance ternaryGroup : (k : Nat) → AddCommGroup (TernaryCube k)
  | 0 => inferInstanceAs (AddCommGroup Unit)
  | k + 1 => letI := ternaryGroup k; inferInstanceAs (AddCommGroup (ZMod 3 × TernaryCube k))

theorem ternary_exponent (k : Nat) (hk : k ≠ 0) :
    AddMonoid.exponent (TernaryCube k) = 3 := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    change AddMonoid.exponent (ZMod 3 × TernaryCube k) = 3
    rw [AddMonoid.exponent_prod, ZMod.exponent]
    by_cases h : k = 0
    · subst k
      have exp : AddMonoid.exponent Unit = 1 := AddMonoid.exp_eq_one_iff.mpr inferInstance
      rw [exp]; decide
    · rw [ih h]; decide

private theorem ternaryDot_add (k : Nat) (u v w : TernaryCube k) :
    ternaryDot k u (v + w) = ternaryDot k u v + ternaryDot k u w := by
  induction k with
  | zero => simp [ternaryDot]
  | succ k ih =>
    obtain ⟨a,u⟩ := u
    obtain ⟨b,v⟩ := v
    obtain ⟨c,w⟩ := w
    change a * (b + c) + ternaryDot k u (v + w) =
      a * b + ternaryDot k u v + (a * c + ternaryDot k u w)
    rw [mul_add, ih]
    abel

private theorem ternaryDot_zero (k : Nat) (u : TernaryCube k) : ternaryDot k u 0 = 0 := by
  have h := ternaryDot_add k u 0 0
  simpa using h

private theorem omega₄_mod_add (a b : ZMod 3) :
    omega₄ ^ (a + b).val = omega₄ ^ a.val * omega₄ ^ b.val := by
  fin_cases a <;> fin_cases b <;> apply QuadraticAlgebra.ext <;> decide

/-- The character indexed by one frequency of the ternary cube. -/
def ternaryCharacter (k : Nat) (u : TernaryCube k) :
    Multiplicative (TernaryCube k) →* F₄ˣ where
  toFun v := Units.mk0 _ (pow_ne_zero (ternaryDot k u v.toAdd).val
    (omega₄_primitive.ne_zero (by decide)))
  map_one' := Units.ext (by
    change omega₄ ^ (ternaryDot k u 0).val = 1
    rw [ternaryDot_zero]
    rfl)
  map_mul' v w := Units.ext (by
    change omega₄ ^ (ternaryDot k u (v.toAdd + w.toAdd)).val =
      omega₄ ^ (ternaryDot k u v.toAdd).val * omega₄ ^ (ternaryDot k u w.toAdd).val
    rw [ternaryDot_add, omega₄_mod_add])

theorem ternaryCharacter_apply (k : Nat) (u v : TernaryCube k) :
    (ternaryCharacter k u (Multiplicative.ofAdd v) : F₄) = fourier k u v :=
  (fourier_entry k u v).symm

theorem ternaryCharacter_injective (k : Nat) : Function.Injective (ternaryCharacter k) := by
  intro u v h
  apply fourier_rows_injective k
  funext w
  simp only [← ternaryCharacter_apply, h]

end Superlinear
