module

public import Superlinear.QuantumPermutation
public import Superlinear.QuantumRegisterSplit
public import Superlinear.ReversibleBoolean
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

public section

namespace Superlinear.ExactQuantum

@[expose] def flipControlled (s : ℕ) (x : Basis (s + 1)) : Basis (s + 1) :=
  Function.update x (Fin.last s) (Bool.xor (x (Fin.last s)) (decide (∀ j : Fin s, x j.castSucc = true)))

theorem flipControlled_twice (s : ℕ) (x : Basis (s + 1)) :
    flipControlled s (flipControlled s x) = x := by
  funext i
  by_cases hi : i = Fin.last s
  · subst i
    simp [flipControlled, Function.update_of_ne, Fin.castSucc_ne_last]
  · simp [flipControlled, Function.update_of_ne, hi]

@[expose] def flipControlledPerm (s : ℕ) : Equiv.Perm (Basis (s + 1)) :=
  ⟨flipControlled s, flipControlled s, flipControlled_twice s, flipControlled_twice s⟩

/-- Gate symbols zero, one and two are X, CNOT and Toffoli. The last leg is the target. -/
noncomputable abbrev reversibleLibrary (s : Fin 3) : Gate :=
  ⟨s.val+1, permutationOperator (flipControlledPerm s.val), permutationOperator_unitary _⟩

private theorem reversible_permutation (s : Fin 3) :
    (reversibleLibrary s).matrix = permutationOperator (flipControlledPerm s.val) := rfl

theorem reversible_arity (s : Fin 3) : (reversibleLibrary s).arity = s.val + 1 := rfl

private theorem extendReversible_apply {n : ℕ} (g : Placement reversibleLibrary n) (x : Basis n) :
    extendBasisPermutation g (flipControlledPerm g.symbol.val) x =
      Function.update x (g.wires (Fin.last g.symbol.val))
        (Bool.xor (x (g.wires (Fin.last g.symbol.val)))
          (decide (∀ j : Fin g.symbol.val, x (g.wires j.castSucc) = true))) := by
  classical
  rw [extendBasisPermutation_apply]
  funext i
  by_cases hi : i ∈ Set.range g.wires
  · obtain ⟨j, rfl⟩ := hi
    rw [replaceBits_on]
    by_cases hj : j = Fin.last g.symbol.val
    · subst j
      simp [flipControlledPerm, flipControlled]
    · rw [Function.update_of_ne (g.wires.injective.ne hj)]
      exact Function.update_of_ne hj _ _
  · rw [replaceBits_off _ _ _ hi, Function.update_of_ne]
    exact fun h => hi ⟨_, h.symm⟩

private def placeX {n : ℕ} (t : Fin n) : Placement reversibleLibrary n := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ => t, fun _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨0, e⟩

private def placeCNOT {n : ℕ} (u t : Fin n) (h : u ≠ t) : Placement reversibleLibrary n :=
  ⟨1, ⟨![u, t], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩⟩

private def placeToffoli {n : ℕ} (u v t : Fin n) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    Placement reversibleLibrary n :=
  ⟨2, ⟨![u, v, t], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩⟩

private noncomputable abbrev reversiblePerm {n : ℕ} (g : Placement reversibleLibrary n) :
    Equiv.Perm (Basis n) := extendBasisPermutation g (flipControlledPerm g.symbol.val)

private theorem placeX_apply {n : ℕ} (t : Fin n) (x : Basis n) :
    reversiblePerm (placeX t) x = Function.update x t (!x t) := by
  rw [extendReversible_apply]
  change Function.update x t (Bool.xor (x t) (decide (∀ j : Fin 0, x t = true))) = _
  simp

private theorem placeCNOT_apply {n : ℕ} (u t : Fin n) (h : u ≠ t) (x : Basis n) :
    reversiblePerm (placeCNOT u t h) x = Function.update x t (Bool.xor (x t) (x u)) := by
  rw [extendReversible_apply]
  have he : (∀ j : Fin 1, x (![u,t] j.castSucc) = true) ↔ x u = true := by
    constructor
    · exact fun h => h 0
    · intro h j; fin_cases j; exact h
  change Function.update x t (Bool.xor (x t) (decide (∀ j : Fin 1, x (![u,t] j.castSucc) = true))) = _
  simp [he]

private theorem placeToffoli_apply {n : ℕ} (u v t : Fin n) (huv : u ≠ v) (hut : u ≠ t)
    (hvt : v ≠ t) (x : Basis n) :
    reversiblePerm (placeToffoli u v t huv hut hvt) x = Function.update x t (Bool.xor (x t) (x u && x v)) := by
  rw [extendReversible_apply]
  have he : (∀ j : Fin 2, x (![u,v,t] j.castSucc) = true) ↔ (x u = true ∧ x v = true) := by
    constructor
    · exact fun h => ⟨h 0, h 1⟩
    · rintro ⟨h₀, h₁⟩ j
      fin_cases j
      · exact h₀
      · exact h₁
  change Function.update x t (Bool.xor (x t) (decide (∀ j : Fin 2, x (![u,v,t] j.castSucc) = true))) = _
  simp [he]

@[expose] def work {n s : ℕ} (i : ℕ) (h : i < s) : Fin (n + s) := Fin.natAdd n ⟨i, h⟩

private theorem work_ne {n s i j : ℕ} (hi : i < s) (hj : j < s) (h : i ≠ j) :
    (work i hi : Fin (n + s)) ≠ work j hj := by
  intro he
  have he' := congrArg Fin.val he
  change n + i = n + j at he'
  omega

private theorem input_ne_work {n s : ℕ} (q : Fin n) (i : ℕ) (hi : i < s) :
    Fin.castAdd s q ≠ work i hi := by
  intro he
  have he' := congrArg Fin.val he
  change q.val = n + i at he'
  have := q.isLt
  omega

private def encodeInstruction {α : Type*} {n s : ℕ} (input : α ↪ Fin n)
    (g : BitFormula.Instruction α) (h : g.Fits 0 s) : Placement reversibleLibrary (n+s) :=
  match g with
  | .flip t => placeX (work t h.2)
  | .copy (.inl u) t => placeCNOT (Fin.castAdd s (input u)) (work t h.2) (input_ne_work _ _ _)
  | .copy (.inr u) t => placeCNOT (work u h.2.1) (work t h.2.2.2.1) (work_ne _ _ h.2.2.2.2)
  | .conjunction u v t => placeToffoli (work u h.2.1) (work v h.2.2.2.1) (work t h.2.2.2.2.2.1)
      (work_ne _ _ h.2.2.2.2.2.2.1) (work_ne _ _ h.2.2.2.2.2.2.2.1) (work_ne _ _ h.2.2.2.2.2.2.2.2)

private def workBits {n s : ℕ} (y : Basis (n+s)) (i : ℕ) : Bool :=
  if h : i < s then y (work i h) else false

private theorem workBits_update {n s : ℕ} (y : Basis (n+s)) (j : ℕ) (hj : j < s) (b : Bool) :
    workBits (Function.update y (work j hj) b) = Function.update (workBits y) j b := by
  funext i
  by_cases h : i = j
  · subst i; simp [workBits, hj]
  · rw [Function.update_of_ne h]
    by_cases hi : i < s
    · simp [workBits, hi, Function.update_of_ne (work_ne hi hj h)]
    · simp [workBits, hi]

private theorem encodeInstruction_action {α : Type*} {n s : ℕ} (input : α ↪ Fin n)
    (g : BitFormula.Instruction α) (h : g.Fits 0 s) (y : Basis (n+s)) :
    let z := reversiblePerm (encodeInstruction input g h) y
    (∀ i : Fin n, z (Fin.castAdd s i) = y (Fin.castAdd s i)) ∧
    workBits z = g.run (fun i => y (Fin.castAdd s (input i))) (workBits y) := by
  cases g with
  | flip t =>
    simp only [encodeInstruction, placeX_apply]
    refine ⟨fun i => Function.update_of_ne (input_ne_work i _ _ ) _ _, ?_⟩
    rw [workBits_update]
    simp [BitFormula.Instruction.run, workBits, h.2]
  | copy u t =>
    cases u with
    | inl u =>
      simp only [encodeInstruction, placeCNOT_apply]
      refine ⟨fun i => Function.update_of_ne (input_ne_work i _ _) _ _, ?_⟩
      rw [workBits_update]
      simp [BitFormula.Instruction.run, workBits, h.2]
    | inr u =>
      simp only [encodeInstruction, placeCNOT_apply]
      refine ⟨fun i => Function.update_of_ne (input_ne_work i _ _) _ _, ?_⟩
      rw [workBits_update]
      simp [BitFormula.Instruction.run, workBits, h.2.1, h.2.2.2.1]
  | conjunction u v t =>
    simp only [encodeInstruction, placeToffoli_apply]
    refine ⟨fun i => Function.update_of_ne (input_ne_work i _ _) _ _, ?_⟩
    rw [workBits_update]
    simp [BitFormula.Instruction.run, workBits, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1]

private theorem encodeInstruction_charged {α : Type*} {n s : ℕ} (input : α ↪ Fin n)
    (g : BitFormula.Instruction α) (h : g.Fits 0 s) :
    decide (2 ≤ (reversibleLibrary (encodeInstruction input g h).symbol).arity) = g.charged := by
  cases g with
  | flip => rfl
  | copy u t => cases u <;> rfl
  | conjunction => rfl

private def encodeProgram {α : Type*} {n s : ℕ} (input : α ↪ Fin n) :
    (P : List (BitFormula.Instruction α)) → (∀ g ∈ P, g.Fits 0 s) → Circuit reversibleLibrary (n+s)
  | [], _ => []
  | g :: P, h => encodeInstruction input g (h g List.mem_cons_self) ::
      encodeProgram input P (fun g hg => h g (List.mem_cons_of_mem _ hg))

private noncomputable def reversibleCircuitPerm {n : ℕ} :
    Circuit reversibleLibrary n → Equiv.Perm (Basis n)
  | [] => 1
  | g :: C => (reversiblePerm g).trans (reversibleCircuitPerm C)

private theorem reversibleCircuit_matrix {n : ℕ} (C : Circuit reversibleLibrary n) :
    circuitMatrix (fun s => (reversibleLibrary s).matrix) C = permutationOperator (reversibleCircuitPerm C) := by
  classical
  induction C with
  | nil => exact (map_one (Matrix.permMatrixHom (R := ℂ))).symm
  | cons g C ih =>
    rw [circuitMatrix, ih, reversible_permutation, extend_permutationOperator, reversibleCircuitPerm]
    exact (map_mul (Matrix.permMatrixHom (R := ℂ)) _ _).symm

private theorem encodeProgram_count {α : Type*} {n s : ℕ} (input : α ↪ Fin n)
    (P : List (BitFormula.Instruction α)) (h : ∀ g ∈ P, g.Fits 0 s) :
    multiGateCount (encodeProgram input P h) = P.countP BitFormula.Instruction.charged := by
  induction P with
  | nil => rfl
  | cons g P ih =>
    unfold encodeProgram multiGateCount
    rw [List.countP_cons, List.countP_cons, encodeInstruction_charged]
    have he := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    unfold multiGateCount at he
    rw [he]

/-- Reversible instructions have the same unitary action and multiqubit budget
when realized over X, CNOT and Toffoli. -/
theorem compile_reversible_program {α : Type*} {n s : ℕ} (input : α ↪ Fin n)
    (P : List (BitFormula.Instruction α)) (hP : ∀ g ∈ P, g.Fits 0 s) :
    ∃ (C : Circuit reversibleLibrary (n+s)) (p : Equiv.Perm (Basis (n+s))),
      multiGateCount C = P.countP BitFormula.Instruction.charged ∧
      circuitMatrix (fun t => (reversibleLibrary t).matrix) C = permutationOperator p ∧
      ∀ (y : Basis (n+s)) (z : ℕ → Bool), (∀ i (hi : i < s), y (work i hi) = z i) →
        (∀ i : Fin n, p y (Fin.castAdd s i) = y (Fin.castAdd s i)) ∧
        ∀ i (hi : i < s), p y (work i hi) = BitFormula.run (fun j => y (Fin.castAdd s (input j))) P z i := by
  refine ⟨encodeProgram input P hP, reversibleCircuitPerm _, encodeProgram_count _ _ _, reversibleCircuit_matrix _, ?_⟩
  induction P with
  | nil => simp [encodeProgram, reversibleCircuitPerm, BitFormula.run]
  | cons g P ih =>
    intro y z hz
    let m := reversiblePerm (encodeInstruction input g (hP g List.mem_cons_self)) y
    obtain ⟨hleft, hright⟩ := encodeInstruction_action input g (hP g List.mem_cons_self) y
    have hw (i : ℕ) (hi : i < s) : m (work i hi) =
        g.run (fun j => y (Fin.castAdd s (input j))) z i := by
      have he := congrFun hright i
      rw [show workBits m i = m (work i hi) by simp [workBits, hi]] at he
      rw [he]
      cases g with
      | flip t =>
        have ht := (hP (.flip t) List.mem_cons_self).2
        simp only [BitFormula.Instruction.run, Function.update]
        split <;> simp [workBits, ht, hi, hz]
      | copy u t =>
        cases u <;> simp only [BitFormula.Instruction.run, Function.update, Sum.elim_inl, Sum.elim_inr]
        · have ht := (hP (.copy (.inl _) t) List.mem_cons_self).2
          split <;> simp [workBits, ht, hi, hz]
        · have hf := hP (.copy (.inr _) t) List.mem_cons_self
          split <;> simp [workBits, hf.2.1, hf.2.2.2.1, hi, hz]
      | conjunction u v t =>
        have hf := hP (.conjunction u v t) List.mem_cons_self
        simp only [BitFormula.Instruction.run, Function.update]
        split <;> simp [workBits, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2.1, hi, hz]
    obtain ⟨hl, hr⟩ := ih (fun g hg => hP g (List.mem_cons_of_mem _ hg)) m _ hw
    have he : (fun j => m (Fin.castAdd s (input j))) = fun j => y (Fin.castAdd s (input j)) :=
      funext fun j => hleft (input j)
    refine ⟨fun i => (hl i).trans (hleft i), ?_⟩
    intro i hi
    change _ = BitFormula.run (fun j => y (Fin.castAdd s (input j))) P
      (g.run (fun j => y (Fin.castAdd s (input j))) z) i
    exact (hr i hi).trans (by rw [he])

private theorem flipCircuit_apply {n : ℕ} (qs : List (Fin n)) (h : qs.Nodup) (x : Basis n) (i : Fin n) :
    reversibleCircuitPerm (qs.map placeX) x i = if i ∈ qs then !x i else x i := by
  induction qs generalizing x with
  | nil => simp [reversibleCircuitPerm]
  | cons q qs ih =>
    obtain ⟨hq, hqs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, reversibleCircuitPerm]
    change (reversibleCircuitPerm (qs.map placeX)) (reversiblePerm (placeX q) x) i = _
    rw [ih hqs, placeX_apply]
    by_cases he : i = q
    · subst i; simp [hq]
    · simp [he, Function.update_of_ne]

theorem single_qubit_flips {n : ℕ} (S : Finset (Fin n)) :
    ∃ (C : Circuit reversibleLibrary n) (p : Equiv.Perm (Basis n)),
      multiGateCount C = 0 ∧ circuitMatrix (fun t => (reversibleLibrary t).matrix) C = permutationOperator p ∧
        ∀ x i, p x i = if i ∈ S then !x i else x i := by
  refine ⟨S.toList.map placeX, reversibleCircuitPerm _, ?_, reversibleCircuit_matrix _, ?_⟩
  · simp [multiGateCount, List.countP_map, placeX, Function.comp_def]
  · intro x i
    simpa only [Finset.mem_toList] using flipCircuit_apply S.toList S.nodup_toList x i

end Superlinear.ExactQuantum
