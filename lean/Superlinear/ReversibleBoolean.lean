module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Basic

public section

namespace Superlinear.ExactQuantum

/-- Boolean formulas on input bits. Each occurrence has its own output register when compiled. -/
inductive BitFormula (ι : Type*) where
  | constant (b : Bool)
  | input (i : ι)
  | not (a : BitFormula ι)
  | conj (a b : BitFormula ι)
  | xor (a b : BitFormula ι)

namespace BitFormula

variable {ι : Type*}

@[expose] def eval (x : ι → Bool) : BitFormula ι → Bool
  | .constant b => b
  | .input i => x i
  | .not a => !eval x a
  | .conj a b => eval x a && eval x b
  | .xor a b => Bool.xor (eval x a) (eval x b)

/-- Allocate one fresh work bit per node. -/
@[expose] def workspace : BitFormula ι → ℕ
  | .constant _ | .input _ => 1
  | .not a => 1 + workspace a
  | .conj a b | .xor a b => 1 + workspace a + workspace b

theorem workspace_pos (a : BitFormula ι) : 0 < a.workspace := by
  cases a <;> simp only [workspace] <;> omega

/-- An X, CNOT, or Toffoli instruction with a work bit as its target. -/
inductive Instruction (ι : Type*) where
  | flip (target : ℕ)
  | copy (source : ι ⊕ ℕ) (target : ℕ)
  | conjunction (left right target : ℕ)

namespace Instruction

@[expose] def target : Instruction ι → ℕ
  | .flip n | .copy _ n | .conjunction _ _ n => n

@[expose] def charged : Instruction ι → Bool
  | .flip _ => false
  | _ => true

/-- Every gate uses distinct qubits, and all its work qubits lie in the allocated range. -/
@[expose] def Fits (base limit : ℕ) : Instruction ι → Prop
  | .flip t | .copy (.inl _) t => base ≤ t ∧ t < limit
  | .copy (.inr s) t => base ≤ s ∧ s < limit ∧ base ≤ t ∧ t < limit ∧ s ≠ t
  | .conjunction a b t => base ≤ a ∧ a < limit ∧ base ≤ b ∧ b < limit ∧
      base ≤ t ∧ t < limit ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t

theorem Fits.weaken {a b c d : ℕ} (h₁ : a ≤ b) (h₂ : c ≤ d) {g : Instruction ι}
    (hg : g.Fits b c) : g.Fits a d := by
  cases g with
  | flip => simp only [Fits] at hg ⊢; omega
  | copy s => cases s <;> simp only [Fits] at hg ⊢ <;> omega
  | conjunction => simp only [Fits] at hg ⊢; omega

theorem Fits.target_range {base limit : ℕ} {g : Instruction ι} (h : g.Fits base limit) :
    base ≤ g.target ∧ g.target < limit := by
  cases g with
  | flip => exact h
  | copy s => cases s <;> simp only [target, Fits] at h ⊢ <;> omega
  | conjunction => simp only [target, Fits] at h ⊢; omega

@[expose] def run (x : ι → Bool) (z : ℕ → Bool) (g : Instruction ι) : ℕ → Bool :=
  match g with
  | .flip t => Function.update z t (!z t)
  | .copy s t => Function.update z t (Bool.xor (z t) (Sum.elim x z s))
  | .conjunction a b t => Function.update z t (Bool.xor (z t) (z a && z b))

theorem run_of_ne (x : ι → Bool) (z : ℕ → Bool) (g : Instruction ι) {j : ℕ}
    (hj : j ≠ g.target) : g.run x z j = z j := by
  cases g <;> simp_all [run, target, Function.update_of_ne]

end Instruction

/-- Evaluate in execution order. Input bits are read-only throughout the program. -/
@[expose] def run (x : ι → Bool) (P : List (Instruction ι)) (z : ℕ → Bool) : ℕ → Bool :=
  P.foldl (Instruction.run x) z

theorem run_append (x : ι → Bool) (P Q : List (Instruction ι)) (z : ℕ → Bool) :
    run x (P ++ Q) z = run x Q (run x P z) := by simp [run]

theorem run_of_not_targeted (x : ι → Bool) (P : List (Instruction ι)) (z : ℕ → Bool) (j : ℕ)
    (h : ∀ g ∈ P, j ≠ g.target) : run x P z j = z j := by
  induction P generalizing z with
  | nil => rfl
  | cons g P ih =>
    change run x P (g.run x z) j = _
    rw [ih _ fun h' hh' => h h' (List.mem_cons_of_mem _ hh')]
    exact Instruction.run_of_ne x z g (h g (List.mem_cons_self))

/-- Compute a formula into the first of its allocated work bits using only X, CNOT and Toffoli. -/
@[expose] def compile : BitFormula ι → ℕ → List (Instruction ι)
  | .constant false, _ => []
  | .constant true, b => [.flip b]
  | .input i, b => [.copy (.inl i) b]
  | .not a, b => compile a (b+1) ++ [.copy (.inr (b+1)) b, .flip b]
  | .conj a c, b =>
      compile a (b+1) ++ compile c (b+1+a.workspace) ++ [.conjunction (b+1) (b+1+a.workspace) b]
  | .xor a c, b =>
      compile a (b+1) ++ compile c (b+1+a.workspace) ++
        [.copy (.inr (b+1)) b, .copy (.inr (b+1+a.workspace)) b]

theorem compile_fits (a : BitFormula ι) (base : ℕ) (g : Instruction ι)
    (hg : g ∈ a.compile base) : g.Fits base (base + a.workspace) := by
  induction a generalizing base with
  | constant b => cases b <;> simp_all [compile, workspace, Instruction.Fits]
  | input => simp_all [compile, workspace, Instruction.Fits]
  | not a ha =>
    have hp := a.workspace_pos
    simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hm | rfl | rfl
    · exact (ha _ hm).weaken (by omega) (by simp [workspace]; omega)
    · simp [Instruction.Fits, workspace]; omega
    · simp [Instruction.Fits, workspace]; omega
  | conj a c ha hc =>
    have hpa := a.workspace_pos
    have hpc := c.workspace_pos
    simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (hm | hm) | rfl
    · exact (ha _ hm).weaken (by omega) (by simp [workspace]; omega)
    · exact (hc _ hm).weaken (by omega) (by simp [workspace]; omega)
    · simp only [workspace, Instruction.Fits]; omega
  | xor a c ha hc =>
    have hpa := a.workspace_pos
    have hpc := c.workspace_pos
    simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (hm | hm) | rfl | rfl
    · exact (ha _ hm).weaken (by omega) (by simp [workspace]; omega)
    · exact (hc _ hm).weaken (by omega) (by simp [workspace]; omega)
    · simp only [workspace, Instruction.Fits]; omega
    · simp only [workspace, Instruction.Fits]; omega

theorem compile_frame (a : BitFormula ι) (x : ι → Bool) (base : ℕ) (z : ℕ → Bool) {j : ℕ}
    (hj : j < base ∨ base + a.workspace ≤ j) : run x (a.compile base) z j = z j := by
  refine run_of_not_targeted x _ z j fun g hg => ?_
  have hr := (compile_fits a base g hg).target_range
  omega

theorem compile_correct (a : BitFormula ι) (x : ι → Bool) (base : ℕ) (z : ℕ → Bool)
    (hz : ∀ q, base ≤ q → q < base + a.workspace → z q = false) :
    run x (a.compile base) z base = a.eval x := by
  induction a generalizing base z with
  | constant b =>
    have hbase := hz base (by omega) (by simp [workspace])
    cases b <;> simp [compile, run, eval, Instruction.run, hbase]
  | input i =>
    have hbase := hz base (by omega) (by simp [workspace])
    simp [compile, run, eval, Instruction.run, hbase]
  | not a ha =>
    rw [compile, run_append]
    let mid := run x (a.compile (base+1)) z
    have ha' : mid (base+1) = a.eval x :=
      ha _ z (fun q hq hq' => hz q (by omega) (by simp [workspace]; omega))
    have hb : mid base = false := (compile_frame a x _ z (Or.inl (by omega))).trans
      (hz base (by omega) (by simp [workspace]; omega))
    change run x [.copy (.inr (base+1)) base, .flip base] mid base = _
    simp [run, Instruction.run, hb, ha', eval]
  | conj a c ha hc =>
    rw [compile, run_append, run_append]
    let mid := run x (a.compile (base+1)) z
    let fin := run x (c.compile (base+1+a.workspace)) mid
    have hpa := a.workspace_pos
    have ha' : mid (base+1) = a.eval x :=
      ha _ z (fun q hq hq' => hz q (by omega) (by simp [workspace]; omega))
    have hc' : fin (base+1+a.workspace) = c.eval x := by
      apply hc
      intro q hq hq'
      rw [show mid q = z q from compile_frame a x _ z (Or.inr hq)]
      exact hz q (by omega) (by simp [workspace]; omega)
    have hal : fin (base+1) = a.eval x :=
      (compile_frame c x _ mid (Or.inl (by omega))).trans ha'
    have hb : fin base = false := (compile_frame c x _ mid (Or.inl (by omega))).trans
      ((compile_frame a x _ z (Or.inl (by omega))).trans (hz base (by omega) (by simp [workspace]; omega)))
    change run x [.conjunction (base+1) (base+1+a.workspace) base] fin base = _
    simp [run, eval, Instruction.run, hb, hal, hc']
  | xor a c ha hc =>
    rw [compile, run_append, run_append]
    let mid := run x (a.compile (base+1)) z
    let fin := run x (c.compile (base+1+a.workspace)) mid
    have hpa := a.workspace_pos
    have ha' : mid (base+1) = a.eval x :=
      ha _ z (fun q hq hq' => hz q (by omega) (by simp [workspace]; omega))
    have hc' : fin (base+1+a.workspace) = c.eval x := by
      apply hc
      intro q hq hq'
      rw [show mid q = z q from compile_frame a x _ z (Or.inr hq)]
      exact hz q (by omega) (by simp [workspace]; omega)
    have hal : fin (base+1) = a.eval x :=
      (compile_frame c x _ mid (Or.inl (by omega))).trans ha'
    have hb : fin base = false := (compile_frame c x _ mid (Or.inl (by omega))).trans
      ((compile_frame a x _ z (Or.inl (by omega))).trans (hz base (by omega) (by simp [workspace]; omega)))
    change run x [.copy (.inr (base+1)) base, .copy (.inr (base+1+a.workspace)) base] fin base = _
    have hne : base+1+a.workspace ≠ base := by omega
    simp [run, eval, Instruction.run, hb, hal, hc', Function.update_of_ne hne]

theorem compile_cost (a : BitFormula ι) (base : ℕ) :
    (a.compile base).countP Instruction.charged ≤ 2 * a.workspace := by
  induction a generalizing base with
  | constant b => cases b <;> simp [compile, Instruction.charged, workspace]
  | input => simp [compile, Instruction.charged, workspace]
  | not a ha =>
    have := ha (base+1)
    simp [compile, Instruction.charged, workspace, List.countP_append, List.countP_cons]
    omega
  | conj a c ha hc | xor a c ha hc =>
    have := ha (base+1)
    have := hc (base+1+a.workspace)
    simp [compile, Instruction.charged, workspace, List.countP_append, List.countP_cons]
    omega

end BitFormula

end Superlinear.ExactQuantum
