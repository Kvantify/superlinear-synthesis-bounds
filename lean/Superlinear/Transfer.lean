module

public import Statement
import Mathlib.Tactic.Abel

public section

namespace Superlinear

namespace Program

theorem mem_step {V : Type*} {wires : Set V} {a b : V} (h : a ∈ wires) :
    a ∈ insert b wires := Set.mem_insert_of_mem _ h

theorem add [Add V] {inputs wires : Set V} {n : Nat}
    (p : Program AddGate inputs n wires) {a b : V} (ha : a ∈ wires) (hb : b ∈ wires) :
    Program AddGate inputs (n + 1) (insert (a + b) wires) :=
  p.step ha hb rfl

end Program

theorem Program.map {U V : Type*} {g : U → U → U → Prop}
    {g' : V → V → V → Prop} {inputs : Set U} {inputs' : Set V}
    (f : U → V) (mapInputs : ∀ a ∈ inputs, f a ∈ inputs')
    (mapGate : ∀ a b c, g a b c → g' (f a) (f b) (f c))
    {n : Nat} {wires : Set U} (p : Program g inputs n wires) :
    ∃ out, Program g' inputs' n out ∧ ∀ a ∈ wires, f a ∈ out := by
  induction p with
  | start => exact ⟨inputs', Program.start, mapInputs⟩
  | @step n wires a b c p ha hb hgate ih =>
    obtain ⟨out, q, hout⟩ := ih
    refine ⟨insert (f c) out, q.step (hout a ha) (hout b hb) (mapGate a b c hgate), ?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact Set.mem_insert _ _
    · exact Program.mem_step (hout w hw)


private abbrev Inputs (ι : Type*) [DecidableEq ι] : Set (Form ι) :=
  insert 0 (Set.range input)

private theorem discard_zero [DecidableEq ι] {n : Nat} {wires : Set (Form ι)}
    (p : Program AddGate (Inputs ι) n wires) :
    ∃ m ≤ n, ∃ out, Program AddGate (Set.range input) m out ∧
      ∀ a ∈ wires, a ≠ 0 → a ∈ out := by
  induction p with
  | start =>
    refine ⟨0, le_rfl, _, Program.start, fun a ha hn => ?_⟩
    exact (Set.mem_insert_iff.mp ha).resolve_left hn
  | @step n wires a b c p ha hb hgate ih =>
    obtain ⟨m, hm, out, q, keeps⟩ := ih
    change c = a + b at hgate
    have skip (hc : c ≠ 0 → c ∈ out) :
        ∃ m' ≤ n+1, ∃ out', Program AddGate (Set.range input) m' out' ∧
          ∀ w ∈ insert c wires, w ≠ 0 → w ∈ out' := by
      refine ⟨m, by omega, out, q, fun w hw hn => ?_⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hc hn
      · exact keeps w hw hn
    by_cases h0 : c = 0
    · exact skip (fun h => (h h0).elim)
    by_cases h1 : a = 0
    · refine skip (fun _ => ?_)
      have eq : c = b := by simp [hgate, h1]
      exact eq ▸ keeps b hb (eq ▸ h0)
    by_cases h2 : b = 0
    · refine skip (fun _ => ?_)
      have eq : c = a := by simp [hgate, h2]
      exact eq ▸ keeps a ha (eq ▸ h0)
    refine ⟨m+1, by omega, insert c out, q.step (keeps a ha h1) (keeps b hb h2) hgate,
      fun w hw hn => ?_⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact Set.mem_insert _ _
    · exact Program.mem_step (keeps w hw hn)

theorem xor_zero_convention [DecidableEq ι] {A : Matrix κ ι F₂} {s : Nat}
    (hrows : ∀ i, A i ≠ 0) : XORWithin A s ↔ XORWithinWithoutZero A s := by
  constructor
  · rintro ⟨n, hn, wires, p, hw⟩
    obtain ⟨m, hm, out, q, keeps⟩ := discard_zero p
    exact ⟨m, hm.trans hn, out, q, fun i => keeps (A i) (hw i) (hrows i)⟩
  · rintro ⟨n, hn, wires, p, hw⟩
    obtain ⟨out, q, keeps⟩ := Program.map id
      (fun a ha => (Set.mem_insert_of_mem (0 : Form ι) ha : a ∈ Inputs ι))
      (fun _ _ _ (h : AddGate _ _ _) => h) p
    exact ⟨n, hn, out, q, fun i => keeps (A i) (hw i)⟩

private theorem linear_simulate [DecidableEq ι] (gs : List (CX ι))
    (rows : ι → Form ι) {n : Nat} {wires : Set (Form ι)}
    (p : Program AddGate (Inputs ι) n wires) (h : ∀ i, rows i ∈ wires) :
    ∃ out, Program AddGate (Inputs ι) (n + gs.length) out ∧
      ∀ i, gs.foldl (fun r g => g.apply r) rows i ∈ out := by
  induction gs generalizing rows n wires with
  | nil => exact ⟨wires, p, h⟩
  | cons g gs ih =>
    have next : ∀ i, g.apply rows i ∈ insert (rows g.target + rows g.control) wires := by
      intro i
      by_cases hi : i = g.target
      · subst i
        simp [CX.apply]
      · simpa [CX.apply, hi] using Program.mem_step (b := rows g.target + rows g.control) (h i)
    simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih (g.apply rows) (p.add (h g.target) (h g.control)) next

theorem linear_to_xor [DecidableEq ι] {A : Matrix ι ι F₂} {g : Nat}
    (h : LinearWithin A g) : XORWithin A g := by
  obtain ⟨gs, hg, rfl⟩ := h
  obtain ⟨out, p, hw⟩ := linear_simulate gs input Program.start
    (fun i => Set.mem_insert_of_mem _ (Set.mem_range_self i))
  exact ⟨gs.length, hg, out, by simpa using p, hw⟩

private def Available [Add V] (wires : Set V) (a : Labels ι V) : Prop :=
  ∀ i, a.x i ∈ wires ∧ a.z i ∈ wires ∧ a.x i + a.z i ∈ wires

private theorem local_coefficients :
    ∀ m : Matrix (Fin 2) (Fin 2) F₂, m.det = 1 →
      (m 0 0 ≠ 0 ∨ m 0 1 ≠ 0) ∧
      (m 1 0 ≠ 0 ∨ m 1 1 ≠ 0) ∧
      (m 0 0 + m 1 0 ≠ 0 ∨ m 0 1 + m 1 1 ≠ 0) := by
  decide

private theorem local_form {a b : Form ι} {wires : Set (Form ι)}
    (ha : a ∈ wires) (hb : b ∈ wires) (hab : a + b ∈ wires)
    (u v : F₂) (hne : u ≠ 0 ∨ v ≠ 0) : u • a + v • b ∈ wires := by
  have bit : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  rcases bit u with rfl | rfl <;> rcases bit v with rfl | rfl <;> simp_all

private theorem local_available [DecidableEq ι] {wires : Set (Form ι)}
    {a : Labels ι (Form ι)} (h : Available wires a) (i : ι)
    (m : Matrix (Fin 2) (Fin 2) F₂) (hm : m.det = 1) :
    Available wires ((CliffordGate.local i m hm).apply a) := by
  intro j
  by_cases hj : j = i
  · subst j
    obtain ⟨hx, hz, hr⟩ := h i
    obtain ⟨hmx, hmz, hmr⟩ := local_coefficients m hm
    simp only [CliffordGate.apply, ite_true, eq_self]
    refine ⟨local_form hx hz hr _ _ hmx, local_form hx hz hr _ _ hmz, ?_⟩
    have eq : (m 0 0 • a.x i + m 0 1 • a.z i) +
        (m 1 0 • a.x i + m 1 1 • a.z i) =
        (m 0 0 + m 1 0) • a.x i + (m 0 1 + m 1 1) • a.z i := by
      rw [add_smul, add_smul]
      abel
    rw [eq]
    exact local_form hx hz hr _ _ hmr
  · simpa [CliffordGate.apply, hj] using h j

private theorem cnot_available [DecidableEq ι] {wires : Set (Form ι)}
    {a : Labels ι (Form ι)} {n : Nat} (p : Program AddGate (Inputs ι) n wires)
    (h : Available wires a) (g : CX ι) :
    ∃ out, Program AddGate (Inputs ι) (n + 4) out ∧
      Available out ((CliffordGate.cnot g).apply a) := by
  let c := g.control
  let t := g.target
  let pc := a.x c
  let qc := a.z c
  let pt := a.x t
  let qt := a.z t
  let u := qc + qt
  let v := (pc + qc) + qt
  let w := pt + pc
  let y := (pt + qt) + pc
  have p₁ : Program AddGate (Inputs ι) (n + 1) (insert u wires) :=
    p.add (h c).2.1 (h t).2.1
  have p₂ : Program AddGate (Inputs ι) (n + 2) (insert v (insert u wires)) :=
    p₁.add (Program.mem_step (h c).2.2) (Program.mem_step (h t).2.1)
  have p₃ : Program AddGate (Inputs ι) (n + 3) (insert w (insert v (insert u wires))) :=
    p₂.add (Program.mem_step (Program.mem_step (h t).1))
      (Program.mem_step (Program.mem_step (h c).1))
  have p₄ : Program AddGate (Inputs ι) (n + 4) (insert y (insert w (insert v (insert u wires)))) :=
    p₃.add (Program.mem_step (Program.mem_step (Program.mem_step (h t).2.2)))
      (Program.mem_step (Program.mem_step (Program.mem_step (h c).1)))
  let out := insert y (insert w (insert v (insert u wires)))
  refine ⟨out, p₄, ?_⟩
  intro i
  by_cases hc : i = c
  · subst i
    simp only [CliffordGate.apply, CX.apply]
    simp only [c, ite_eq_right g.distinct, eq_self, ite_true]
    change pc ∈ out ∧ u ∈ out ∧ pc + u ∈ out
    have hv : pc + u = v := (add_assoc _ _ _).symm
    rw [hv]
    simp [out, Set.mem_insert_iff, show pc ∈ wires from (h c).1]
  · by_cases ht : i = t
    · subst i
      simp only [CliffordGate.apply, CX.apply]
      simp only [t, ite_eq_right (Ne.symm g.distinct), eq_self, ite_true]
      change w ∈ out ∧ qt ∈ out ∧ w + qt ∈ out
      have hy : w + qt = y := by dsimp [w, y]; abel
      rw [hy]
      simp [out, Set.mem_insert_iff, show qt ∈ wires from (h t).2.1]
    · simp [CliffordGate.apply, CX.apply, show i ≠ g.control from hc,
        show i ≠ g.target from ht, out, Set.mem_insert_iff, (h i).1, (h i).2.1, (h i).2.2]

private theorem clifford_simulate [DecidableEq ι] (gs : List (CliffordGate ι))
    (a : Labels ι (Form ι)) {n : Nat} {wires : Set (Form ι)}
    (p : Program AddGate (Inputs ι) n wires) (h : Available wires a) :
    ∃ out, Program AddGate (Inputs ι) (n + 4 * cnotCost gs) out ∧
      Available out (gs.foldl (fun a g => g.apply a) a) := by
  induction gs generalizing a n wires with
  | nil => simpa [cnotCost] using ⟨wires, p, h⟩
  | cons g gs ih =>
    cases g with
    | «local» i m hm =>
      simpa [cnotCost, CliffordGate.cost] using
        ih _ p (local_available h i m hm)
    | cnot g =>
      obtain ⟨next, p', h'⟩ := cnot_available p h g
      simpa [cnotCost, CliffordGate.cost, Nat.mul_add, Nat.add_assoc, Nat.add_comm 1,
        Nat.add_comm 4] using ih _ p' h'

private def restrictX (a : Tableau ι) : Labels ι (Form ι) :=
  ⟨fun i j => a.x i (j, 0), fun i j => a.z i (j, 0)⟩

private theorem restrictX_apply [DecidableEq ι] (g : CliffordGate ι) (a : Tableau ι) :
    restrictX (g.apply a) = g.apply (restrictX a) := by
  cases g <;> ext i j <;> simp [restrictX, CliffordGate.apply, CX.apply] <;> split <;> rfl

private theorem restrictX_run [DecidableEq ι] (gs : List (CliffordGate ι)) (a : Tableau ι) :
    restrictX (gs.foldl (fun a g => g.apply a) a) =
      gs.foldl (fun a g => g.apply a) (restrictX a) := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons, ih, restrictX_apply]

theorem clifford_to_xor [Fintype ι] [DecidableEq ι] {A : Matrix ι ι F₂} {g : Nat}
    (h : CliffordWithin A g) : XORWithin A (4 * g) := by
  obtain ⟨gs, hg, hA⟩ := h
  have initial : restrictX (identity (ι := ι)) = ⟨input, 0⟩ := by
    ext i j <;> simp [identity, restrictX, input]
  have available : Available (Inputs ι) (restrictX (identity (ι := ι))) := by
    rw [initial]
    intro i
    simp [Set.mem_insert_iff]
  obtain ⟨out, p, hw⟩ := clifford_simulate gs (restrictX identity) Program.start available
  refine ⟨_, Nat.mul_le_mul_left 4 hg, out, by simpa using p, fun i => ?_⟩
  rw [← restrictX_run] at hw
  have eq : (restrictX (cliffordRows gs)).x i = A i := funext (hA.1 i)
  rw [← eq]
  exact (hw i).1

end Superlinear
