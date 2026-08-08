import ComputabilityEquivalence.Models.Register
import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic

/-!
# Small-step reachability and relocatable code for register machines

Infrastructure for the compilation direction of the register spoke
(`PartrecToRegisterStatement`, `ComputabilityEquivalence/RegisterPartrec.lean`).
The compiler will proceed by induction over Mathlib's vector basis
`Nat.Partrec'` (`Mathlib/Computability/PartrecBasis.lean`), whose constructors
— `Nat.Primrec'.zero`/`succ`/`get`/`comp`/`prec` plus `Partrec'.comp`/`rfind`
— are pure register manipulation and control flow, so compiled blocks need to
be *composable*.  This file provides the composition substrate:

* `Reaches p c c'` — the reflexive-transitive closure of single steps, with
  the equivalence `outputs_iff_reaches` connecting it to the fuelled
  `Register.run`/`Register.Outputs` semantics;
* `Instr.shift`/`shiftProg` — relocation of absolute jump targets, with the
  **embedding theorem** `reaches_embed`: a run of a block `B` becomes a run
  of `P ++ shiftProg P.length B ++ S` at program counters offset by
  `P.length`, for *any* surrounding code `P`, `S`;
* `TargetsLE` — the well-formedness discipline (`all jump targets ≤ b`)
  under which a block's program counter can never escape past its own
  length (`pc_le_of_reaches`), so a well-formed block halts only by falling
  off its end (`halted_pc_eq`) — the canonical exit that sequential
  composition relies on.

Everything here is about a *fixed* program text; no encoding of instructions
into naturals appears (compare `RegisterPartrec.lean`, which needed none
either).
-/

namespace ComputabilityEquivalence.Register

/-! ## `fetch` is list indexing -/

theorem fetch_eq_getElem? : ∀ (p : Program) (k : ℕ), fetch p k = p[k]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: is, k + 1 => by
    simpa [fetch] using fetch_eq_getElem? is k

/-! ## Single steps, reachability, halting -/

/-- One machine step, as a relation. -/
def StepRel (p : Program) (c c' : Config) : Prop := step p c = some c'

/-- Finitely many machine steps. -/
def Reaches (p : Program) : Config → Config → Prop :=
  Relation.ReflTransGen (StepRel p)

/-- A configuration from which the machine cannot step: the program counter
is outside the instruction list. -/
def Halted (p : Program) (c : Config) : Prop := step p c = none

theorem halted_iff_length_le {p : Program} {c : Config} :
    Halted p c ↔ p.length ≤ c.pc := by
  unfold Halted step
  rw [fetch_eq_getElem?, Option.map_eq_none_iff]
  exact List.getElem?_eq_none_iff

theorem stepRel_of_pc_lt {p : Program} {c : Config} (h : c.pc < p.length) :
    ∃ c', StepRel p c c' := by
  have h' : ¬ Halted p c := fun hh => absurd (halted_iff_length_le.mp hh) (by omega)
  unfold Halted at h'
  cases hs : step p c with
  | none => exact absurd hs h'
  | some c' => exact ⟨c', hs⟩

/-- Stepping is deterministic: `step` is a function, so `StepRel` is
single-valued. -/
theorem stepRel_functional {p : Program} {c c₁ c₂ : Config}
    (h₁ : StepRel p c c₁) (h₂ : StepRel p c c₂) : c₁ = c₂ :=
  Option.some.inj ((h₁ : step p c = some c₁).symm.trans (h₂ : step p c = some c₂))

/-- **A progressing invariant forbids halting.**  If every configuration
satisfying `Q` can step to another configuration satisfying `Q`, then nothing
reachable from a `Q`-configuration is halted.

This is the shape the diverging half of an unbounded search takes: `Q c` says
"`c` still has a loop boundary ahead of it", the invariant is re-established
because one turn of the loop moves from one boundary to the next, and no
reverse analysis of the loop is needed.  Determinism of `step` is what lets the
invariant propagate forwards along an arbitrary run. -/
theorem not_halted_of_progressing {p : Program} {Q : Config → Prop}
    (hQstep : ∀ c, Q c → ∃ c', StepRel p c c' ∧ Q c')
    {c₀ d : Config} (hQ : Q c₀) (h : Reaches p c₀ d) : ¬ Halted p d := by
  have hd : Q d := by
    induction h with
    | refl => exact hQ
    | tail _ hstep ih =>
      obtain ⟨c', hc', hQ'⟩ := hQstep _ ih
      exact stepRel_functional hc' hstep ▸ hQ'
  intro hh
  obtain ⟨c', hc', -⟩ := hQstep d hd
  have e : (none : Option Config) = some c' :=
    (hh : step p d = none).symm.trans (hc' : step p d = some c')
  exact absurd e (by simp)

/-! ## Reachability versus the fuelled run -/

theorem reaches_halted_of_run {p : Program} :
    ∀ {fuel : ℕ} {c d : Config}, run fuel p c = some d → Reaches p c d ∧ Halted p d := by
  intro fuel
  induction fuel with
  | zero => intro c d h; simp [run] at h
  | succ fuel ih =>
    intro c d h
    rw [run] at h
    cases hs : step p c with
    | none =>
      rw [hs] at h
      obtain rfl : c = d := by simpa using h
      exact ⟨Relation.ReflTransGen.refl, hs⟩
    | some c' =>
      rw [hs] at h
      obtain ⟨hr, hh⟩ := ih h
      exact ⟨Relation.ReflTransGen.head hs hr, hh⟩

theorem run_of_reaches_halted {p : Program} {c d : Config}
    (hr : Reaches p c d) (hh : Halted p d) : ∃ fuel, run fuel p c = some d := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, by rw [run, hh]⟩
  | head hstep _ ih =>
    obtain ⟨fuel, hf⟩ := ih
    exact ⟨fuel + 1, by rw [run, hstep]; exact hf⟩

/-- `Register.Outputs` in small-step vocabulary. -/
theorem outputs_iff_reaches {p : Program} {x y : ℕ} :
    Outputs p x y
      ↔ ∃ d, Reaches p (initial x) d ∧ Halted p d ∧ d.regs 0 = y := by
  constructor
  · rintro ⟨fuel, final, hrun, hreg⟩
    obtain ⟨hr, hh⟩ := reaches_halted_of_run hrun
    exact ⟨final, hr, hh, hreg⟩
  · rintro ⟨d, hr, hh, hreg⟩
    obtain ⟨fuel, hf⟩ := run_of_reaches_halted hr hh
    exact ⟨fuel, d, hf, hreg⟩

/-! ## Relocation: shifting absolute jump targets -/

/-- Shift the (absolute) jump target of an instruction by `d`. -/
def Instr.shift (d : ℕ) : Instr → Instr
  | .jumpEq r s t => .jumpEq r s (t + d)
  | i => i

/-- Relocate a whole block by `d`. -/
def shiftProg (d : ℕ) (p : Program) : Program := p.map (Instr.shift d)

@[simp] theorem shiftProg_length (d : ℕ) (p : Program) :
    (shiftProg d p).length = p.length := List.length_map ..

/-- Offset a configuration's program counter. -/
def Config.offset (d : ℕ) (c : Config) : Config := ⟨c.pc + d, c.regs⟩

@[simp] theorem Config.offset_pc (d : ℕ) (c : Config) : (c.offset d).pc = c.pc + d := rfl

@[simp] theorem Config.offset_regs (d : ℕ) (c : Config) : (c.offset d).regs = c.regs := rfl

/-- Executing a shifted instruction at an offset program counter is the
offset of executing the original. -/
theorem execInstr_shift (d : ℕ) (i : Instr) (c : Config) :
    execInstr (i.shift d) (c.offset d) = (execInstr i c).offset d := by
  cases i with
  | zero r => simp [Instr.shift, execInstr, Config.offset, Nat.add_right_comm]
  | succ r => simp [Instr.shift, execInstr, Config.offset, Nat.add_right_comm]
  | copy src dst => simp [Instr.shift, execInstr, Config.offset, Nat.add_right_comm]
  | jumpEq r s t =>
    by_cases hc : c.regs r = c.regs s <;>
      simp [Instr.shift, execInstr, Config.offset, hc, Nat.add_right_comm]

/-- Fetching inside the embedded, relocated block. -/
theorem fetch_embed (P S : Program) {B : Program} {k : ℕ} {i : Instr}
    (h : fetch B k = some i) :
    fetch (P ++ shiftProg P.length B ++ S) (k + P.length)
      = some (i.shift P.length) := by
  rw [fetch_eq_getElem?] at h ⊢
  obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.append_assoc,
    List.getElem?_append_right (by omega : P.length ≤ k + P.length)]
  simp only [Nat.add_sub_cancel]
  rw [List.getElem?_append_left (by simpa using hk)]
  simp [shiftProg, List.getElem?_map, h]

/-- **One-step embedding.**  A step of the block `B` is a step of
`P ++ shiftProg P.length B ++ S` at program counters offset by `P.length`,
for any surrounding code. -/
theorem stepRel_embed {B : Program} {c c' : Config} (P S : Program)
    (h : StepRel B c c') :
    StepRel (P ++ shiftProg P.length B ++ S)
      (c.offset P.length) (c'.offset P.length) := by
  unfold StepRel step at h ⊢
  cases hf : fetch B c.pc with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some i =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [Config.offset_pc, fetch_embed P S hf]
    simp only [Option.map_some, Option.some.injEq]
    rw [← h]
    exact execInstr_shift P.length i c

/-- **Run embedding.**  A multi-step run of a block embeds into any
surrounding program, at offset program counters. -/
theorem reaches_embed {B : Program} {c c' : Config} (P S : Program)
    (h : Reaches B c c') :
    Reaches (P ++ shiftProg P.length B ++ S)
      (c.offset P.length) (c'.offset P.length) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (stepRel_embed P S hstep)

/-! ## Well-formed blocks: jump targets bounded by the exit -/

/-- All of an instruction's possible jump targets are `≤ b`. -/
def Instr.TargetsLE (b : ℕ) : Instr → Prop
  | .jumpEq _ _ t => t ≤ b
  | _ => True

/-- All jump targets of a program are `≤ b` (with `b = p.length`, the only
way to leave the block is through its canonical exit `pc = p.length`). -/
def TargetsLE (b : ℕ) (p : Program) : Prop := ∀ i ∈ p, i.TargetsLE b

/-- Under the target discipline, a single step keeps the program counter
at most `b`. -/
theorem pc_le_of_stepRel {p : Program} {b : ℕ} (hb : TargetsLE b p)
    (hlen : p.length ≤ b) {c c' : Config} (h : StepRel p c c') : c'.pc ≤ b := by
  unfold StepRel step at h
  cases hf : fetch p c.pc with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some i =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hpc : c.pc < p.length := by
      rw [fetch_eq_getElem?] at hf
      exact (List.getElem?_eq_some_iff.mp hf).1
    have hmem : i ∈ p := by
      rw [fetch_eq_getElem?] at hf
      exact List.mem_of_getElem? hf
    subst h
    cases i with
    | zero r => show c.pc + 1 ≤ b; omega
    | succ r => show c.pc + 1 ≤ b; omega
    | copy src dst => show c.pc + 1 ≤ b; omega
    | jumpEq r s t =>
      have ht : t ≤ b := hb _ hmem
      simp only [execInstr]
      split
      · exact ht
      · show c.pc + 1 ≤ b
        omega

/-- Under the target discipline, the program counter never exceeds `b`
along a run started at `pc ≤ b`. -/
theorem pc_le_of_reaches {p : Program} {b : ℕ} (hb : TargetsLE b p)
    (hlen : p.length ≤ b) {c c' : Config} (h0 : c.pc ≤ b)
    (h : Reaches p c c') : c'.pc ≤ b := by
  induction h with
  | refl => exact h0
  | tail _ hstep _ => exact pc_le_of_stepRel hb hlen hstep

/-- A well-formed block (`TargetsLE p.length p`) halts only at its canonical
exit `pc = p.length`. -/
theorem halted_pc_eq {p : Program} (hb : TargetsLE p.length p) {c d : Config}
    (h0 : c.pc ≤ p.length) (hr : Reaches p c d) (hh : Halted p d) :
    d.pc = p.length := by
  have hle : d.pc ≤ p.length := pc_le_of_reaches hb (Nat.le_refl _) h0 hr
  have hge : p.length ≤ d.pc := halted_iff_length_le.mp hh
  omega

/-! ## Sequential composition -/

theorem Instr.shift_zero (i : Instr) : i.shift 0 = i := by
  cases i <;> simp [Instr.shift]

@[simp] theorem shiftProg_zero (p : Program) : shiftProg 0 p = p := by
  induction p with
  | nil => rfl
  | cons i is ih =>
    show Instr.shift 0 i :: shiftProg 0 is = i :: is
    rw [Instr.shift_zero, ih]

@[simp] theorem Config.offset_zero (c : Config) : c.offset 0 = c := rfl

/-- Two blocks in sequence: the second is relocated past the first, so the
first block's canonical exit is the second block's entry. -/
def seq (A B : Program) : Program := A ++ shiftProg A.length B

@[simp] theorem seq_length (A B : Program) :
    (seq A B).length = A.length + B.length := by
  simp [seq]

/-- A run of the first block is a run of the sequence (the program counter
needs no offset). -/
theorem reaches_seq_left {A : Program} {c c' : Config} (h : Reaches A c c')
    (B : Program) : Reaches (seq A B) c c' := by
  have h2 := reaches_embed [] (shiftProg A.length B) h
  simpa [seq] using h2

/-- A run of the second block is a run of the sequence, offset past the
first block. -/
theorem reaches_seq_right {B : Program} {c c' : Config} (A : Program)
    (h : Reaches B c c') :
    Reaches (seq A B) (c.offset A.length) (c'.offset A.length) := by
  have h2 := reaches_embed A [] h
  simpa [seq] using h2

/-- **Sequencing, entry to exit.**  If each block runs from its entry to its
canonical exit, the sequence runs from its entry to its canonical exit,
composing the register transformations. -/
theorem reaches_seq {A B : Program} {R R' R'' : Registers}
    (hA : Reaches A ⟨0, R⟩ ⟨A.length, R'⟩)
    (hB : Reaches B ⟨0, R'⟩ ⟨B.length, R''⟩) :
    Reaches (seq A B) ⟨0, R⟩ ⟨(seq A B).length, R''⟩ := by
  refine Relation.ReflTransGen.trans (reaches_seq_left hA B) ?_
  have h2 := reaches_seq_right A hB
  have e1 : (Config.mk 0 R').offset A.length = ⟨A.length, R'⟩ := by
    simp [Config.offset]
  have e2 : (Config.mk B.length R'').offset A.length
      = ⟨(seq A B).length, R''⟩ := by
    simp [Config.offset, Nat.add_comm]
  rwa [e1, e2] at h2

/-- Well-formedness composes over sequencing. -/
theorem targetsLE_seq {A B : Program}
    (hA : TargetsLE A.length A) (hB : TargetsLE B.length B) :
    TargetsLE (seq A B).length (seq A B) := by
  intro i hi
  rw [seq, List.mem_append] at hi
  rcases hi with hi | hi
  · have h := hA i hi
    cases i with
    | jumpEq r s t =>
      have : t ≤ A.length := h
      show t ≤ (seq A B).length
      simp only [seq_length]
      omega
    | zero r => trivial
    | succ r => trivial
    | copy src dst => trivial
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have h := hB j hj
    cases j with
    | jumpEq r s t =>
      have : t ≤ B.length := h
      show t + A.length ≤ (seq A B).length
      simp only [seq_length]
      omega
    | zero r => trivial
    | succ r => trivial
    | copy src dst => trivial

end ComputabilityEquivalence.Register
