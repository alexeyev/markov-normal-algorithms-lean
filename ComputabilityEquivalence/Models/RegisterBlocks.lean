import ComputabilityEquivalence.Models.RegisterReaches
import Mathlib.Computability.PartrecBasis

/-!
# Compiled blocks for the register compiler

Second layer of the compilation direction of the register spoke (design overview: `docs/ARCHITECTURE.md`).  On top of the relocatable-code
substrate (`Models/RegisterReaches.lean`) this file provides:

* **determinism** (`run_mono`, `reaches_halted_eq`) — the machine is a
  function, so a halting run's final configuration is unique;
* the **register-bound discipline** `MentionsLT ρ` (all register operands
  `< ρ`) with the frame lemma `regs_eq_of_reaches`: a block leaves every
  register `≥ ρ` untouched;
* the **block specification** `Compiled n f`: a well-formed program that,
  on the calling convention "inputs `v` in registers `0..n-1`, registers
  `n..ρ-1` zero, registers `≥ ρ` arbitrary", reaches its canonical exit
  with `f v`'s value in register `n` exactly when `f v` converges, and
  never halts when `f v` diverges;
* the three **leaf blocks** of `Nat.Primrec'` — `zero`, `succ`, `get` —
  compiled and proved (`compiled_zero`, `compiled_succ`, `compiled_get`).

The leaves fix the calling convention every later case composes against:
`comp` is `Models/RegisterComp.lean` and `prec` is
`Models/RegisterPrec.lean`.  The `rfind` case and the final assembly into
`PartrecToRegisterStatement` are future work.
-/

namespace ComputabilityEquivalence.Register

/-! ## Determinism -/

theorem run_mono {p : Program} :
    ∀ {i j : ℕ}, i ≤ j → ∀ {c d : Config}, run i p c = some d → run j p c = some d := by
  intro i
  induction i with
  | zero => intro j _ c d h; simp [run] at h
  | succ i ih =>
    intro j hij c d h
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [run] at h ⊢
    cases hs : step p c with
    | none => rw [hs] at h; exact h
    | some c' => rw [hs] at h; exact ih (by omega) h

/-- The machine is deterministic: a halting run's endpoint is unique. -/
theorem reaches_halted_eq {p : Program} {c d₁ d₂ : Config}
    (h₁ : Reaches p c d₁) (hh₁ : Halted p d₁)
    (h₂ : Reaches p c d₂) (hh₂ : Halted p d₂) : d₁ = d₂ := by
  obtain ⟨f₁, hr₁⟩ := run_of_reaches_halted h₁ hh₁
  obtain ⟨f₂, hr₂⟩ := run_of_reaches_halted h₂ hh₂
  have e₁ : run (max f₁ f₂) p c = some d₁ := run_mono (Nat.le_max_left _ _) hr₁
  have e₂ : run (max f₁ f₂) p c = some d₂ := run_mono (Nat.le_max_right _ _) hr₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-! ## Register bounds and the high-register frame -/

@[simp] theorem write_self (R : Registers) (r v : ℕ) : write R r v r = v := by
  simp [write]

theorem write_ne (R : Registers) {r j : ℕ} (h : j ≠ r) (v : ℕ) :
    write R r v j = R j := by
  simp [write, h]

/-- All register operands of an instruction are `< ρ` (jump *targets* are
program positions, not registers, and are unconstrained here). -/
def Instr.MentionsLT (ρ : ℕ) : Instr → Prop
  | .zero r => r < ρ
  | .succ r => r < ρ
  | .copy src dst => src < ρ ∧ dst < ρ
  | .jumpEq r s _ => r < ρ ∧ s < ρ

/-- All register operands of a program are `< ρ`. -/
def MentionsLT (ρ : ℕ) (p : Program) : Prop := ∀ i ∈ p, i.MentionsLT ρ

theorem Instr.MentionsLT.mono {ρ ρ' : ℕ} (h : ρ ≤ ρ') {i : Instr}
    (hi : i.MentionsLT ρ) : i.MentionsLT ρ' := by
  cases i with
  | zero r => exact Nat.lt_of_lt_of_le hi h
  | succ r => exact Nat.lt_of_lt_of_le hi h
  | copy src dst => exact ⟨Nat.lt_of_lt_of_le hi.1 h, Nat.lt_of_lt_of_le hi.2 h⟩
  | jumpEq r s t => exact ⟨Nat.lt_of_lt_of_le hi.1 h, Nat.lt_of_lt_of_le hi.2 h⟩

theorem MentionsLT.mono {ρ ρ' : ℕ} (h : ρ ≤ ρ') {p : Program}
    (hp : MentionsLT ρ p) : MentionsLT ρ' p :=
  fun i hi => (hp i hi).mono h

@[simp] theorem Instr.mentionsLT_shift (ρ d : ℕ) (i : Instr) :
    (i.shift d).MentionsLT ρ ↔ i.MentionsLT ρ := by
  cases i <;> simp [Instr.shift, Instr.MentionsLT]

theorem mentionsLT_shiftProg {ρ d : ℕ} {p : Program} (h : MentionsLT ρ p) :
    MentionsLT ρ (shiftProg d p) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact (Instr.mentionsLT_shift ρ d j).mpr (h j hj)

theorem mentionsLT_seq {ρ : ℕ} {A B : Program}
    (hA : MentionsLT ρ A) (hB : MentionsLT ρ B) : MentionsLT ρ (seq A B) := by
  intro i hi
  rw [seq, List.mem_append] at hi
  rcases hi with hi | hi
  · exact hA i hi
  · exact mentionsLT_shiftProg hB i hi

/-- One step leaves registers `≥ ρ` untouched. -/
theorem regs_eq_of_stepRel {p : Program} {ρ : ℕ} (hm : MentionsLT ρ p)
    {c c' : Config} (h : StepRel p c c') {j : ℕ} (hj : ρ ≤ j) :
    c'.regs j = c.regs j := by
  unfold StepRel step at h
  cases hf : fetch p c.pc with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some i =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem : i ∈ p := by
      rw [fetch_eq_getElem?] at hf
      exact List.mem_of_getElem? hf
    have hi := hm i hmem
    subst h
    cases i with
    | zero r => exact write_ne _ (by have : r < ρ := hi; omega) _
    | succ r => exact write_ne _ (by have : r < ρ := hi; omega) _
    | copy src dst => exact write_ne _ (by have : dst < ρ := hi.2; omega) _
    | jumpEq r s t =>
      simp only [execInstr]
      split <;> rfl

/-- **High-register frame.**  A whole run of a `MentionsLT ρ` block leaves
every register `≥ ρ` untouched. -/
theorem regs_eq_of_reaches {p : Program} {ρ : ℕ} (hm : MentionsLT ρ p)
    {c c' : Config} (h : Reaches p c c') {j : ℕ} (hj : ρ ≤ j) :
    c'.regs j = c.regs j := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (regs_eq_of_stepRel hm hstep hj).trans ih

/-! ## Single-step brick -/

/-- The universal step brick: fetching `i` at the program counter steps to
`execInstr i` of the current configuration. -/
theorem stepRel_of_fetch {p : Program} {pc : ℕ} {i : Instr} {R : Registers}
    (hf : fetch p pc = some i) :
    StepRel p ⟨pc, R⟩ (execInstr i ⟨pc, R⟩) := by
  unfold StepRel step
  rw [show (Config.mk pc R).pc = pc from rfl, hf]
  rfl

/-! ## The block specification -/

/-- **A compiled block for `f : List.Vector ℕ n →. ℕ`.**

Calling convention: inputs `v` in registers `0..n-1`, registers `n..ρ-1`
zero at entry, registers `≥ ρ` arbitrary (and untouched, by `mentions` and
`regs_eq_of_reaches`).  On convergence the block runs from its entry to its
canonical exit `pc = prog.length` with the value in register `n`; on
divergence it never halts (well-formedness already confines the program
counter, so the run is infinite).

`Prop`-valued: the compiler is an induction over the `Prop`-valued
`Nat.Partrec'`, so it can only produce existential data. -/
structure Compiled (n : ℕ) (f : List.Vector ℕ n →. ℕ) : Prop where
  intro ::
  exists_block :
    ∃ (prog : Program) (ρ : ℕ),
      n < ρ ∧
      TargetsLE prog.length prog ∧
      MentionsLT ρ prog ∧
      (∀ (v : List.Vector ℕ n) (R : Registers),
        (∀ i : Fin n, R i = v.get i) →
        (∀ j, n ≤ j → j < ρ → R j = 0) →
        (∀ y, y ∈ f v →
          ∃ R', Reaches prog ⟨0, R⟩ ⟨prog.length, R'⟩ ∧ R' n = y) ∧
        (∀ d, Reaches prog ⟨0, R⟩ d → Halted prog d → (f v).Dom))

/-! ## Leaf blocks -/

/-- The `Nat.Primrec'.zero` leaf: `fun _ => 0` at arity `0`.  One
instruction writing `0` into the output register. -/
theorem compiled_zero : Compiled 0 (fun _ => Part.some 0) := by
  refine ⟨[.zero 0], 1, Nat.one_pos, ?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_singleton.mp hi with rfl
    trivial
  · intro i hi
    rcases List.mem_singleton.mp hi with rfl
    exact Nat.one_pos
  · intro v R _ _
    constructor
    · intro y hy
      rw [Part.mem_some_iff] at hy
      subst hy
      refine ⟨write R 0 0, ?_, write_self R 0 0⟩
      exact Relation.ReflTransGen.single (stepRel_of_fetch (i := .zero 0) rfl)
    · intro _ _ _
      exact trivial

/-- The `Nat.Primrec'.succ` leaf: `fun v => v.head + 1` at arity `1`.
Copy the input to the output register, then increment it. -/
theorem compiled_succ : Compiled 1 (fun v => Part.some (v.head + 1)) := by
  refine ⟨[.copy 0 1, .succ 1], 2, Nat.one_lt_two, ?_, ?_, ?_⟩
  · intro i hi
    rcases hi with _ | ⟨_, hi⟩
    · trivial
    · rcases List.mem_singleton.mp hi with rfl
      trivial
  · intro i hi
    rcases hi with _ | ⟨_, hi⟩
    · exact ⟨Nat.zero_lt_two, Nat.one_lt_two⟩
    · rcases List.mem_singleton.mp hi with rfl
      exact Nat.one_lt_two
  · intro v R hin _
    constructor
    · intro y hy
      rw [Part.mem_some_iff] at hy
      subst hy
      refine ⟨write (write R 1 (R 0)) 1 (R 0 + 1), ?_, ?_⟩
      · refine Relation.ReflTransGen.head (stepRel_of_fetch rfl) ?_
        refine Relation.ReflTransGen.head (stepRel_of_fetch rfl) ?_
        show Reaches _ ⟨2, write (write R 1 (R 0)) 1 (write R 1 (R 0) 1 + 1)⟩ _
        rw [write_self]
        exact Relation.ReflTransGen.refl
      · rw [write_self]
        have h0 : R 0 = v.head := by
          have := hin ⟨0, Nat.zero_lt_one⟩
          simpa [List.Vector.get_zero] using this
        rw [h0]
    · intro _ _ _
      exact trivial

/-- The `Nat.Primrec'.get` leaf: `fun v => v.get i` at arity `n`.  Copy
input register `i` to the output register. -/
theorem compiled_get (n : ℕ) (i : Fin n) :
    Compiled n (fun v => Part.some (v.get i)) := by
  refine ⟨[.copy i n], n + 1, Nat.lt_succ_self n, ?_, ?_, ?_⟩
  · intro instr hinstr
    rcases List.mem_singleton.mp hinstr with rfl
    trivial
  · intro instr hinstr
    rcases List.mem_singleton.mp hinstr with rfl
    exact ⟨Nat.lt_succ_of_lt i.isLt, Nat.lt_succ_self n⟩
  · intro v R hin _
    constructor
    · intro y hy
      rw [Part.mem_some_iff] at hy
      subst hy
      refine ⟨write R n (R i), ?_, ?_⟩
      · exact Relation.ReflTransGen.single (stepRel_of_fetch (i := .copy i n) rfl)
      · rw [write_self]
        exact hin i
    · intro _ _ _
      exact trivial

end ComputabilityEquivalence.Register
