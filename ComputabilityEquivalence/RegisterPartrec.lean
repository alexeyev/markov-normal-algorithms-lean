import ComputabilityEquivalence.Hub
import ComputabilityEquivalence.Models.Register
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate

/-!
# Register machines and partial recursive functions

This file connects the literal URM semantics of
`ComputabilityEquivalence.Register` with Mathlib's `Nat.Partrec`, mirroring
`ComputabilityEquivalence.MarkovPartrec` for the Markov spoke.

* `RegisterComputes f` — some register program computes `f : ℕ →. ℕ` under
  the register-0 input/output convention of `Register.Outputs`.
* `register_to_partrec` — **proved**: `RegisterComputes f → Nat.Partrec f`.
* `PartrecToRegisterStatement` — the compilation direction, stated as a
  `Prop`; `registerSpoke_of_partrecToRegister` shows it is the only missing
  ingredient for a completed `PartrecSpoke RegisterComputes`.  It is
  **proved** in `Models/RegisterCompile.lean`
  (`partrecToRegisterStatement`), by induction over Mathlib's
  `Nat.Partrec'`/`Nat.Primrec'` vector basis — mirroring the Markov analogue,
  which is proved in `Models/PartrecMarkovFinal.lean`.  `registerSpoke`
  (`Models/RegisterCompile.lean`) packages the completed spoke.

The proof of `register_to_partrec` replaces the total register file
`Registers = ℕ → ℕ` by a finite list of registers (`Cfg := ℕ × List ℕ`,
program counter and register prefix, with every register beyond the list
equal to `0`), shows the truncated machine simulates the real one exactly
(`run_absC`), shows the truncated fuelled interpreter is primitive recursive
(`gOpt_primrec` — the program is fixed, so the instruction dispatch is a
finite primitive-recursive case split, no encoding of `Instr` is needed),
and recovers the partial function by unbounded search (`Nat.rfindOpt`) over
the fuel parameter.

Unlike the Markov graph convention (see the "Convention caveat" in
`MarkovPartrec.lean`), the graph convention here has no slack: a halted
register machine always yields an output number (register 0 of the final
configuration), so a program whose `Outputs` graph is the graph of `f`
necessarily runs forever on every input outside `f`'s domain.
-/

namespace ComputabilityEquivalence

/-- `RegisterComputes f`: some register program computes `f` on the
register-0 convention — for every input `x` (placed in register 0, all other
registers `0`) and every `y`, the machine halts from `x` with `y` in
register 0 iff `y ∈ f x`. -/
def RegisterComputes (f : NatPFun) : Prop :=
  ∃ p : Register.Program, ∀ x y : ℕ, y ∈ f x ↔ Register.Outputs p x y

namespace RegisterToPartrec

open Register

/-! ## Truncated configurations

`Registers = ℕ → ℕ` is not an encodable type, but a register program only
ever touches the registers it names, so runs from `initial x` stay inside
finitely supported register files.  We represent them by a `List ℕ` prefix:
register `i` holds `l.getD i 0`. -/

/-- Truncated configuration: program counter and a finite register prefix. -/
abbrev Cfg : Type := ℕ × List ℕ

/-- Read register `r` from a truncated file (registers beyond the list are `0`). -/
def readL (l : List ℕ) (r : ℕ) : ℕ := l.getD r 0

/-- Write `v` to register `r`, padding with `0`s first so the index is in range. -/
def writeL (l : List ℕ) (r v : ℕ) : List ℕ :=
  (l ++ List.replicate (r + 1 - l.length) 0).set r v

/-- The total register file a truncated file denotes. -/
def absR (l : List ℕ) : Registers := fun i => readL l i

/-- The full configuration a truncated configuration denotes. -/
def absC (c : Cfg) : Config := ⟨c.1, absR c.2⟩

theorem readL_pad (l : List ℕ) (m i : ℕ) :
    readL (l ++ List.replicate m 0) i = readL l i := by
  unfold readL
  rcases lt_or_ge i l.length with h | h
  · exact List.getD_append _ _ _ _ h
  · have h1 : l.getD i 0 = 0 := List.getD_eq_default _ _ h
    have h2 : (l ++ List.replicate m 0).getD i 0
        = (List.replicate m 0).getD (i - l.length) 0 :=
      List.getD_append_right _ _ _ _ h
    rw [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq]

theorem lt_length_pad (l : List ℕ) (r : ℕ) :
    r < (l ++ List.replicate (r + 1 - l.length) 0).length := by
  simp only [List.length_append, List.length_replicate]
  omega

theorem readL_writeL_self (l : List ℕ) (r v : ℕ) : readL (writeL l r v) r = v := by
  unfold readL writeL
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (lt_length_pad l r)]
  rfl

theorem readL_writeL_ne (l : List ℕ) {r i : ℕ} (h : r ≠ i) (v : ℕ) :
    readL (writeL l r v) i = readL l i := by
  unfold writeL
  rw [readL, List.getD_eq_getElem?_getD, List.getElem?_set_ne h,
    ← List.getD_eq_getElem?_getD, ← readL]
  exact readL_pad l _ i

/-- Truncated write denotes the pointwise `Register.write`. -/
theorem absR_writeL (l : List ℕ) (r v : ℕ) :
    absR (writeL l r v) = write (absR l) r v := by
  funext i
  show readL (writeL l r v) i = if i = r then v else readL l i
  by_cases h : i = r
  · subst h
    simp [readL_writeL_self]
  · simp only [h, if_false]
    exact readL_writeL_ne l (fun hri => h hri.symm) v

/-! ## The truncated machine and its exact simulation of the real one -/

/-- Truncated single-instruction execution, mirroring `Register.execInstr`. -/
def execInstr' : Instr → Cfg → Cfg
  | .zero r, c => (c.1 + 1, writeL c.2 r 0)
  | .succ r, c => (c.1 + 1, writeL c.2 r (readL c.2 r + 1))
  | .copy src dst, c => (c.1 + 1, writeL c.2 dst (readL c.2 src))
  | .jumpEq r s target, c =>
      if readL c.2 r = readL c.2 s then (target, c.2) else (c.1 + 1, c.2)

theorem absC_execInstr' (i : Instr) (c : Cfg) :
    absC (execInstr' i c) = execInstr i (absC c) := by
  obtain ⟨pc, l⟩ := c
  cases i with
  | zero r =>
    simp [absC, execInstr', execInstr, absR_writeL]
  | succ r =>
    simp only [absC, execInstr', execInstr, absR_writeL]
    rfl
  | copy src dst =>
    simp only [absC, execInstr', execInstr, absR_writeL]
    rfl
  | jumpEq r s target =>
    show absC (if readL l r = readL l s then _ else _) = _
    by_cases hc : readL l r = readL l s
    · have hc' : absR l r = absR l s := hc
      simp [absC, execInstr, hc, hc']
    · have hc' : ¬ absR l r = absR l s := hc
      simp [absC, execInstr, hc, hc']

/-- Truncated one-step function into a sum: `.inl c` when the machine is
halted at `c` (no instruction at the program counter), `.inr c'` when it
steps to `c'`.  The first argument recursion pairs the instruction list with
the *decremented* program counter while keeping the full configuration, so
that jumps and increments stay absolute. -/
def stepAux : Program → ℕ → Cfg → Cfg ⊕ Cfg
  | [], _, c => .inl c
  | i :: _, 0, c => .inr (execInstr' i c)
  | _ :: is, k + 1, c => stepAux is k c

def stepSum (p : Program) (c : Cfg) : Cfg ⊕ Cfg := stepAux p c.1 c

theorem stepAux_eq_fetch (p : Program) (k : ℕ) (c : Cfg) :
    stepAux p k c
      = match fetch p k with
        | none => .inl c
        | some i => .inr (execInstr' i c) := by
  induction p generalizing k with
  | nil => rfl
  | cons i is ih =>
    cases k with
    | zero => rfl
    | succ k => simpa [stepAux, fetch] using ih k

theorem stepSum_inl {p : Program} {c c₀ : Cfg} (h : stepSum p c = .inl c₀) :
    c₀ = c := by
  rw [stepSum, stepAux_eq_fetch] at h
  cases hf : fetch p c.1 <;> rw [hf] at h <;> simp_all

/-- The real machine's step through the denotation. -/
theorem step_absC (p : Program) (c : Cfg) :
    step p (absC c)
      = match stepSum p c with
        | .inl _ => none
        | .inr c' => some (absC c') := by
  rw [stepSum, stepAux_eq_fetch]
  show (fetch p c.1).map (fun i => execInstr i (absC c)) = _
  cases hf : fetch p c.1 with
  | none => rfl
  | some i => simp [absC_execInstr' i c]

/-- The halted-absorbing machine step on the sum type. -/
def machineStep (p : Program) : Cfg ⊕ Cfg → Cfg ⊕ Cfg
  | .inl c => .inl c
  | .inr c => stepSum p c

theorem machineStep_iterate_inl (p : Program) (c : Cfg) :
    ∀ k, (machineStep p)^[k] (.inl c) = .inl c
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    exact machineStep_iterate_inl p c k

/-- Fuel-indexed iteration of the truncated machine. -/
def iterRegister (p : Program) (fuel : ℕ) (c : Cfg) : Cfg ⊕ Cfg :=
  (machineStep p)^[fuel] (.inr c)

/-- **Exact simulation.**  Running the real machine from the denotation of a
truncated configuration is the denotation of iterating the truncated
machine: same halting fuel, same final configuration. -/
theorem run_absC (p : Program) :
    ∀ (fuel : ℕ) (c : Cfg),
      run fuel p (absC c)
        = match iterRegister p fuel c with
          | .inl c' => some (absC c')
          | .inr _ => none
  | 0, c => by simp [run, iterRegister]
  | fuel + 1, c => by
    simp only [iterRegister, Function.iterate_succ_apply]
    have hms : machineStep p (Sum.inr c) = stepSum p c := rfl
    rw [hms]
    show (match step p (absC c) with
      | none => some (absC c)
      | some c' => run fuel p c') = _
    rw [step_absC]
    cases hs : stepSum p c with
    | inl c₀ =>
      obtain rfl : c₀ = c := stepSum_inl hs
      rw [machineStep_iterate_inl]
    | inr c' =>
      show run fuel p (absC c') = _
      rw [run_absC p fuel c']
      rfl

theorem absC_initCfg (x : ℕ) : absC (0, [x]) = initial x := by
  show Config.mk 0 (absR [x]) = Config.mk 0 (write zeroRegisters 0 x)
  have : absR [x] = write zeroRegisters 0 x := by
    funext i
    cases i with
    | zero => rfl
    | succ j =>
      show readL [x] (j + 1) = if j + 1 = 0 then x else zeroRegisters (j + 1)
      simp [readL, zeroRegisters]
  rw [this]

/-- `Register.Outputs` through the truncated machine. -/
theorem outputs_iff_iter (p : Program) (x y : ℕ) :
    Outputs p x y
      ↔ ∃ (fuel : ℕ) (c' : Cfg),
          iterRegister p fuel (0, [x]) = .inl c' ∧ readL c'.2 0 = y := by
  constructor
  · rintro ⟨fuel, final, hrun, hreg⟩
    rw [← absC_initCfg, run_absC] at hrun
    cases hi : iterRegister p fuel (0, [x]) with
    | inl c' =>
      rw [hi] at hrun
      have hfinal : absC c' = final := by
        simpa using hrun
      refine ⟨fuel, c', hi, ?_⟩
      rw [← hreg, ← hfinal]
      rfl
    | inr c' =>
      rw [hi] at hrun
      simp at hrun
  · rintro ⟨fuel, c', hi, hy⟩
    refine ⟨fuel, absC c', ?_, hy⟩
    rw [← absC_initCfg, run_absC, hi]

/-! ## The truncated interpreter is primitive recursive

The program is a fixed constant throughout, so its instruction dispatch is a
finite case split: no encoding of `Instr` into naturals is ever needed. -/

theorem replicate0_primrec : Primrec fun n : ℕ => List.replicate n (0 : ℕ) := by
  have h := Primrec.nat_rec' (Primrec.id (α := ℕ))
    (Primrec.const ([] : List ℕ))
    (Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using ih

theorem readL_primrec : Primrec₂ readL :=
  Primrec.list_getD 0

theorem writeL_primrec (r : ℕ) :
    Primrec₂ fun (l : List ℕ) (v : ℕ) => writeL l r v := by
  have hpad : Primrec fun l : List ℕ => l ++ List.replicate (r + 1 - l.length) 0 :=
    Primrec.list_append.comp Primrec.id
      (replicate0_primrec.comp
        (Primrec.nat_sub.comp (Primrec.const (r + 1)) Primrec.list_length))
  have h : Primrec fun q : List ℕ × ℕ =>
      (q.1 ++ List.replicate (r + 1 - q.1.length) 0).set r q.2 :=
    Primrec.list_set.comp (hpad.comp Primrec.fst)
      (Primrec.pair (Primrec.const r) Primrec.snd)
  exact h.to₂

theorem execInstr'_primrec (i : Instr) : Primrec (execInstr' i) := by
  cases i with
  | zero r =>
    exact Primrec.pair (Primrec.succ.comp Primrec.fst)
      ((writeL_primrec r).comp Primrec.snd (Primrec.const 0))
  | succ r =>
    exact Primrec.pair (Primrec.succ.comp Primrec.fst)
      ((writeL_primrec r).comp Primrec.snd
        (Primrec.succ.comp (readL_primrec.comp Primrec.snd (Primrec.const r))))
  | copy src dst =>
    exact Primrec.pair (Primrec.succ.comp Primrec.fst)
      ((writeL_primrec dst).comp Primrec.snd
        (readL_primrec.comp Primrec.snd (Primrec.const src)))
  | jumpEq r s target =>
    exact Primrec.ite
      (Primrec.eq.comp (readL_primrec.comp Primrec.snd (Primrec.const r))
        (readL_primrec.comp Primrec.snd (Primrec.const s)))
      (Primrec.pair (Primrec.const target) Primrec.snd)
      (Primrec.pair (Primrec.succ.comp Primrec.fst) Primrec.snd)

theorem stepAux_primrec : ∀ p : Program, Primrec₂ fun (k : ℕ) (c : Cfg) => stepAux p k c
  | [] => (Primrec.sumInl.comp Primrec.snd).to₂
  | i :: is => by
    have hh : Primrec₂ fun (q : ℕ × Cfg) (k : ℕ) => stepAux is k q.2 :=
      ((stepAux_primrec is).comp Primrec.snd
        (Primrec.snd.comp Primrec.fst)).to₂
    have hcase := Primrec.nat_casesOn
      (Primrec.fst (α := ℕ) (β := Cfg))
      (Primrec.sumInr.comp ((execInstr'_primrec i).comp Primrec.snd))
      hh
    have h : Primrec fun q : ℕ × Cfg => stepAux (i :: is) q.1 q.2 :=
      hcase.of_eq fun q => by
        rcases q with ⟨k, c⟩
        cases k <;> rfl
    exact h.to₂

theorem stepSum_primrec (p : Program) : Primrec (stepSum p) :=
  (stepAux_primrec p).comp Primrec.fst Primrec.id

theorem machineStep_primrec (p : Program) : Primrec (machineStep p) := by
  have h := Primrec.sumCasesOn (Primrec.id (α := Cfg ⊕ Cfg))
    (Primrec.sumInl.comp Primrec.snd).to₂
    (((stepSum_primrec p).comp Primrec.snd).to₂)
  exact h.of_eq fun s => by cases s <;> rfl

private theorem rec_eq_iterate {σ : Type} (F : σ → σ) (x : σ) :
    ∀ n : ℕ, n.rec (motive := fun _ => σ) x (fun _ IH => F IH) = F^[n] x
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact congrArg F (rec_eq_iterate F x n)

theorem iterRegister_primrec (p : Program) : Primrec₂ (iterRegister p) := by
  have h := Primrec.nat_rec' (Primrec.fst (α := ℕ) (β := Cfg))
    (Primrec.sumInr.comp Primrec.snd)
    ((machineStep_primrec p).comp (Primrec.snd.comp Primrec.snd)).to₂
  have h2 : Primrec fun q : ℕ × Cfg => iterRegister p q.1 q.2 :=
    h.of_eq fun q => by
      rcases q with ⟨fuel, c⟩
      exact rec_eq_iterate (machineStep p) (Sum.inr c) fuel
  exact h2.to₂

/-! ## Dovetailing and the extracted partial function -/

/-- One dovetailing probe: iterate for `fuel` steps from input `x`; report
register 0 of the final configuration if halted. -/
def gOpt (p : Program) (x fuel : ℕ) : Option ℕ :=
  match iterRegister p fuel (0, [x]) with
  | .inl c' => some (readL c'.2 0)
  | .inr _ => none

theorem gOpt_primrec (p : Program) : Primrec₂ (gOpt p) := by
  have hinit : Primrec fun x : ℕ => ((0, [x]) : Cfg) :=
    Primrec.pair (Primrec.const 0)
      (Primrec.list_cons.comp Primrec.id (Primrec.const []))
  have h := Primrec.sumCasesOn
    ((iterRegister_primrec p).comp Primrec.snd (hinit.comp Primrec.fst))
    ((Primrec.option_some.comp
      (readL_primrec.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))).to₂)
    (Primrec.const (none : Option ℕ)).to₂
  have h2 : Primrec fun q : ℕ × ℕ => gOpt p q.1 q.2 :=
    h.of_eq fun q => by
      cases hi : iterRegister p q.2 (0, [q.1]) <;> simp [gOpt, hi]
  exact h2.to₂

theorem gOpt_eq (p : Program) (x fuel : ℕ) :
    gOpt p x fuel
      = match iterRegister p fuel (0, [x]) with
        | .inl c' => some (readL c'.2 0)
        | .inr _ => none := rfl

theorem iterRegister_mono {p : Program} {c c' : Cfg} {i j : ℕ} (hij : i ≤ j)
    (h : iterRegister p i c = .inl c') : iterRegister p j c = .inl c' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [iterRegister, Nat.add_comm, Function.iterate_add_apply, ← iterRegister, h]
  exact machineStep_iterate_inl p c' k

theorem gOpt_mono (p : Program) (x : ℕ) :
    ∀ {a i j : ℕ}, i ≤ j → a ∈ gOpt p x i → a ∈ gOpt p x j := by
  intro a i j hij ha
  rw [Option.mem_def, gOpt_eq] at ha ⊢
  cases hi : iterRegister p i (0, [x]) with
  | inl c' =>
    rw [hi] at ha
    rw [iterRegister_mono hij hi]
    exact ha
  | inr c' =>
    rw [hi] at ha
    simp at ha

/-- The partial function extracted from a register program by unbounded
search over the fuel parameter. -/
def fromRegister (p : Program) : NatPFun :=
  fun x => Nat.rfindOpt (gOpt p x)

theorem mem_fromRegister {p : Program} {x y : ℕ} :
    y ∈ fromRegister p x ↔ Outputs p x y := by
  have hmono : ∀ {a i j : ℕ}, i ≤ j → a ∈ gOpt p x i → a ∈ gOpt p x j :=
    fun h => gOpt_mono p x h
  show y ∈ Nat.rfindOpt (gOpt p x) ↔ _
  rw [Nat.rfindOpt_mono hmono, outputs_iff_iter]
  constructor
  · rintro ⟨fuel, hf⟩
    rw [Option.mem_def, gOpt_eq] at hf
    cases hi : iterRegister p fuel (0, [x]) with
    | inl c' =>
      rw [hi] at hf
      exact ⟨fuel, c', hi, by simpa using hf⟩
    | inr c' =>
      rw [hi] at hf
      simp at hf
  · rintro ⟨fuel, c', hi, hy⟩
    refine ⟨fuel, ?_⟩
    rw [Option.mem_def, gOpt_eq, hi]
    show some (readL c'.2 0) = some y
    rw [hy]

theorem fromRegister_partrec (p : Program) : Nat.Partrec (fromRegister p) := by
  have hcomp : Computable₂ (gOpt p) := (gOpt_primrec p).to_comp
  exact Partrec.nat_iff.mp (Partrec.rfindOpt hcomp)

end RegisterToPartrec

open RegisterToPartrec in
/-- **Register machines compute only partial recursive functions.**

Any `f : ℕ →. ℕ` computed by a URM under the register-0 convention is
`Nat.Partrec`. -/
theorem register_to_partrec {f : NatPFun} (hf : RegisterComputes f) :
    Nat.Partrec f := by
  obtain ⟨p, hp⟩ := hf
  have key : f = fromRegister p := by
    apply PFun.ext
    intro x y
    rw [hp x y, mem_fromRegister]
  rw [key]
  exact fromRegister_partrec p

/-- The compilation direction: every partial recursive function is computed
by some register program.  Stated as a `Prop` so this file stays independent
of the machinery that proves it.  **Proved** — `partrecToRegisterStatement`
in `Models/RegisterCompile.lean`, mirroring the Markov analogue
`PartrecToMarkovStatement`, which is proved in
`Models/PartrecMarkovFinal.lean`. -/
def PartrecToRegisterStatement : Prop :=
  ∀ f : NatPFun, Nat.Partrec f → RegisterComputes f

/-- The compilation direction was the only missing ingredient: together with
`register_to_partrec` it upgrades register machines to a completed spoke of
the equivalence graph.  Applied in `Models/RegisterCompile.lean`
(`registerSpoke`) now that `PartrecToRegisterStatement` is proved. -/
theorem registerSpoke_of_partrecToRegister (h : PartrecToRegisterStatement) :
    PartrecSpoke RegisterComputes :=
  ⟨fun {f} => ⟨register_to_partrec, h f⟩⟩

end ComputabilityEquivalence
