import ComputabilityEquivalence.Hub
import ComputabilityEquivalence.Models.MarkovBasic
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Function.Iterate

/-!
# Markov normal algorithms and partial recursive functions

This file connects the literal string-rewriting semantics of
`ComputabilityEquivalence.Markov` with Mathlib's `Nat.Partrec`.

* `MarkovComputes f` — some normal algorithm over a finite alphabet
  `Fin (k+1)` computes `f : ℕ →. ℕ` on unary numerals.
* `markov_to_partrec` — **proved**: `MarkovComputes f → Nat.Partrec f`.
* `PartrecToMarkovStatement` — the compilation direction, stated as a `Prop`
  so that this file can be kept free of the machine-simulation machinery;
  `markovSpoke_of_partrecToMarkov` shows it is the only missing ingredient
  for a completed `PartrecSpoke MarkovComputes`.  It is **proved** downstream,
  in `Models/PartrecMarkovFinal.lean`
  (`partrec_to_markovComputes` / `partrecToMarkovStatement`), so the spoke
  `markovSpoke : PartrecSpoke MarkovComputes` is complete.

The proof of `markov_to_partrec` transports the given program to the alphabet
`ℕ` along the injection `Fin.val` (using `Markov.outputs_map_iff`), shows the
fuelled interpreter is primitive recursive there, and recovers the partial
function by unbounded search (`Nat.rfindOpt`) over the fuel parameter.
-/

namespace ComputabilityEquivalence

open Markov

/-! ## Unary coding over `ℕ` -/

/-- Unary numeral over the alphabet `ℕ`: `n` copies of the letter `0`. -/
def unary (n : ℕ) : Word ℕ :=
  List.replicate n 0

/-- Decode a unary numeral; `none` on any word containing a non-`0` letter. -/
def decodeUnary? (w : Word ℕ) : Option ℕ :=
  w.foldr (fun a acc => if a = 0 then acc.map Nat.succ else none) (some 0)

/-- A Markov normal algorithm over some finite alphabet `Fin (k+1)` computes
`f : ℕ →. ℕ` in unary: `f n = m` exactly when the algorithm rewrites the
unary numeral of `n` into the unary numeral of `m`.

By `Markov.outputs_unique`, any program determines at most one output per
input, so the graph condition below really does pin down a partial function.

## Convention caveat

This is the **graph** convention, not the textbook "the algorithm is not
applicable to the word" convention.  `Outputs p (unary n) w` is asserted only
for `w` a unary numeral, so a program that halts on `unary n` with some word
that is *not* of the form `List.replicate m 0` still counts as "undefined at
`n`" here.  Consequently `MarkovComputes` is, on its face, slightly weaker
than the textbook notion of a normal algorithm computing `f`.

Two things make this harmless.  First, the direction that consumes
`MarkovComputes` — `markov_to_partrec` — is *helped*, not hurt, by a weaker
hypothesis.  Second, the direction that produces it is proved in the stronger
form `MarkovComputesStrict` below:
`Models/PartrecMarkovFinal.lean`'s `partrec_to_markovComputesStrict` builds,
for every partial recursive `f`, a program that produces **no output word at
all** on every input where `f` diverges, so it meets the inapplicability
convention as well.  `partrec_to_markovComputes` is exactly that theorem
composed with `MarkovComputes.of_strict`, so the `PartrecSpoke MarkovComputes`
obtained by combining the two directions does not depend on the gap.  Indeed
the spoke holds verbatim for the strict predicate too (`markovSpokeStrict`),
and the two conventions are extensionally equal
(`markovComputes_iff_strict`, both in `Models/PartrecMarkovFinal.lean`). -/
def MarkovComputes (f : NatPFun) : Prop :=
  ∃ (k : ℕ) (p : Program (Fin (k + 1))),
    ∀ n m : ℕ,
      m ∈ f n ↔
        Outputs p (List.replicate n (0 : Fin (k + 1)))
          (List.replicate m (0 : Fin (k + 1)))

/-- **The textbook-convention strengthening of `MarkovComputes`.**

In addition to the graph condition of `MarkovComputes`, the program is required to be
*inapplicable* to the unary numeral of every `n` outside the domain of `f`: it must have no output
word whatsoever there — not merely no output word of unary shape.

This is the form in which the compilation direction is actually proved
(`Models/PartrecMarkovFinal.lean`, `partrec_to_markovComputesStrict`); `MarkovComputes` is the
weaker statement that the spoke is phrased in, obtained via `MarkovComputes.of_strict`. -/
def MarkovComputesStrict (f : NatPFun) : Prop :=
  ∃ (k : ℕ) (p : Program (Fin (k + 1))),
    (∀ n m : ℕ,
      m ∈ f n ↔
        Outputs p (List.replicate n (0 : Fin (k + 1)))
          (List.replicate m (0 : Fin (k + 1)))) ∧
    (∀ n : ℕ, ¬ (f n).Dom →
      ∀ w : Word (Fin (k + 1)), ¬ Outputs p (List.replicate n (0 : Fin (k + 1))) w)

/-- The strict convention implies the graph convention: forget the inapplicability clause. -/
theorem MarkovComputes.of_strict {f : NatPFun} (h : MarkovComputesStrict f) :
    MarkovComputes f :=
  let ⟨k, p, hgraph, _⟩ := h; ⟨k, p, hgraph⟩

namespace MarkovToPartrec

/-! ## A total step function into a sum

`stepSum p w` is `Sum.inl out` when the machine halts in one step with output
`out`, and `Sum.inr w'` when it continues with word `w'`.  Iterating the
associated `machineStep` for `fuel` steps recovers `Markov.run fuel`. -/

def stepSum : Program ℕ → Word ℕ → Word ℕ ⊕ Word ℕ
  | [], w => .inl w
  | r :: rs, w =>
    match rewriteFirst? r.lhs r.rhs w with
    | none => stepSum rs w
    | some w' => if r.terminal then .inl w' else .inr w'

theorem stepSum_eq_step (p : Program ℕ) (w : Word ℕ) :
    stepSum p w
      = match step p w with
        | .halt v => .inl v
        | .next v => .inr v := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [stepSum, step]
    cases rewriteFirst? r.lhs r.rhs w with
    | none => exact ih
    | some w' => cases r.terminal <;> rfl

def machineStep (p : Program ℕ) : Word ℕ ⊕ Word ℕ → Word ℕ ⊕ Word ℕ
  | .inl v => .inl v
  | .inr w => stepSum p w

theorem machineStep_iterate_inl (p : Program ℕ) (v : Word ℕ) :
    ∀ k, (machineStep p)^[k] (.inl v) = .inl v
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    exact machineStep_iterate_inl p v k

/-- Fuel-indexed iteration, as a function of `(fuel, w)`. -/
def iterMachine (p : Program ℕ) (fuel : ℕ) (w : Word ℕ) : Word ℕ ⊕ Word ℕ :=
  (machineStep p)^[fuel] (.inr w)

theorem run_iff_iterate (p : Program ℕ) :
    ∀ (fuel : ℕ) (w v : Word ℕ),
      run fuel p w = some v ↔ iterMachine p fuel w = .inl v
  | 0, w, v => by simp [run, iterMachine]
  | fuel + 1, w, v => by
    simp only [iterMachine, Function.iterate_succ_apply]
    have hms : machineStep p (Sum.inr w) = stepSum p w := rfl
    rw [hms, stepSum_eq_step]
    simp only [run]
    cases step p w with
    | halt out =>
      rw [machineStep_iterate_inl p out fuel]
      simp
    | next w' => exact run_iff_iterate p fuel w' v

/-! ## The rewriting core is primitive recursive -/

/-- `rewriteFirst?` re-expressed through `List.recOn` with a `take`-equation
guard, the exact shape accepted by `Primrec.list_rec`. -/
def rewriteAux (l r : Word ℕ) (w : Word ℕ) : Option (Word ℕ) :=
  List.recOn w (if l = [] then some r else none) fun b tl IH =>
    if (b :: tl).take l.length = l then some (r ++ (b :: tl).drop l.length)
    else IH.map (b :: ·)

theorem rewriteAux_eq (l r : Word ℕ) :
    ∀ w, rewriteAux l r w = rewriteFirst? l r w
  | [] => by cases l <;> rfl
  | b :: tl => by
    show (if (b :: tl).take l.length = l then
            some (r ++ (b :: tl).drop l.length)
          else (rewriteAux l r tl).map (b :: ·)) = _
    rw [rewriteAux_eq l r tl]
    by_cases h : startsWith l (b :: tl) = true
    · rw [if_pos ((startsWith_eq_true_iff l (b :: tl)).mp h)]
      simp only [rewriteFirst?]
      rw [if_pos h]
    · rw [if_neg (fun hc => h ((startsWith_eq_true_iff l (b :: tl)).mpr hc))]
      simp only [rewriteFirst?]
      rw [if_neg h]
      cases rewriteFirst? l r tl with
      | none => rfl
      | some t => rfl

theorem rewriteAux_primrec (l r : Word ℕ) : Primrec (rewriteAux l r) := by
  have hcons :
      Primrec fun q : Word ℕ × ℕ × Word ℕ × Option (Word ℕ) =>
        q.2.1 :: q.2.2.1 :=
    Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hcond :
      PrimrecPred fun q : Word ℕ × ℕ × Word ℕ × Option (Word ℕ) =>
        (q.2.1 :: q.2.2.1).take l.length = l :=
    Primrec.eq.comp
      (Primrec.list_take.comp (Primrec.const l.length) hcons)
      (Primrec.const l)
  have hthen :
      Primrec fun q : Word ℕ × ℕ × Word ℕ × Option (Word ℕ) =>
        (some (r ++ (q.2.1 :: q.2.2.1).drop l.length) : Option (Word ℕ)) :=
    Primrec.option_some.comp
      (Primrec.list_append.comp (Primrec.const r)
        (Primrec.list_drop.comp (Primrec.const l.length) hcons))
  have helse :
      Primrec fun q : Word ℕ × ℕ × Word ℕ × Option (Word ℕ) =>
        q.2.2.2.map (q.2.1 :: ·) :=
    Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
  have h := Primrec.list_rec (Primrec.id (α := Word ℕ))
    (Primrec.const (if l = [] then some r else none))
    (Primrec.ite hcond hthen helse).to₂
  exact h.of_eq fun w => rfl

theorem rewriteFirst?_primrec (l r : Word ℕ) : Primrec (rewriteFirst? l r) :=
  (rewriteAux_primrec l r).of_eq (rewriteAux_eq l r)

theorem stepSum_primrec : ∀ p : Program ℕ, Primrec (stepSum p)
  | [] => Primrec.sumInl
  | r :: rs => by
    have hbranch :
        Primrec fun w' : Word ℕ =>
          if r.terminal then (Sum.inl w' : Word ℕ ⊕ Word ℕ) else Sum.inr w' := by
      cases r.terminal with
      | true => simpa using (Primrec.sumInl : Primrec (@Sum.inl (Word ℕ) (Word ℕ)))
      | false => simpa using (Primrec.sumInr : Primrec (@Sum.inr (Word ℕ) (Word ℕ)))
    have h := Primrec.option_casesOn (rewriteFirst?_primrec r.lhs r.rhs)
      (stepSum_primrec rs) (hbranch.comp Primrec.snd).to₂
    exact h.of_eq fun w => by
      cases hrw : rewriteFirst? r.lhs r.rhs w <;> simp [stepSum, hrw]

theorem machineStep_primrec (p : Program ℕ) : Primrec (machineStep p) := by
  have h := Primrec.sumCasesOn (Primrec.id (α := Word ℕ ⊕ Word ℕ))
    (Primrec.sumInl.comp Primrec.snd).to₂
    ((stepSum_primrec p).comp Primrec.snd).to₂
  exact h.of_eq fun s => by cases s <;> rfl

private theorem rec_eq_iterate {σ : Type} (F : σ → σ) (x : σ) :
    ∀ n : ℕ, (Nat.rec x (fun _ IH => F IH) n : σ) = F^[n] x
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact congrArg F (rec_eq_iterate F x n)

theorem iterMachine_primrec (p : Program ℕ) : Primrec₂ (iterMachine p) := by
  have h := Primrec.nat_rec' (Primrec.fst (α := ℕ) (β := Word ℕ))
    (Primrec.sumInr.comp Primrec.snd)
    ((machineStep_primrec p).comp (Primrec.snd.comp Primrec.snd)).to₂
  exact (h.of_eq fun a => by
    simpa [iterMachine] using rec_eq_iterate (machineStep p) (Sum.inr a.2) a.1).to₂

/-! ## Unary coding is primitive recursive -/

theorem unary_zero : unary 0 = [] := rfl

theorem unary_succ (n : ℕ) : unary (n + 1) = 0 :: unary n := rfl

theorem unary_primrec : Primrec unary := by
  have h := Primrec.nat_rec' (Primrec.id (α := ℕ))
    (Primrec.const ([] : Word ℕ))
    (Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simpa [unary_succ] using congrArg (0 :: ·) ih

theorem decodeUnary?_nil : decodeUnary? [] = some 0 := rfl

theorem decodeUnary?_cons (a : ℕ) (w : Word ℕ) :
    decodeUnary? (a :: w)
      = if a = 0 then (decodeUnary? w).map Nat.succ else none := rfl

theorem decodeUnary?_unary : ∀ m : ℕ, decodeUnary? (unary m) = some m
  | 0 => rfl
  | m + 1 => by
    rw [unary_succ, decodeUnary?_cons, if_pos rfl, decodeUnary?_unary m]
    rfl

theorem decodeUnary?_eq_some :
    ∀ {w : Word ℕ} {m : ℕ}, decodeUnary? w = some m → w = unary m := by
  intro w
  induction w with
  | nil =>
    intro m h
    rw [decodeUnary?_nil] at h
    cases Option.some.inj h
    rfl
  | cons a w ih =>
    intro m h
    rw [decodeUnary?_cons] at h
    by_cases ha : a = 0
    · rw [if_pos ha] at h
      cases hd : decodeUnary? w with
      | none =>
        rw [hd] at h
        exact absurd h (by simp)
      | some m' =>
        rw [hd] at h
        have hm : m'.succ = m := Option.some.inj h
        subst ha
        rw [ih hd, ← hm, ← unary_succ]
    · rw [if_neg ha] at h
      exact absurd h (by simp)

theorem decodeUnary?_primrec : Primrec decodeUnary? := by
  have h := Primrec.list_foldr (Primrec.id (α := Word ℕ))
    (Primrec.const (some 0 : Option ℕ))
    (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.option_map (Primrec.snd.comp Primrec.snd)
        (Primrec.succ.comp Primrec.snd).to₂)
      (Primrec.const none)).to₂
  exact h.of_eq fun w => rfl

/-! ## Unbounded search over fuel -/

/-- One dovetailing probe: run for `fuel` steps on unary input `n` and try to
decode the output.  Monotone in `fuel`, so `Nat.rfindOpt` applies. -/
def gOpt (p : Program ℕ) (n fuel : ℕ) : Option ℕ :=
  match iterMachine p fuel (unary n) with
  | .inl v => decodeUnary? v
  | .inr _ => none

theorem gOpt_primrec (p : Program ℕ) : Primrec₂ (gOpt p) := by
  have h := Primrec.sumCasesOn
    ((iterMachine_primrec p).comp Primrec.snd (unary_primrec.comp Primrec.fst))
    ((decodeUnary?_primrec.comp Primrec.snd).to₂)
    (Primrec.const (none : Option ℕ)).to₂
  have h2 : Primrec fun q : ℕ × ℕ => gOpt p q.1 q.2 :=
    h.of_eq fun q => by
      cases hi : iterMachine p q.2 (unary q.1) <;> simp [gOpt, hi]
  exact h2.to₂

theorem gOpt_eq (p : Program ℕ) (n fuel : ℕ) :
    gOpt p n fuel = (run fuel p (unary n)).bind decodeUnary? := by
  cases hr : run fuel p (unary n) with
  | some v =>
    have hi := (run_iff_iterate p fuel (unary n) v).mp hr
    simp [gOpt, hi]
  | none =>
    cases hi : iterMachine p fuel (unary n) with
    | inl v =>
      have hrun := (run_iff_iterate p fuel (unary n) v).mpr hi
      rw [hr] at hrun
      simp at hrun
    | inr w' => simp [gOpt, hi]

theorem gOpt_mono (p : Program ℕ) (n : ℕ) :
    ∀ {a i j : ℕ}, i ≤ j → a ∈ gOpt p n i → a ∈ gOpt p n j := by
  intro a i j hij ha
  rw [Option.mem_def, gOpt_eq] at ha ⊢
  cases hr : run i p (unary n) with
  | none =>
    rw [hr] at ha
    simp at ha
  | some v =>
    rw [run_mono hij hr]
    rw [hr] at ha
    exact ha

/-- The partial function extracted from a Markov program over `ℕ` by
unbounded search over the fuel parameter. -/
def fromMarkov (p : Program ℕ) : NatPFun :=
  fun n => Nat.rfindOpt (gOpt p n)

theorem mem_fromMarkov {p : Program ℕ} {n m : ℕ} :
    m ∈ fromMarkov p n ↔ Outputs p (unary n) (unary m) := by
  have hmono : ∀ {a i j : ℕ}, i ≤ j → a ∈ gOpt p n i → a ∈ gOpt p n j :=
    fun h => gOpt_mono p n h
  show m ∈ Nat.rfindOpt (gOpt p n) ↔ _
  rw [Nat.rfindOpt_mono hmono]
  constructor
  · rintro ⟨fuel, hf⟩
    rw [Option.mem_def, gOpt_eq] at hf
    cases hr : run fuel p (unary n) with
    | none =>
      rw [hr] at hf
      exact absurd hf (by simp)
    | some v =>
      rw [hr] at hf
      have hv : decodeUnary? v = some m := hf
      exact ⟨fuel, decodeUnary?_eq_some hv ▸ hr⟩
  · rintro ⟨fuel, hr⟩
    refine ⟨fuel, ?_⟩
    rw [Option.mem_def, gOpt_eq, hr]
    exact decodeUnary?_unary m

theorem fromMarkov_partrec (p : Program ℕ) : Nat.Partrec (fromMarkov p) := by
  have hcomp : Computable₂ (gOpt p) := (gOpt_primrec p).to_comp
  exact Partrec.nat_iff.mp (Partrec.rfindOpt hcomp)

end MarkovToPartrec

open MarkovToPartrec in
/-- **Markov normal algorithms compute only partial recursive functions.**

Any `f : ℕ →. ℕ` computed in unary by a normal algorithm over a finite
alphabet is `Nat.Partrec`. -/
theorem markov_to_partrec {f : NatPFun} (hf : MarkovComputes f) :
    Nat.Partrec f := by
  obtain ⟨k, p, hp⟩ := hf
  have hval : ∀ ⦃x y : Fin (k + 1)⦄, Fin.val x = Fin.val y → x = y :=
    fun _ _ h => Fin.ext h
  have hmap : ∀ j : ℕ,
      (List.replicate j (0 : Fin (k + 1))).map Fin.val = unary j := by
    intro j
    simp [unary, List.map_replicate]
  have key : f = fromMarkov (relabel Fin.val p) := by
    apply PFun.ext
    intro n m
    rw [hp n m, mem_fromMarkov, ← hmap n, ← hmap m,
      outputs_map_iff hval p _ _]
  rw [key]
  exact fromMarkov_partrec (relabel Fin.val p)

/-- The compilation direction: every partial recursive function is computed by
some Markov normal algorithm over a finite alphabet.

Stated here as a `Prop` so that this file stays independent of the machinery
that proves it.  **It is proved twice**: in `Models/PartrecMarkovFinal.lean` as
`partrecToMarkovStatement`, by machine simulation, and independently in
`Models/DetlovsMarkov.lean` as `detlovs_partrecToMarkovStatement`, by a
direct constructor induction over `Nat.Partrec'` with no machine model
(`Models/Detlovs*.lean`).  The machine-simulation route is: compile `f` to
a `Turing.ToPartrec.Code`
consuming `List.replicate n 1` and producing `List.replicate m 0`
(`Models/ReplicateCode.lean`), run it through Mathlib's
`Partrec → TM2 → TM1 → TM0` chain, simulate the resulting TM0 machine by a
normal algorithm (`Models/MarkovTM0.lean`, `Models/MarkovTM0Support.lean`),
wrap that simulation in a Markov-level encoder and decoder converting unary
words to and from the machine's tape encoding (`Models/PartrecIOWrap.lean`,
`Models/PartrecDecoder.lean`), glue the three phases into one ordered rule list
(`Models/PartrecGlue.lean`), and finally transport into `Fin (k+1)` with
`Markov.relabel` via `Markov.exists_flatten_unary_strict`. -/
def PartrecToMarkovStatement : Prop :=
  ∀ f : NatPFun, Nat.Partrec f → MarkovComputes f

/-- The compilation direction is the only missing ingredient: together with
`markov_to_partrec` it upgrades Markov normal algorithms to a completed
spoke of the equivalence graph.  Applied in `Models/PartrecMarkovFinal.lean`
to produce `markovSpoke : PartrecSpoke MarkovComputes`. -/
theorem markovSpoke_of_partrecToMarkov (h : PartrecToMarkovStatement) :
    PartrecSpoke MarkovComputes :=
  ⟨fun {f} => ⟨markov_to_partrec, h f⟩⟩

end ComputabilityEquivalence
