import ComputabilityEquivalence.Models.MarkovTM0

/-!
# `TM0 → Markov` for support-bounded (infinite-label) machines

`MarkovTM0.tm0_simulated_by_markov` proves the `TM0 → Markov` simulation for
machines with a **finite** label type `Λ` (the production list is enumerated
over `Finset.univ`).  The machine produced by the Mathlib chain
`Partrec → TM2 → TM1 → TM0`, however, has an *infinite* label type
`Λ' = Option (TM1.Stmt …) × σ` that is only **`Supports`-bounded** to a finite
`Finset` of reachable labels (the "`Fintype Λ`
obstacle").

This file discharges that obstacle by the recommended route (option 1): relabel
the machine onto the finite subtype `↥S` of its support.  The alphabet `Γ` is
left untouched (the relabelling is the identity on tape symbols), so no
`Tape.map` bookkeeping is needed; the state map is `toSupport`, the identity on
`S` and the initial state off `S`.

* `restrictToSupport M S hdef` — the machine over the finite label type `↥S`.
* `restrict_respects` — `Turing.Respects (TM0.step M) (TM0.step (restrict …))`
  under the refinement `a.q ∈ S ∧ b = ⟨toSupport a.q, a.Tape⟩`.
* `eval_restrict_of_mem` — `out ∈ TM0.eval M l → out ∈ TM0.eval (restrict …) l`.
* `tm0_supportBounded_simulated_by_markov` — the capstone: a halting run of any
  support-bounded machine is a Markov `Outputs` of `sim (restrict …)`, over the
  **finite** alphabet `Sym Γ ↥S`.

Everything is kernel-checked with no `sorry` and no new `axiom`s.
-/

namespace ComputabilityEquivalence.MarkovTM0

open Turing
open ComputabilityEquivalence.Markov

section Support

variable {Γ : Type} {Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ]

/-- Send a label into the finite support subtype `↥S`: the identity on `S`, and
the (in-support) initial state `default` off `S`. -/
def toSupport (S : Finset Λ) (hdef : (default : Λ) ∈ S) (q : Λ) : {x // x ∈ S} :=
  if h : q ∈ S then ⟨q, h⟩ else ⟨default, hdef⟩

@[simp] theorem toSupport_val_of_mem (S : Finset Λ) (hdef : (default : Λ) ∈ S)
    {q : Λ} (hq : q ∈ S) : (toSupport S hdef q : Λ) = q := by
  simp [toSupport, hq]

@[simp] theorem toSupport_default (S : Finset Λ) (hdef : (default : Λ) ∈ S) :
    toSupport S hdef (default : Λ) = ⟨default, hdef⟩ := by
  simp [toSupport, hdef]

/-- The machine `M` relabelled onto the finite subtype `↥S` of its support.
The tape alphabet is unchanged; only the state is coerced by `toSupport`. -/
def restrictToSupport (M : TM0.Machine Γ Λ) (S : Finset Λ) (hdef : (default : Λ) ∈ S) :
    {x // x ∈ S} → Γ → Option ({x // x ∈ S} × TM0.Stmt Γ) :=
  fun q a => (M q.1 a).map (fun p => (toSupport S hdef p.1, p.2))

variable (M : TM0.Machine Γ Λ) (S : Finset Λ) (hdef : (default : Λ) ∈ S)

/-- The refinement relating a source configuration to its relabelled image
(`Cfg` needs only `[Inhabited Γ]`, so no `Inhabited ↥S` instance is required to
state it). -/
def SupportTr : TM0.Cfg Γ Λ → TM0.Cfg Γ {x // x ∈ S} → Prop :=
  fun a b => a.q ∈ S ∧ b.q = toSupport S hdef a.q ∧ b.Tape = a.Tape

/-- One-step computation lemma: on a supported state, the restricted machine's
step is the source machine's step with the successor state relabelled by
`toSupport` (the tape is untouched).  This is where the alphabet-identity pays
off — both sides carry the *same* `Tape` action. -/
theorem step_restrict_eq (hq : q ∈ S) (T : Turing.Tape Γ) :
    letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
    TM0.step (restrictToSupport M S hdef) ⟨toSupport S hdef q, T⟩
      = (TM0.step M ⟨q, T⟩).map (fun c => ⟨toSupport S hdef c.q, c.Tape⟩) := by
  letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
  simp only [TM0.step, restrictToSupport, toSupport_val_of_mem S hdef hq,
    Option.map_map]
  cases M q T.1 with
  | none => rfl
  | some p => obtain ⟨q', a⟩ := p; cases a <;> rfl

/-- `TM0.step` refines through `SupportTr`: whenever the source machine steps
(or halts) from a supported configuration, the relabelled machine mirrors it in
exactly one (respectively zero) steps.  Follows from `step_restrict_eq`. -/
theorem restrict_respects (hsupp : TM0.Supports M (S : Set Λ)) :
    letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
    StateTransition.Respects (TM0.step M) (TM0.step (restrictToSupport M S hdef))
      (SupportTr S hdef) := by
  letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
  intro a₁ a₂ htr
  obtain ⟨q, T⟩ := a₁
  obtain ⟨qs, T2⟩ := a₂
  obtain ⟨hq, hq2, hT⟩ := htr
  simp only at hq2 hT
  subst hq2; subst hT
  cases hstep : TM0.step M ⟨q, T2⟩ with
  | none =>
    show TM0.step (restrictToSupport M S hdef) ⟨toSupport S hdef q, T2⟩ = none
    rw [step_restrict_eq M S hdef hq, hstep]; rfl
  | some c =>
    refine ⟨⟨toSupport S hdef c.q, c.Tape⟩, ⟨?_, rfl, rfl⟩, ?_⟩
    · exact TM0.step_supports M hsupp (Option.mem_def.mpr hstep) (Finset.mem_coe.mpr hq)
    · apply Relation.TransGen.single
      show TM0.step (restrictToSupport M S hdef) ⟨toSupport S hdef q, T2⟩ = _
      rw [step_restrict_eq M S hdef hq, hstep]; rfl

/-- Eval transfer: an output of the original machine is an output of the
support-restricted (finite-label) machine on the same input. -/
theorem eval_restrict_of_mem (hsupp : TM0.Supports M (S : Set Λ))
    (l : List Γ) (out : ListBlank Γ) (hout : out ∈ TM0.eval M l) :
    letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
    out ∈ TM0.eval (restrictToSupport M S hdef) l := by
  letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
  rw [TM0.eval, Part.mem_map_iff] at hout
  obtain ⟨c, hc, hcout⟩ := hout
  have haa : SupportTr S hdef (TM0.init l) (TM0.init l) := by
    refine ⟨hdef, ?_, rfl⟩
    exact (toSupport_default S hdef).symm
  obtain ⟨c', htr', hc'⟩ :=
    StateTransition.tr_eval (restrict_respects M S hdef hsupp) haa hc
  rw [TM0.eval, Part.mem_map_iff]
  exact ⟨c', hc', by rw [← hcout, htr'.2.2]⟩

/-- Reverse one-step projection: a step of the restricted machine projects (by taking the
label's underlying value) to a step of the source machine.  Under `Supports`, the successor's
`toSupport` relabelling is the identity on its value, so the projection is exact — same tape,
same underlying label. -/
theorem step_restrict_rev (hsupp : TM0.Supports M (S : Set Λ)) :
    letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
    ∀ (c c' : TM0.Cfg Γ {x // x ∈ S}),
      TM0.step (restrictToSupport M S hdef) c = some c' →
      TM0.step M ⟨c.q.1, c.Tape⟩ = some ⟨c'.q.1, c'.Tape⟩ := by
  letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
  rintro ⟨⟨q, hq⟩, T⟩ c' h
  have hts : toSupport S hdef q = ⟨q, hq⟩ :=
    Subtype.ext (toSupport_val_of_mem S hdef hq)
  rw [← hts] at h
  rw [step_restrict_eq M S hdef hq T] at h
  cases hstep : TM0.step M ⟨q, T⟩ with
  | none => rw [hstep] at h; exact absurd h (by simp)
  | some c₀ =>
    rw [hstep] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hq0 : c₀.q ∈ S := Finset.mem_coe.mp
      (TM0.step_supports M hsupp (Option.mem_def.mpr hstep) (Finset.mem_coe.mpr hq))
    show some c₀ = some (⟨(toSupport S hdef c₀.q).1, c₀.Tape⟩ : TM0.Cfg Γ Λ)
    rw [toSupport_val_of_mem S hdef hq0]

/-- Multi-step reverse projection: a run of the restricted machine projects to a run of the
source machine. -/
theorem reaches_restrict_rev (hsupp : TM0.Supports M (S : Set Λ)) :
    letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
    ∀ {c d : TM0.Cfg Γ {x // x ∈ S}},
      TM0.Reaches (restrictToSupport M S hdef) c d →
      TM0.Reaches M ⟨c.q.1, c.Tape⟩ ⟨d.q.1, d.Tape⟩ := by
  letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
  intro c d hcd
  induction hcd with
  | refl => exact Relation.ReflTransGen.refl
  | tail _hbd hstep ih =>
    exact Relation.ReflTransGen.tail ih
      (Option.mem_def.mpr (step_restrict_rev M S hdef hsupp _ _ (Option.mem_def.mp hstep)))

/-- Eval transfer, **reverse** direction: an output of the support-restricted (finite-label)
machine is an output of the original machine on the same input.  Together with
`eval_restrict_of_mem` this makes the restriction fully behaviour-preserving — the two
machines have the *same* `Part`-outputs, so halting transports in **both** directions.
This is the missing converse link that lets the completeness fact
`tm0_eval_dom_of_markov_outputs` (`Models/MarkovTM0Completeness.lean`), proved for the
restricted machine, transport back to the original support-bounded machine. -/
theorem eval_restrict_rev (hsupp : TM0.Supports M (S : Set Λ)) (l : List Γ) (out : ListBlank Γ) :
    letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
    out ∈ TM0.eval (restrictToSupport M S hdef) l → out ∈ TM0.eval M l := by
  letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
  intro hout
  simp only [TM0.eval, Part.mem_map_iff] at hout
  obtain ⟨d, hd, hdout⟩ := hout
  rw [StateTransition.mem_eval] at hd
  obtain ⟨hreach, hhalt⟩ := hd
  obtain ⟨⟨v, hv⟩, T⟩ := d
  have hreach' := reaches_restrict_rev M S hdef hsupp hreach
  have hhalt' : TM0.step M ⟨v, T⟩ = none := by
    have hts : toSupport S hdef v = ⟨v, hv⟩ :=
      Subtype.ext (toSupport_val_of_mem S hdef hv)
    rw [← hts] at hhalt
    rw [step_restrict_eq M S hdef hv T] at hhalt
    cases hstep : TM0.step M ⟨v, T⟩ with
    | none => rfl
    | some c₀ => rw [hstep] at hhalt; exact absurd hhalt (by simp)
  simp only [TM0.eval, Part.mem_map_iff]
  refine ⟨⟨v, T⟩, ?_, hdout⟩
  rw [StateTransition.mem_eval]
  exact ⟨hreach', hhalt'⟩

/-- **Capstone (support-bounded `TM0 → Markov`).**  For a machine `M` with
finite tape alphabet whose behaviour is confined to a finite `Finset S` of
labels (`TM0.Supports M ↑S`, `default ∈ S`), every halting run is a Markov
`Outputs` of `sim` applied to the relabelling of `M` onto the **finite** label
type `↥S`.  This removes the `Fintype Λ` obstacle: it applies to the
infinite-label, support-bounded machine produced by the Mathlib
`Partrec → TM2 → TM1 → TM0` chain. -/
theorem tm0_supportBounded_simulated_by_markov [Fintype Γ] [DecidableEq Γ]
    (hsupp : TM0.Supports M (S : Set Λ))
    (l : List Γ) (out : ListBlank Γ) (hout : out ∈ TM0.eval M l) :
    letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
    ∃ (q : {x // x ∈ S}) (L R : List Γ),
      out = ListBlank.mk R ∧
      Outputs (sim (restrictToSupport M S hdef))
        (encodeCfg default [] l) (encodeCfg q L R) := by
  letI : Inhabited {x // x ∈ S} := ⟨⟨default, hdef⟩⟩
  exact tm0_simulated_by_markov (restrictToSupport M S hdef) l out
    (eval_restrict_of_mem M S hdef hsupp l out hout)

end Support

/-! ## Non-vacuity regression on an infinite label type

The point of `tm0_supportBounded_simulated_by_markov` is that it needs **no**
`Fintype Λ`.  We exercise it on `Λ = ℕ` (infinite) with a one-element support
`{0}`, over the machine that halts immediately.  This is the exact shape of the
`Partrec`-derived machine (infinite label type, finite support) that the
finite-label capstone `tm0_simulated_by_markov` could not accept. -/

open Turing in
/-- The immediately-halting machine over the infinite label type `ℕ`. -/
def exampleInfiniteLabelMachine : TM0.Machine Bool ℕ := fun _ _ => none

open Turing in
theorem exampleInfiniteLabel_simulated (l : List Bool) (out : ListBlank Bool)
    (hout : out ∈ TM0.eval exampleInfiniteLabelMachine l) :
    letI : Inhabited {x // x ∈ ({0} : Finset ℕ)} := ⟨⟨default, by decide⟩⟩
    ∃ (q : {x // x ∈ ({0} : Finset ℕ)}) (L R : List Bool),
      out = ListBlank.mk R ∧
      Outputs (sim (restrictToSupport exampleInfiniteLabelMachine ({0} : Finset ℕ) (by decide)))
        (encodeCfg default [] l) (encodeCfg q L R) :=
  tm0_supportBounded_simulated_by_markov exampleInfiniteLabelMachine ({0} : Finset ℕ) (by decide)
    (by refine ⟨by decide, ?_⟩; intro q a q' s h _
        exact absurd h (by simp [exampleInfiniteLabelMachine])) l out hout

end ComputabilityEquivalence.MarkovTM0
