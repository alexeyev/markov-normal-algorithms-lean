import ComputabilityEquivalence.Models.MarkovTM0

/-!
# `TM0 → Markov`: the converse (completeness / non-halting transport)

`Models/MarkovTM0.lean` proves only the *forward* direction of the simulation: if the source
`TM0` machine halts, the compiled normal algorithm `sim M` halts with the corresponding output
(`tm0_simulated_by_markov`). `MarkovComputes f` (`ComputabilityEquivalence/MarkovPartrec.lean`)
is an **iff**, so closing the `Nat.Partrec → Markov` direction needs the converse too: if the
Markov program halts (produces *any* output) starting from the encoded initial configuration,
the source machine halts. Equivalently, by contraposition: if the source machine never halts,
the compiled Markov program never produces any output from the encoded initial configuration.
This file supplies that converse.

## Why this is not free from determinism alone

`step (sim M) : Word (Sym Γ Λ) → StepResult (Sym Γ Λ)` is a **total, deterministic function**
(`Markov.step`), so there is no *nondeterministic* "alternate path to a halt" to rule out —
from any word there is only ever one next word. What still needs proving is that this
deterministic orbit, started from an encoding of a `TM0` configuration, tracks the `TM0`
machine's own orbit *exactly*, in both directions: every `sim M` production that can ever fire
on such a word corresponds to a genuine `TM0` transition (or the blank-materialisation stutter),
and — the fact `Models/MarkovTM0.lean` never needed, since it only ever starts from an *already
known* transition and shows the simulation *can* take the matching step — no *other* production
of `sim M` fires instead when the source machine is done. That second fact is exactly what
`step_halt_cons`/`step_write`/`step_moveRight`/`step_moveRight_boundary`/
`step_moveLeft_interior`/`step_moveLeft_boundary`/`step_blank` already give, read *together* as
an **exhaustive** case split on `M q (head of the encoded configuration)`. This file's new
content is: (a) the one missing single-step `Cfg` bridge (`step_moveRight_boundary`'s `TM0`-side
partner — every other instruction already has one in `Models/MarkovTM0.lean`), and (b) the
induction assembling that exhaustive reading into a transport of Markov runs back to `TM0` runs.
-/

namespace ComputabilityEquivalence.MarkovTM0

open Turing
open ComputabilityEquivalence.Markov

variable {Γ Λ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
  [Inhabited Λ]

/-! ## A trailing-blank tape fact, extracted from `halt_bridge`'s inline proof -/

open Turing in
/-- The tape `mk₂ L []` and `mk₂ L [default]` are the same tape (a trailing blank does not
change the underlying `ListBlank`). -/
theorem mk2_nil_eq_default (L : List Γ) :
    Tape.mk₂ L ([] : List Γ) = Tape.mk₂ L [(default : Γ)] := by
  show Tape.mk' (ListBlank.mk L) (ListBlank.mk ([] : List Γ))
      = Tape.mk' (ListBlank.mk L) (ListBlank.mk [(default : Γ)])
  congr 1
  apply Quotient.sound'
  exact Or.inl ⟨1, rfl⟩

/-! ## The missing single-step `Cfg` bridge: move-right at the right boundary

Every other instruction (`write`, `move right` interior, `move left` interior/boundary) already
has a combined `TM0.step`/Markov `step` bridge in `Models/MarkovTM0.lean`
(`cfg_step_write`/`cfg_step_moveRight`/`cfg_step_moveLeft_interior`/`cfg_step_moveLeft_boundary`).
The forward direction never needed the boundary move-right case packaged this way (it only used
`step_moveRight_boundary`, the Markov-side half, directly); the converse needs the `TM0`-side
partner too. -/

open Turing in
theorem mk2_moveRight_boundary (L : List Γ) (s : Γ) :
    (Tape.mk₂ L ([s] : List Γ)).move Dir.right = Tape.mk₂ (s :: L) [] := by
  show (Tape.mk' (ListBlank.mk L) (ListBlank.mk [s])).move Dir.right
      = Tape.mk' (ListBlank.mk (s :: L)) (ListBlank.mk ([] : List Γ))
  rw [Tape.move_right_mk']
  rw [← ListBlank.cons_mk s L, ← ListBlank.cons_mk s, ListBlank.head_cons, ListBlank.tail_cons]

open Turing in
theorem cfg_step_moveRight_boundary (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ) (s : Γ)
    (hM : M q s = some (q', .move Dir.right)) :
    TM0.step M ⟨q, Tape.mk₂ L [s]⟩ = some ⟨q', Tape.mk₂ (s :: L) []⟩ ∧
    step (sim M) (encodeCfg q L [s]) = .next (encodeCfg q' (s :: L) []) := by
  refine ⟨?_, step_moveRight_boundary M L q q' s hM⟩
  show (M q (Tape.mk₂ L [s]).head).map _ = _
  rw [mk2_head_cons, hM]
  simp only [Option.map_some, mk2_moveRight_boundary]

/-! ## Dispatch: a genuine `TM0` step on a written head cell, packaged uniformly

Given `M q s = some (q', act)` (head reads a written symbol `s`, not a blank), exactly one of
the four instruction lemmas above applies, according to `act` and whether the neighbour it
consults (`L` for move-left, `R'` for move-right) is empty. This packages the whole 5-way case
split into one existential, which is what the main induction below actually consumes. -/

open Turing in
theorem cfg_step_dispatch (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ) (s : Γ) (R' : List Γ)
    (act : TM0.Stmt Γ) (hM : M q s = some (q', act)) :
    ∃ (c'' : TM0.Cfg Γ Λ) (w'' : Word (Sym Γ Λ)),
      TM0.step M ⟨q, Tape.mk₂ L (s :: R')⟩ = some c'' ∧
      step (sim M) (encodeCfg q L (s :: R')) = .next w'' ∧
      EncCfg c'' w'' := by
  rcases act with d | a
  · rcases d with _ | _
    · -- move left
      cases L with
      | nil =>
        exact ⟨⟨q', Tape.mk₂ [] ((default : Γ) :: s :: R')⟩,
          encodeCfg q' [] ((default : Γ) :: s :: R'),
          (cfg_step_moveLeft_boundary M q q' s R' hM).1,
          (cfg_step_moveLeft_boundary M q q' s R' hM).2,
          [], (default : Γ) :: s :: R', rfl, rfl⟩
      | cons x L' =>
        exact ⟨⟨q', Tape.mk₂ L' (x :: s :: R')⟩,
          encodeCfg q' L' (x :: s :: R'),
          (cfg_step_moveLeft_interior M L' q q' x s R' hM).1,
          (cfg_step_moveLeft_interior M L' q q' x s R' hM).2,
          L', x :: s :: R', rfl, rfl⟩
    · -- move right
      cases R' with
      | nil =>
        exact ⟨⟨q', Tape.mk₂ (s :: L) []⟩, encodeCfg q' (s :: L) [],
          (cfg_step_moveRight_boundary M L q q' s hM).1,
          (cfg_step_moveRight_boundary M L q q' s hM).2,
          s :: L, [], rfl, rfl⟩
      | cons t R'' =>
        exact ⟨⟨q', Tape.mk₂ (s :: L) (t :: R'')⟩, encodeCfg q' (s :: L) (t :: R''),
          (cfg_step_moveRight M L q q' s t R'' hM).1,
          (cfg_step_moveRight M L q q' s t R'' hM).2,
          s :: L, t :: R'', rfl, rfl⟩
  · -- write
    exact ⟨⟨q', Tape.mk₂ L (a :: R')⟩, encodeCfg q' L (a :: R'),
      (cfg_step_write M L q q' s a R' hM).1,
      (cfg_step_write M L q q' s a R' hM).2,
      L, a :: R', rfl, rfl⟩

/-! ## The main transport, by induction on the Markov run's fuel -/

open Turing in
/-- **The converse to `Models/MarkovTM0.lean`'s simulation.** If the simulation started from an
encoding `w` of `c` produces `v` within `fuel` steps, some `TM0`-reachable configuration `d`
from `c` is `M`-halting, and `d` is itself encoded by `v`. -/
theorem exists_tm0_halt_of_run (M : TM0.Machine Γ Λ) :
    ∀ (fuel : ℕ) (c : TM0.Cfg Γ Λ) (w v : Word (Sym Γ Λ)), EncCfg c w →
      run fuel (sim M) w = some v →
      ∃ d : TM0.Cfg Γ Λ, TM0.Reaches M c d ∧ TM0.step M d = none ∧ EncCfg d v
  | 0, _, _, _, _, hrun => absurd hrun (by simp [run])
  | fuel + 1, c, w, v, henc, hrun => by
      obtain ⟨L, R, hTape, hw⟩ := henc
      obtain ⟨q, T⟩ := c
      simp only at hTape
      subst hTape
      subst hw
      cases R with
      | nil =>
        have hstep : step (sim M) (encodeCfg q L ([] : List Γ))
            = .next (encodeCfg q L [(default : Γ)]) := step_blank M L q
        have hrun' : run fuel (sim M) (encodeCfg q L [(default : Γ)]) = some v := by
          rwa [show run (fuel + 1) (sim M) (encodeCfg q L ([] : List Γ))
              = run fuel (sim M) (encodeCfg q L [(default : Γ)]) by
            simp only [run, hstep]] at hrun
        have henc' : EncCfg (⟨q, Tape.mk₂ L ([] : List Γ)⟩ : TM0.Cfg Γ Λ)
            (encodeCfg q L [(default : Γ)]) :=
          ⟨L, [(default : Γ)], mk2_nil_eq_default L, rfl⟩
        exact exists_tm0_halt_of_run M fuel _ _ v henc' hrun'
      | cons s R' =>
        rcases hMv : M q s with _ | ⟨q', act⟩
        · -- halting entry: no rule fires, the word is terminal
          have hstepEq : step (sim M) (encodeCfg q L (s :: R'))
              = .halt (encodeCfg q L (s :: R')) := step_halt_cons M L q s R' hMv
          have hv : v = encodeCfg q L (s :: R') := by
            have hrun2 : run (fuel + 1) (sim M) (encodeCfg q L (s :: R'))
                = some (encodeCfg q L (s :: R')) := by simp only [run, hstepEq]
            rw [hrun2] at hrun
            exact (Option.some.injEq _ _).mp hrun.symm
          have hMc : TM0.step M ⟨q, Tape.mk₂ L (s :: R')⟩ = none := by
            show (M q (Tape.mk₂ L (s :: R')).head).map _ = _
            rw [mk2_head_cons, hMv]; rfl
          exact ⟨⟨q, Tape.mk₂ L (s :: R')⟩, Relation.ReflTransGen.refl, hMc,
            hv ▸ ⟨L, s :: R', rfl, rfl⟩⟩
        · -- genuine step: exactly one production fires, matching `M q s`
          obtain ⟨c'', w'', hTM0, hMarkov, hEnc''⟩ :=
            cfg_step_dispatch M L q q' s R' act hMv
          have hrun' : run fuel (sim M) w'' = some v := by
            rwa [show run (fuel + 1) (sim M) (encodeCfg q L (s :: R')) = run fuel (sim M) w'' by
              simp only [run, hMarkov]] at hrun
          obtain ⟨d, hReach, hHalt, hEncd⟩ := exists_tm0_halt_of_run M fuel c'' w'' v hEnc'' hrun'
          exact ⟨d, Relation.ReflTransGen.head hTM0 hReach, hHalt, hEncd⟩

/-- `exists_tm0_halt_of_run` at the level of `Outputs`. -/
theorem exists_tm0_halt_of_outputs (M : TM0.Machine Γ Λ) {c : TM0.Cfg Γ Λ}
    {w v : Word (Sym Γ Λ)} (henc : EncCfg c w) (hout : Outputs (sim M) w v) :
    ∃ d : TM0.Cfg Γ Λ, TM0.Reaches M c d ∧ TM0.step M d = none ∧ EncCfg d v := by
  obtain ⟨fuel, hrun⟩ := hout
  exact exists_tm0_halt_of_run M fuel c w v henc hrun

/-! ## Capstone: completeness / non-halting transport -/

open Turing in
/-- **Completeness — the converse to `tm0_simulated_by_markov`.** If the simulation started
from the encoding of `M`'s initial configuration on `l` ever produces *any* output `v`, then `v`
itself encodes a genuine halting configuration of `M`, whose tape right-list (as a `ListBlank`)
is a genuine value of `TM0.eval M l` — i.e. `TM0.eval M l` is defined. Contrapositive: if `M`
does not halt on `l` (`TM0.eval M l` has empty `Part`-domain), the simulation never produces any
output from the encoded initial configuration. -/
theorem tm0_eval_dom_of_markov_outputs (M : TM0.Machine Γ Λ) (l : List Γ)
    (v : Word (Sym Γ Λ)) (hout : Outputs (sim M) (encodeCfg (default : Λ) [] l) v) :
    ∃ (q : Λ) (L R : List Γ), v = encodeCfg q L R ∧ ListBlank.mk R ∈ TM0.eval M l := by
  obtain ⟨d, hReach, hHalt, hEncd⟩ :=
    exists_tm0_halt_of_outputs M (encCfg_init l) hout
  obtain ⟨L, R, hTape, hv⟩ := hEncd
  refine ⟨d.q, L, R, hv, ?_⟩
  show ListBlank.mk R ∈ TM0.eval M l
  unfold TM0.eval
  rw [Part.mem_map_iff]
  refine ⟨d, ?_, ?_⟩
  · rw [StateTransition.mem_eval]; exact ⟨hReach, hHalt⟩
  · show d.Tape.right₀ = ListBlank.mk R
    rw [hTape]
    show (Tape.mk' (ListBlank.mk L) (ListBlank.mk R)).right₀ = ListBlank.mk R
    rw [Tape.mk'_right₀]

end ComputabilityEquivalence.MarkovTM0
