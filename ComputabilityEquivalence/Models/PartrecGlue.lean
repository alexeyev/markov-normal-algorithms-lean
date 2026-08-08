import ComputabilityEquivalence.Models.PartrecDecoder

/-!
# Gluing the encoder, the core simulation, and the decoder into one program

The last assembly step before `MarkovComputes f`: concatenate `PartrecIOWrap.lean`'s encoder,
a relabelled copy of the machine's own core simulation program (`MarkovTM0.sim`, applied to some
support-restricted machine), and `PartrecDecoder.lean`'s decoder, into a single `Program
(Λfull Λ1to0)`, and show the composite still reaches from `unary n` to `unary m` whenever the
core simulation does the corresponding machine-level work.

## Why the obvious ordering is wrong, twice

Markov algorithms dispatch by *ordered* priority: the first rule of the program whose left side
occurs in the current word fires.  So concatenation order is the whole design, and two rules here
have left sides so permissive that they must be placed against the grain of the phase order.

**The `encRuleE` hazard.** `encoderProg`'s fallback rule `encRuleE` has an *empty* left side, so
`rewriteFirst?_nil_lhs` makes it match literally every word.  It cannot simply be dropped: the
starting word of a `MarkovComputes` run is `List.replicate n tallyL`, which for `n = 0` is the
empty word, so no rule with a nonempty left side could get the computation started.  Left in its
original position (immediately after `encRuleD`) it would fire again the moment the core
simulation reached a stuck configuration, corrupting the output.  The fix is to relocate it to the
absolute end of the glued program.

**The `decStart` hazard (the mirror image).** `decStart`'s left side is the single letter
`Sum.inl Sym.end_` — the core alphabet's sentinel — which occurs in the encoder's own target word
and in every intermediate word of the core simulation.  So the decoder's bootstrap rule cannot
precede the core simulation either.

**Why the middle cannot simply be shown inert.**  An earlier draft of this file claimed the
relabelled core simulation and the decoder are both inert on every word arising during the encoder
run.  That claim is *false*: from the encoder's second step onward the word already carries
`Sum.inl` core letters (`prependBlock` alone contributes `Sum.inl Sym.end_` and
`Sum.inl (Sym.state default)`), which is exactly what `decStart` and several of `sim M`'s rules
match on.  What actually protects the encoder is not inertness but **priority**: every rule of
`firstFour` is anchored at `encM` or `encM'` (`pinnedBy_encMarkers_firstFour`), one of which is
present at every intermediate encoder word, and `step_append_left`'s value never depends on what
sits behind the applying prefix.  That is the content of
`firstFour_reaches_target` (`Models/PartrecIOWrap.lean`), which takes the entire trailing block as
a parameter.

**The interleaving.** Symmetrically, `decActive` (the decoder minus `decStart`) is *not* inert
during the core simulation's run — but it is pinned by `decM`/`decM'`, neither of which exists
before the bootstrap step, so it may safely be placed ahead of the core simulation.  And the core
simulation genuinely *does* match during decoder phase 1 (the word there still carries a
`Sum.inl (Sym.state q)` letter next to `Sum.inl (Sym.sym _)` cells), so `decActive` *must* be
placed ahead of it.  Hence the decoder is split across the core simulation:

  `firstFour ++ (decActive ++ (relabel Sum.inl coreSim ++ ([decStart] ++ [encRuleE])))`

Each of the five phases then lifts by a marker-discipline argument from `MarkovPosition.lean`
rather than by any inertness claim about a whole block. -/

namespace ComputabilityEquivalence

open Turing
open ComputabilityEquivalence.Markov
open ComputabilityEquivalence.MarkovTM0

variable {Λ1to0 : Type} [Fintype Λ1to0] [DecidableEq Λ1to0] [Inhabited Λ1to0]

/-! ## Generic facts about `MarkovTM0.sim`

Every rule of `sim M`, for *any* machine `M`, is non-terminal (`MarkovTM0.mk` always sets
`terminal := false`) and has a nonempty left side (`mem_sim_shape`'s five cases are all built from
an explicit `state`-anchored list of length two or three). These hold regardless of what `M`'s
transition function actually computes, so they apply equally to a support-restricted machine. -/

theorem sim_rules_terminal_false {Γ Λ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]
    [Fintype Λ] [DecidableEq Λ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) :
    ∀ r ∈ MarkovTM0.sim M, r.terminal = false := by
  intro r hr
  rcases MarkovTM0.mem_sim_shape hr with
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    rfl

theorem sim_rules_lhs_ne_nil {Γ Λ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]
    [Fintype Λ] [DecidableEq Λ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) :
    ∀ r ∈ MarkovTM0.sim M, r.lhs ≠ [] := by
  intro r hr
  rcases MarkovTM0.mem_sim_shape hr with
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    exact List.cons_ne_nil _ _

/-! ## Scratch letters versus the core alphabet

The glued program's alphabet is `FullSym Λ1to0 ⊕ Scratch`.  All four phase markers live on the
right; everything the core simulation ever touches lives on the left.  These three lemmas are the
only place that split is used, and between them they discharge every side condition below. -/

/-- The four phase markers are exactly the scratch letters that are not `tallyL`. -/
theorem allMarkers_scratch :
    ∀ M ∈ [(encM : Λfull Λ1to0), encM', decM, decM'], ∃ s : Scratch, M = Sum.inr s := by
  intro M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl
  exacts [⟨Scratch.encM, rfl⟩, ⟨Scratch.encM', rfl⟩, ⟨Scratch.decM, rfl⟩, ⟨Scratch.decM', rfl⟩]

/-- No relabelled core rule ever writes a scratch letter — its right sides are `Sum.inl` images
throughout.  This is `RhsAvoids` for *every* scratch marker set at once. -/
theorem rhsAvoids_scratch_relabel_inl {S : List (Λfull Λ1to0)}
    (hS : ∀ M ∈ S, ∃ s : Scratch, M = Sum.inr s) (coreSim : Program (FullSym Λ1to0)) :
    RhsAvoids S (relabel (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) coreSim) := by
  intro r hr M hM
  simp only [relabel, List.mem_map] at hr
  obtain ⟨r0, -, rfl⟩ := hr
  obtain ⟨s, rfl⟩ := hS M hM
  show (Sum.inr s : Λfull Λ1to0) ∉ r0.rhs.map Sum.inl
  intro hmem
  obtain ⟨y, -, hy⟩ := List.mem_map.mp hmem
  simp at hy

/-- **The relabelled core simulation is inert on any word with no core letters.**  Every rule of
`coreSim` has a nonempty left side, whose head becomes a `Sum.inl` letter after relabelling; if the
word contains no `Sum.inl` letter at all, no rule can match.  This is what lets `encRuleE` reach
the starting word `List.replicate n tallyL` past the core simulation. -/
theorem not_applies_relabel_inl_of_no_core {coreSim : Program (FullSym Λ1to0)}
    (hlhs : ∀ r ∈ coreSim, r.lhs ≠ []) {w : Word (Λfull Λ1to0)}
    (hw : ∀ y : FullSym Λ1to0, (Sum.inl y : Λfull Λ1to0) ∉ w) :
    ¬ Applies (relabel (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) coreSim) w := by
  refine not_applies_of_not_mem ?_
  intro r hr
  simp only [relabel, List.mem_map] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  obtain ⟨a, as, hlist⟩ : ∃ a as, r0.lhs = a :: as := by
    cases h : r0.lhs with
    | nil => exact absurd h (hlhs r0 hr0)
    | cons a as => exact ⟨a, as, rfl⟩
  refine ⟨Sum.inl a, ?_, hw a⟩
  show (Sum.inl a : Λfull Λ1to0) ∈ r0.lhs.map Sum.inl
  rw [hlist]
  simp

/-! ## Letters absent from the starting word

`List.replicate n tallyL` contains only `tallyL`, so all three later blocks are inert on it and the
relocated `encRuleE` genuinely gets its turn — the fact that keeps `MarkovComputes`'s `n = 0` case
(where the starting word is empty) alive. -/

theorem decM_not_mem_replicate_tallyL (n : ℕ) :
    (decM : Λfull Λ1to0) ∉ List.replicate n (tallyL : Λfull Λ1to0) :=
  fun h => decM_ne_tallyL (List.eq_of_mem_replicate h)

theorem decM'_not_mem_replicate_tallyL (n : ℕ) :
    (decM' : Λfull Λ1to0) ∉ List.replicate n (tallyL : Λfull Λ1to0) :=
  fun h => decM'_ne_tallyL (List.eq_of_mem_replicate h)

theorem inl_not_mem_replicate_tallyL (n : ℕ) (y : FullSym Λ1to0) :
    (Sum.inl y : Λfull Λ1to0) ∉ List.replicate n (tallyL : Λfull Λ1to0) := by
  intro h
  have := List.eq_of_mem_replicate h
  simp [tallyL] at this

/-! ## The glued program -/

/-- **The glued program.**  Five blocks in dispatch-priority order: the encoder's four conditional
rules, the decoder's active phases, a relabelled copy of the core simulation, the decoder's
bootstrap rule, and finally the encoder's unconditional fallback.  See this file's header for why
the decoder has to be split across the core simulation and why both `encRuleE` and `decStart` sit
behind it. -/
noncomputable def gluedProg (coreSim : Program (FullSym Λ1to0)) : Program (Λfull Λ1to0) :=
  firstFour ++ (decActive ++ (relabel Sum.inl coreSim ++ ([decStart] ++ [encRuleE])))

theorem gluedProg_def (coreSim : Program (FullSym Λ1to0)) :
    gluedProg coreSim
      = firstFour ++ (decActive ++ (relabel Sum.inl coreSim ++ ([decStart] ++ [encRuleE]))) :=
  rfl

/-- The prefix that sits ahead of the core simulation is pinned by the union of both marker
pairs.  `MarkovPosition.lean` has no `PinnedBy.mono`, so the two halves are widened here by hand
before `pinnedBy_append` joins them. -/
theorem pinnedBy_allMarkers_prefix :
    PinnedBy [(encM : Λfull Λ1to0), encM', decM, decM']
      ((firstFour : Program (Λfull Λ1to0)) ++ decActive) := by
  refine pinnedBy_append ?_ ?_
  · intro r hr
    obtain ⟨M, hM, hMl⟩ := pinnedBy_encMarkers_firstFour r hr
    refine ⟨M, ?_, hMl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢
    tauto
  · intro r hr
    obtain ⟨M, hM, hMl⟩ := pinnedBy_decMarkers_decActive r hr
    refine ⟨M, ?_, hMl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢
    tauto

/-! ## Phase 0: the relocated fallback rule still fires first

Four `step_append_right`s, one per higher-priority block, then `encRuleE`'s empty left side. -/

theorem gluedProg_start_step {coreSim : Program (FullSym Λ1to0)}
    (hlhs : ∀ r ∈ coreSim, r.lhs ≠ []) (n : ℕ) :
    step (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0))
      = .next (prependBlock ++ encM :: List.replicate n (tallyL : Λfull Λ1to0)) := by
  have h1 : ¬ Applies (firstFour : Program (Λfull Λ1to0))
      (List.replicate n (tallyL : Λfull Λ1to0)) :=
    not_applies_firstFour_of_not_mem (tallyL_not_mem_replicate n) (encM'_not_mem_replicate n)
  have h2 : ¬ Applies (decActive : Program (Λfull Λ1to0))
      (List.replicate n (tallyL : Λfull Λ1to0)) :=
    not_applies_decActive_of_not_mem (decM_not_mem_replicate_tallyL n)
      (decM'_not_mem_replicate_tallyL n)
  have h3 : ¬ Applies (relabel (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) coreSim)
      (List.replicate n (tallyL : Λfull Λ1to0)) :=
    not_applies_relabel_inl_of_no_core hlhs (inl_not_mem_replicate_tallyL n)
  have h4 : ¬ Applies ([decStart] : Program (Λfull Λ1to0))
      (List.replicate n (tallyL : Λfull Λ1to0)) := by
    refine not_applies_of_not_mem ?_
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨Sum.inl MarkovTM0.Sym.end_, by simp [decStart], inl_not_mem_replicate_tallyL n _⟩
  rw [gluedProg_def, step_append_right h1, step_append_right h2, step_append_right h3,
    step_append_right h4]
  show step [encRuleE] (List.replicate n (tallyL : Λfull Λ1to0)) = _
  simp only [step, encRuleE]
  rw [rewriteFirst?_nil_lhs]
  rfl

/-! ## Phase 1: the encoder run -/

/-- The whole encoder run, replayed inside the glued program.  `firstFour_reaches_target` was
stated with the trailing block abstract precisely so that this is a one-liner: only the very first
step depends on what follows `firstFour`, and that step is `gluedProg_start_step`. -/
theorem gluedProg_reaches_target {coreSim : Program (FullSym Λ1to0)}
    (hlhs : ∀ r ∈ coreSim, r.lhs ≠ []) (n : ℕ) :
    Reaches (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0)) (target n) :=
  firstFour_reaches_target _ n (gluedProg_start_step hlhs n)

/-! ## Phase 2: the core simulation -/

/-- The core simulation's machine-level run, transported into the glued program.  Three
ingredients: `reaches_of_outputs_of_no_terminal` turns "the simulation outputs `encodeCfg q L R`"
into a genuine `Reaches` (the simulation has no terminal rules, so its output is a *stuck* word);
`reaches_map` moves that run along `Sum.inl`; and `reaches_middle_of_pinnedBy` lifts it past
`firstFour ++ decActive`, whose four markers are absent from the run's starting word (`target n` is
a core word) and are never written by a relabelled rule. -/
theorem gluedProg_reaches_halted {coreSim : Program (FullSym Λ1to0)}
    (hterm : ∀ r ∈ coreSim, r.terminal = false) (n : ℕ) (q : Λ1to0) (L R : List BigΓ')
    (hrun : Outputs coreSim (MarkovTM0.encodeCfg (default : Λ1to0) [] (machTapeInit n))
      (MarkovTM0.encodeCfg q L R)) :
    Reaches (gluedProg coreSim) (target n)
      ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) := by
  have hmapped : Reaches (relabel (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) coreSim)
      (target n) ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) := by
    rw [target_eq_map_encodeCfg]
    exact reaches_map (fun _ _ h => Sum.inl.inj h)
      (reaches_of_outputs_of_no_terminal hterm hrun).1
  have hu : ∀ M ∈ [(encM : Λfull Λ1to0), encM', decM, decM'], M ∉ (target n : Word (Λfull Λ1to0)) := by
    intro M hM
    obtain ⟨s, rfl⟩ := allMarkers_scratch M hM
    exact (isCore_target n).not_mem_scratch s
  have h := reaches_middle_of_pinnedBy (s := [decStart] ++ [encRuleE])
    pinnedBy_allMarkers_prefix hu (rhsAvoids_scratch_relabel_inl allMarkers_scratch coreSim) hmapped
  rw [gluedProg_def]
  simpa only [List.append_assoc] using h

/-! ## Phase 3: the decoder's bootstrap rule -/

/-- `decStart` fires on the halted machine word.  All three higher-priority blocks are inert
there: the halted word is a core word, so it carries none of the four scratch markers that pin
`firstFour` and `decActive`; and the core simulation itself is stuck by hypothesis, which
`applies_relabel_iff` transports across the relabelling. -/
theorem gluedProg_decStart_step {coreSim : Program (FullSym Λ1to0)}
    (hterm : ∀ r ∈ coreSim, r.terminal = false) (n : ℕ) (q : Λ1to0) (L R : List BigΓ')
    (hrun : Outputs coreSim (MarkovTM0.encodeCfg (default : Λ1to0) [] (machTapeInit n))
      (MarkovTM0.encodeCfg q L R)) :
    step (gluedProg coreSim)
      ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      = .next (decM :: (((L.reverse.map MarkovTM0.Sym.sym).map
          (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ (Sum.inl (MarkovTM0.Sym.state q) :: (((R.map MarkovTM0.Sym.sym).map
          (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) ++ [Sum.inl MarkovTM0.Sym.end_])))) := by
  set X : Word (Λfull Λ1to0) :=
    ((L.reverse.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      ++ (Sum.inl (MarkovTM0.Sym.state q) :: (((R.map MarkovTM0.Sym.sym).map
        (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) ++ [Sum.inl MarkovTM0.Sym.end_])) with hXdef
  have heq : (MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)
      = Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0) :: X := by
    simp only [hXdef, MarkovTM0.encodeCfg, MarkovTM0.encodeLSR, List.map_cons, List.map_append,
      List.map_nil]
  have hcore : IsCore ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) :=
    isCore_map_inl _
  have h1 : ¬ Applies (firstFour : Program (Λfull Λ1to0))
      ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) :=
    not_applies_firstFour_of_not_mem (hcore.not_mem_scratch Scratch.encM)
      (hcore.not_mem_scratch Scratch.encM')
  have h2 : ¬ Applies (decActive : Program (Λfull Λ1to0))
      ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) :=
    not_applies_decActive_of_not_mem (decM_not_mem_of_isCore hcore) (decM'_not_mem_of_isCore hcore)
  have h3 : ¬ Applies (relabel (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) coreSim)
      ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) := by
    intro hcon
    exact (reaches_of_outputs_of_no_terminal hterm hrun).2
      ((applies_relabel_iff (fun _ _ h => Sum.inl.inj h) coreSim _).mp hcon)
  rw [gluedProg_def, step_append_right h1, step_append_right h2, step_append_right h3, heq]
  rw [step_append_left (applies_of_step_next (decStart_step X))]
  exact decStart_step X

/-! ## Phase 4: the decoder's active run -/

/-- The decoder's active phases, lifted past `firstFour`.  Only the *encoder's* two markers pin
that prefix, and neither occurs anywhere in the decoder's working word (`decM` plus a core word)
nor is ever written by a `decActive` rule (`rhsAvoids_encMarkers_decActive`). -/
theorem gluedProg_reaches_close {coreSim : Program (FullSym Λ1to0)} (q : Λ1to0) (L R : List BigΓ')
    (m : ℕ) (hm : ∀ i, (R.getI i).2 PartrecToTM2.K'.main =
      if i < m then some PartrecToTM2.Γ'.cons else none) :
    Reaches (gluedProg coreSim)
      (decM :: (((L.reverse.map MarkovTM0.Sym.sym).map
          (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ (Sum.inl (MarkovTM0.Sym.state q) :: (((R.map MarkovTM0.Sym.sym).map
          (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) ++ [Sum.inl MarkovTM0.Sym.end_]))))
      (List.replicate m tallyL ++ [decM']) := by
  set X : Word (Λfull Λ1to0) :=
    ((L.reverse.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      ++ (Sum.inl (MarkovTM0.Sym.state q) :: (((R.map MarkovTM0.Sym.sym).map
        (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) ++ [Sum.inl MarkovTM0.Sym.end_])) with hXdef
  have hXcore : IsCore X := by
    intro x hx
    simp only [hXdef, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with ⟨v, -, rfl⟩ | rfl | ⟨v, -, rfl⟩ | rfl
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  have hu : ∀ M ∈ [(encM : Λfull Λ1to0), encM'], M ∉ decM :: X := by
    intro M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    have hcore : ∀ s : Scratch, (Sum.inr s : Λfull Λ1to0) ∉ X := hXcore.not_mem_scratch
    rcases hM with rfl | rfl
    · simp only [List.mem_cons, not_or]
      exact ⟨by simp [encM, decM], hcore Scratch.encM⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨by simp [encM', decM], hcore Scratch.encM'⟩
  have h := reaches_middle_of_pinnedBy
    (s := relabel (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) coreSim ++ ([decStart] ++ [encRuleE]))
    pinnedBy_encMarkers_firstFour hu rhsAvoids_encMarkers_decActive
    (decActive_reaches_close q L R m hm)
  rw [gluedProg_def]
  simpa only [List.append_assoc] using h

/-! ## Phase 5: the terminal step -/

/-- The closing terminal step, lifted past `firstFour`.  `applies_decActive_close` is what makes
this a `step_append_left`: the close rule really does fire, so the relocated `encRuleE` sitting at
the very end of the program never gets another turn — which is the whole point of relocating it. -/
theorem gluedProg_close_step {coreSim : Program (FullSym Λ1to0)} (m : ℕ) :
    step (gluedProg coreSim) (List.replicate m tallyL ++ [decM'] : Word (Λfull Λ1to0))
      = .halt (List.replicate m tallyL) := by
  have hnoEnc : ∀ s : Scratch, s ≠ Scratch.tally → s ≠ Scratch.decM' →
      (Sum.inr s : Λfull Λ1to0) ∉ List.replicate m tallyL ++ [decM'] := by
    intro s hs hs' hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hs (Sum.inr.inj (List.eq_of_mem_replicate h))
    · exact hs' (by simpa using h)
  have h1 : ¬ Applies (firstFour : Program (Λfull Λ1to0))
      (List.replicate m tallyL ++ [decM'] : Word (Λfull Λ1to0)) :=
    not_applies_firstFour_of_not_mem
      (hnoEnc Scratch.encM (by simp) (by simp)) (hnoEnc Scratch.encM' (by simp) (by simp))
  rw [gluedProg_def, step_append_right h1,
    step_append_left (applies_decActive_close m)]
  exact decActive_close_step m

/-! ## The glued program's correctness theorem -/

/-- **The glued program computes what the core simulation computes.**  Whenever `coreSim` — a
terminal-rule-free program with no empty left sides, i.e. any `MarkovTM0.sim M` — carries the
machine's encoded initial configuration for input `n` to a halted configuration `encodeCfg q L R`
whose right tape records exactly `m` `K'.main`-`cons` cells, the glued program carries `unary n`
to `unary m`.

The run is the five phases above chained by `outputs_of_reaches`, finishing at a genuine terminal
rule (`decCloseRule`) rather than at a stuck word. -/
theorem gluedProg_outputs (coreSim : Program (FullSym Λ1to0))
    (hterm : ∀ r ∈ coreSim, r.terminal = false)
    (hlhs : ∀ r ∈ coreSim, r.lhs ≠ [])
    (n m : ℕ) (q : Λ1to0) (L R : List BigΓ')
    (hm : ∀ i, (R.getI i).2 PartrecToTM2.K'.main =
      if i < m then some PartrecToTM2.Γ'.cons else none)
    (hrun : Outputs coreSim (MarkovTM0.encodeCfg (default : Λ1to0) [] (machTapeInit n))
      (MarkovTM0.encodeCfg q L R)) :
    Outputs (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0))
      (List.replicate m tallyL) := by
  have hall : Reaches (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0))
      (List.replicate m tallyL ++ [decM']) := by
    refine Reaches.trans (gluedProg_reaches_target hlhs n) ?_
    refine Reaches.trans (gluedProg_reaches_halted hterm n q L R hrun) ?_
    refine Reaches.head (gluedProg_decStart_step hterm n q L R hrun) ?_
    exact gluedProg_reaches_close q L R m hm
  exact outputs_of_reaches hall (outputs_of_step_halt (gluedProg_close_step m))

/-! ## Divergence transport

`gluedProg_outputs` only transports *halting* runs.  For the backward half of the `MarkovComputes`
iff we also need the contrapositive: when the core simulation never halts, neither does the glued
program.  Since `MarkovComputes` is an iff, this is not optional — without it, a glued program that
spuriously halted on a divergent input would still satisfy the forward implication. -/

/-- **A core step is a glued step.**  On any word built purely from relabelled core letters, both
higher-priority blocks are inert (`firstFour` and `decActive` are pinned by scratch markers, and a
`Sum.inl`-image word carries none), so the glued program's dispatch falls straight through to the
relabelled core simulation.  Note this needs no hypothesis on `coreSim` at all: the inertness comes
from the *word*, not from the program. -/
theorem gluedProg_step_core {coreSim : Program (FullSym Λ1to0)} (w w' : Word (FullSym Λ1to0))
    (h : step coreSim w = .next w') :
    step (gluedProg coreSim) (w.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      = .next (w'.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) := by
  have hcore : IsCore (w.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) := isCore_map_inl w
  have h1 : ¬ Applies (firstFour : Program (Λfull Λ1to0))
      (w.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) :=
    not_applies_firstFour_of_not_mem (hcore.not_mem_scratch Scratch.encM)
      (hcore.not_mem_scratch Scratch.encM')
  have h2 : ¬ Applies (decActive : Program (Λfull Λ1to0))
      (w.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) :=
    not_applies_decActive_of_not_mem (decM_not_mem_of_isCore hcore) (decM'_not_mem_of_isCore hcore)
  have hstep : step (relabel (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) coreSim)
      (w.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      = .next (w'.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) := by
    rw [step_map (fun _ _ h => Sum.inl.inj h) coreSim, h]
  rw [gluedProg_def, step_append_right h1, step_append_right h2,
    step_append_left (applies_of_step_next hstep)]
  exact hstep

/-- **The glued program diverges wherever the core simulation does.**  A fuelled core run that
exhausts its fuel without halting lifts, step for step, to a fuelled glued run that does the same,
because `gluedProg_step_core` keeps every intermediate word inside the relabelled core alphabet. -/
theorem run_gluedProg_none {coreSim : Program (FullSym Λ1to0)} :
    ∀ (fuel : ℕ) (w : Word (FullSym Λ1to0)), run fuel coreSim w = none →
      run fuel (gluedProg coreSim) (w.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) = none := by
  intro fuel
  induction fuel with
  | zero => intro w _; rfl
  | succ fuel ih =>
    intro w h
    cases hs : step coreSim w with
    | halt v =>
      rw [run_succ_of_halt hs] at h
      simp at h
    | next w' =>
      rw [run_succ_of_next hs] at h
      rw [run_succ_of_next (gluedProg_step_core w w' hs)]
      exact ih w' h

/-- **No output at all when the core simulation diverges.**  Packaged form of
`run_gluedProg_none`: the glued program has no output whatsoever from the relabelled initial
configuration. -/
theorem not_outputs_gluedProg_of_not_outputs {coreSim : Program (FullSym Λ1to0)}
    {u : Word (FullSym Λ1to0)} (hdiv : ¬ ∃ v, Outputs coreSim u v)
    (x : Word (Λfull Λ1to0)) :
    ¬ Outputs (gluedProg coreSim) (u.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) x := by
  rintro ⟨fuel, hrun⟩
  have hnone : run fuel coreSim u = none := by
    cases hr : run fuel coreSim u with
    | none => rfl
    | some v => exact absurd ⟨v, fuel, hr⟩ hdiv
  rw [run_gluedProg_none fuel u hnone] at hrun
  simp at hrun

end ComputabilityEquivalence
