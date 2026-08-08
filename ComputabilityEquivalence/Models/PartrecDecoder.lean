import ComputabilityEquivalence.Models.PartrecIOWrap

/-!
# I/O wrapping: the decoder

The companion of `Models/PartrecIOWrap.lean`'s encoder: turns a halted machine word
`encodeCfg q L R` (relabelled into `Λfull Λ1to0`) back into `unary m`, where `m` is the number of
`K'.main`-stack `cons` cells recorded across the *whole* tape.

**Design note (robustness to a nonempty `L`).** The generic bridge `tm1_supportBounded_simulated_by_markov`
only pins the *right* Markov-list representative `R` (via `out = ListBlank.mk R`); it does not assert
`L = []`.  Rather than proving a new fact about `TM2to1`'s internals to rule out a nonempty `L`, the
decoder is designed to be correct regardless: it discards everything from the left sentinel up to and
including the unique `state q` marker (whatever `L` happens to contain), and only tallies from that
point on — exactly the region `hproj`/`addBottom` actually characterise. This costs a second scratch
marker (`decM` search phase, `decM'` tally phase) but removes the need for any extra semantic lemma
about the compiled machine's head position at halt time.
-/

namespace ComputabilityEquivalence

open Turing
open ComputabilityEquivalence.Markov
open ComputabilityEquivalence.MarkovTM0

variable {Λ1to0 : Type} [Fintype Λ1to0] [DecidableEq Λ1to0] [Inhabited Λ1to0]

/-! ## Markers -/

/-- Phase-1 decoder marker: scanning left to right, discarding letters, looking for the unique
`state q` marker (the boundary between the TM0-level left tape `L` and right tape `R`). -/
abbrev decM : Λfull Λ1to0 := Sum.inr Scratch.decM

/-- Phase-2 decoder marker: past the `state q` boundary, tallying `K'.main`-`cons` cells into
`tallyL` and discarding everything else. -/
abbrev decM' : Λfull Λ1to0 := Sum.inr Scratch.decM'

theorem decM_ne_decM' : (decM : Λfull Λ1to0) ≠ decM' := by simp [decM, decM']
theorem decM_ne_tallyL : (decM : Λfull Λ1to0) ≠ tallyL := by simp [decM, tallyL]
theorem decM'_ne_tallyL : (decM' : Λfull Λ1to0) ≠ tallyL := by simp [decM', tallyL]

theorem decM_not_mem_of_isCore {L : Word (Λfull Λ1to0)} (h : IsCore L) :
    (decM : Λfull Λ1to0) ∉ L := h.not_mem_scratch Scratch.decM
theorem decM'_not_mem_of_isCore {L : Word (Λfull Λ1to0)} (h : IsCore L) :
    (decM' : Λfull Λ1to0) ∉ L := h.not_mem_scratch Scratch.decM'

/-! ## The letter-level classification -/

/-- Is this core letter a `state _` control marker? -/
def isStateSym : FullSym Λ1to0 → Bool
  | MarkovTM0.Sym.state _ => true
  | _ => false

/-- What phase 2 leaves behind for a given core letter: `tallyL` for a `sym` cell whose
`K'.main` slot holds `cons`, nothing for anything else (other `sym` cells, `state`, `blank`,
`end_`). -/
def decTallyEmit : FullSym Λ1to0 → Word (Λfull Λ1to0)
  | MarkovTM0.Sym.sym v => if v.2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.cons
      then [tallyL] else []
  | _ => []

theorem decTallyEmit_not_mem_decM' (a : FullSym Λ1to0) :
    (decM' : Λfull Λ1to0) ∉ decTallyEmit a := by
  cases a with
  | sym v =>
    simp only [decTallyEmit]
    split
    · simp only [List.mem_singleton]
      exact decM'_ne_tallyL
    · simp
  | state _ => simp [decTallyEmit]
  | blank => simp [decTallyEmit]
  | end_ => simp [decTallyEmit]

/-- The `Λfull Λ1to0`-level emit function driving phase 2: acts as `decTallyEmit` on core
(`Sum.inl`) letters, and is never actually invoked on a scratch (`Sum.inr`) letter since phase 2's
target list only ever contains core letters. -/
def decTallyEmitFull : Λfull Λ1to0 → Word (Λfull Λ1to0)
  | Sum.inl a => decTallyEmit a
  | Sum.inr _ => []

theorem decTallyEmitFull_not_mem_decM' (a : Λfull Λ1to0) :
    (decM' : Λfull Λ1to0) ∉ decTallyEmitFull a := by
  cases a with
  | inl a => exact decTallyEmit_not_mem_decM' a
  | inr b => simp [decTallyEmitFull]

theorem decTallyEmit_not_mem_decM (a : FullSym Λ1to0) :
    (decM : Λfull Λ1to0) ∉ decTallyEmit a := by
  cases a with
  | sym v =>
    simp only [decTallyEmit]
    split
    · simp only [List.mem_singleton]
      exact decM_ne_tallyL
    · simp
  | state _ => simp [decTallyEmit]
  | blank => simp [decTallyEmit]
  | end_ => simp [decTallyEmit]

theorem decTallyEmitFull_not_mem_decM (a : Λfull Λ1to0) :
    (decM : Λfull Λ1to0) ∉ decTallyEmitFull a := by
  cases a with
  | inl a => exact decTallyEmit_not_mem_decM a
  | inr b => simp [decTallyEmitFull]

/-! ## The rules -/

/-- All core letters, `Sum.inl`-tagged. -/
noncomputable def fullSymList : List (Λfull Λ1to0) :=
  (Finset.univ : Finset (FullSym Λ1to0)).toList.map Sum.inl

/-- Non-`state` core letters, `Sum.inl`-tagged: phase 1's target set. -/
noncomputable def nonStateSymList : List (Λfull Λ1to0) :=
  ((Finset.univ : Finset (FullSym Λ1to0)).toList.filter (fun a => !isStateSym a)).map Sum.inl

theorem mem_fullSymList (a : FullSym Λ1to0) : (Sum.inl a : Λfull Λ1to0) ∈ fullSymList := by
  simp [fullSymList]

theorem mem_nonStateSymList {a : FullSym Λ1to0} (ha : isStateSym a = false) :
    (Sum.inl a : Λfull Λ1to0) ∈ nonStateSymList := by
  simp [nonStateSymList, ha]

theorem not_state_of_mem_nonStateSymList {x : Λfull Λ1to0} (hx : x ∈ nonStateSymList) :
    ∀ q : Λ1to0, x ≠ Sum.inl (MarkovTM0.Sym.state q) := by
  simp only [nonStateSymList, List.mem_map, List.mem_filter] at hx
  obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hx
  intro q hq
  rw [Sum.inl.injEq] at hq
  rw [hq] at ha
  simp [isStateSym] at ha

/-- Phase 0: bootstrap. Fires once core-sim has halted (the word is a genuine
`encodeCfg q L R`, hence contains the left sentinel `end_`) and inserts the phase-1 marker. -/
def decStart : Rule (Λfull Λ1to0) :=
  ⟨[Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)], [decM], false⟩

/-- Phase 1: scan-and-discard until the `state q` boundary. -/
noncomputable def decSkipRules : Program (Λfull Λ1to0) :=
  scanEmitProg decM nonStateSymList (fun _ => [])

/-- Phase 1 → phase 2 transition: found the (unique) `state q` marker, discard it too. -/
noncomputable def decFoundRules : Program (Λfull Λ1to0) :=
  (Finset.univ : Finset Λ1to0).toList.map
    fun q' => (⟨[decM, Sum.inl (MarkovTM0.Sym.state q')], [decM'], false⟩ : Rule (Λfull Λ1to0))

/-- Phase 2: scan-and-tally across `R` (and the closing `end_`). -/
noncomputable def decScanRules : Program (Λfull Λ1to0) :=
  scanEmitProg decM' fullSymList decTallyEmitFull

/-- Phase 2 close: nothing left after `decM'` — erase it and halt. -/
def decCloseRule : Rule (Λfull Λ1to0) := ⟨[decM'], [], true⟩

/-- The decoder, in dispatch-priority order.  `decStart` sits last (mirroring `encRuleE`'s
placement in `encoderProg`): it is an unconditional-on-its-anchor-letter fallback that must not
preempt anything else that legitimately fires once `decM`/`decM'` exist.

Right-associated (unlike `encoderProg`) so that "skip the first `k` phases" is always a single
clean `step_append_right`/`reaches_append_left`-style split at the top level, regardless of `k`:
each phase sits at the head of a right-nested tail rather than buried inside a left-nested
prefix. -/
noncomputable def decoderProg : Program (Λfull Λ1to0) :=
  decSkipRules ++ (decFoundRules ++ (decScanRules ++ ([decCloseRule] ++ [decStart])))

theorem decoderProg_def :
    (decoderProg : Program (Λfull Λ1to0))
      = decSkipRules ++ (decFoundRules ++ (decScanRules ++ ([decCloseRule] ++ [decStart]))) := rfl

/-- **The decoder minus its bootstrap rule.**  Everything of `decoderProg` except `decStart`.

This split exists for `Models/PartrecGlue.lean`.  In the glued program the relabelled core
simulation has to sit *between* these two pieces: `decStart` fires on any word containing the
core left sentinel `Sum.inl Sym.end_` — which every intermediate word of the encoder and of the
core simulation contains — so it must come after the core simulation; but the core simulation's
own rules genuinely match during decoder phase 1 (the word there still carries a
`Sum.inl (Sym.state q)` letter adjacent to a `Sum.inl (Sym.sym _)` cell, exactly the shape
`MarkovTM0.mem_sim_shape`'s write/move-right rules look for), so `decActive` must come *before*
the core simulation and win by dispatch priority.  Neither block is inert against the other; only
this interleaving is correct. -/
noncomputable def decActive : Program (Λfull Λ1to0) :=
  decSkipRules ++ (decFoundRules ++ (decScanRules ++ [decCloseRule]))

theorem decActive_def :
    (decActive : Program (Λfull Λ1to0))
      = decSkipRules ++ (decFoundRules ++ (decScanRules ++ [decCloseRule])) := rfl

theorem decoderProg_eq_active :
    (decoderProg : Program (Λfull Λ1to0)) = decActive ++ [decStart] := by
  simp only [decoderProg, decActive, List.append_assoc]

/-! ## The combinatorial core: counting `K'.main`-`cons` cells -/

theorem getI_replicate {γ : Type} [Inhabited γ] (m : ℕ) (x : γ) (n : ℕ) :
    (List.replicate m x).getI n = if n < m then x else default := by
  induction m generalizing n with
  | zero => simp [List.getI_nil]
  | succ k ih =>
    cases n with
    | zero => simp [List.replicate_succ, List.getI_cons_zero]
    | succ n' =>
      rw [List.replicate_succ, List.getI_cons_succ, ih n']
      simp [Nat.succ_lt_succ_iff]

theorem decTallyEmit_sym (v : BigΓ') :
    decTallyEmit (MarkovTM0.Sym.sym v : FullSym Λ1to0) =
      if v.2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.cons then [tallyL] else [] := rfl

/-- **The combinatorial core.** If `R.getI n`'s `K'.main` slot is `cons` for exactly the first `m`
positions and `none` from then on, phase 2's flattened emission is exactly `m` copies of the tally
letter — regardless of what `R`'s *other* stack slots hold. -/
theorem flatten_decTallyEmit_eq :
    ∀ (R : List BigΓ') (m : ℕ),
      (∀ n, (R.getI n).2 PartrecToTM2.K'.main =
        if n < m then some PartrecToTM2.Γ'.cons else none) →
      ((R.map MarkovTM0.Sym.sym).map (decTallyEmit (Λ1to0 := Λ1to0))).flatten
        = List.replicate m tallyL
  | [], 0, _ => rfl
  | [], m + 1, hget => by
      exfalso
      have h0 := hget 0
      simp only [List.getI_nil, Nat.zero_lt_succ, if_true] at h0
      exact absurd h0 (by simp [instInhabitedBigΓ'])
  | v :: R', 0, hget => by
      have hv : v.2 PartrecToTM2.K'.main = none := by
        have h0 := hget 0
        simpa using h0
      simp only [List.map_cons, List.flatten_cons]
      have hd : decTallyEmit (MarkovTM0.Sym.sym v : FullSym Λ1to0) = [] := by
        rw [decTallyEmit_sym]
        rw [if_neg (by rw [hv]; simp)]
      rw [hd, List.nil_append]
      exact flatten_decTallyEmit_eq R' 0 (fun n => by simpa using hget (n + 1))
  | v :: R', m + 1, hget => by
      have hv : v.2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.cons := by
        have h0 := hget 0
        simpa using h0
      simp only [List.map_cons, List.flatten_cons]
      have hd : decTallyEmit (MarkovTM0.Sym.sym v : FullSym Λ1to0) = [tallyL] := by
        rw [decTallyEmit_sym, if_pos (by rw [hv])]
      rw [hd, List.replicate_succ, List.cons_append, List.nil_append]
      congr 1
      exact flatten_decTallyEmit_eq R' m (fun n => by simpa using hget (n + 1))

/-- **From the machine-level bridge facts to the pointwise `K'.main`-`cons` count.**  Combines
`hproj` (the abstract per-stack projection), `addBottom` (connecting the abstract combined tape
to the concrete Markov list `R`), and the value clause `S K'.main = replicate m Γ'.cons` into the
exact pointwise hypothesis `flatten_decTallyEmit_eq` needs. -/
theorem getI_main_of_hproj
    (S : ∀ _ : PartrecToTM2.K', List PartrecToTM2.Γ')
    (L' : ListBlank (∀ _ : PartrecToTM2.K', Option PartrecToTM2.Γ'))
    (R : List BigΓ') (m : ℕ)
    (hS : S PartrecToTM2.K'.main = List.replicate m PartrecToTM2.Γ'.cons)
    (hproj : ∀ k, L'.map (Turing.proj k) = ListBlank.mk ((S k).map some).reverse)
    (hR : Turing.TM2to1.addBottom L' = ListBlank.mk R) :
    ∀ n, (R.getI n).2 PartrecToTM2.K'.main =
      if n < m then some PartrecToTM2.Γ'.cons else none := by
  intro n
  have hproj_main := hproj PartrecToTM2.K'.main
  -- `hproj` reverses the stack, but `hS` says the `main` stack is a *constant* list
  -- (`replicate m Γ'.cons`), so `List.reverse_replicate` makes the reversal vanish; no
  -- orientation information is lost here.  (For a non-constant stack the reversal would matter.)
  rw [hS, List.map_replicate, List.reverse_replicate] at hproj_main
  have h2 : (R.getI n).2 PartrecToTM2.K'.main
      = L'.nth n PartrecToTM2.K'.main := by
    have hRn : R.getI n = (Turing.TM2to1.addBottom L').nth n := by
      rw [hR, ListBlank.nth_mk]
    rw [hRn, Turing.TM2to1.addBottom_nth_snd]
  rw [h2, ← Turing.proj_map_nth, hproj_main, ListBlank.nth_mk, getI_replicate]
  rfl

/-! ## Step lemmas

`decoderProg` is right-associated (unlike `encoderProg`), so "skip an inert prefix of the first
`k` phases" is always a single `step_append_right` split landing on a right-nested tail, for every
`k` — no `List.append_assoc` bookkeeping needed for the single-step lemmas.  The two multi-step
phases (scan-and-discard, scan-and-tally) instead reuse `MarkovPosition.lean`'s
`reaches_middle_of_pinnedBy`, which is stated left-associated; those two proofs pay a one-time
`List.append_assoc` conversion to `decoderProg`'s shape. -/

theorem mem_nonStateSymList_shape {a : Λfull Λ1to0} (ha : a ∈ nonStateSymList) :
    ∃ y : FullSym Λ1to0, a = Sum.inl y := by
  simp only [nonStateSymList, List.mem_map] at ha
  obtain ⟨y, -, rfl⟩ := ha
  exact ⟨y, rfl⟩

theorem mem_fullSymList_shape {a : Λfull Λ1to0} (ha : a ∈ fullSymList) :
    ∃ y : FullSym Λ1to0, a = Sum.inl y := by
  simp only [fullSymList, List.mem_map] at ha
  obtain ⟨y, -, rfl⟩ := ha
  exact ⟨y, rfl⟩

/-- Every rule of the first three phases has a *core* (`Sum.inl`) letter somewhere in its left
side (the letter being scanned past, or the `state q'` letter being matched against). -/
theorem decEarly_has_core_lhs {r : Rule (Λfull Λ1to0)}
    (hr : r ∈ (decSkipRules ++ decFoundRules ++ decScanRules : Program (Λfull Λ1to0))) :
    ∃ y : FullSym Λ1to0, (Sum.inl y : Λfull Λ1to0) ∈ r.lhs := by
  simp only [List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · simp only [decSkipRules, scanEmitProg, List.mem_map] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨y, rfl⟩ := mem_nonStateSymList_shape ha
    exact ⟨y, by simp⟩
  · simp only [decFoundRules, List.mem_map] at hr
    obtain ⟨q', -, rfl⟩ := hr
    exact ⟨MarkovTM0.Sym.state q', by simp⟩
  · simp only [decScanRules, scanEmitProg, List.mem_map] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨y, rfl⟩ := mem_fullSymList_shape ha
    exact ⟨y, by simp⟩

/-- The first three phases are inert on any word built entirely from scratch letters: every rule
needs a core letter present, and a scratch word has none. -/
theorem not_applies_early_of_scratch {w : Word (Λfull Λ1to0)}
    (hw : ∀ x ∈ w, ∃ s : Scratch, x = Sum.inr s) :
    ¬ Applies (decSkipRules ++ decFoundRules ++ decScanRules : Program (Λfull Λ1to0)) w := by
  apply not_applies_of_not_mem
  intro r hr
  obtain ⟨y, hy⟩ := decEarly_has_core_lhs hr
  refine ⟨Sum.inl y, hy, fun hmem => ?_⟩
  obtain ⟨s, hs⟩ := hw _ hmem
  simp at hs

/-- `decSkipRules` is inert whenever `decM` itself is absent: every rule's left side mentions
`decM`. -/
theorem not_applies_decSkipRules_of_not_mem {w : Word (Λfull Λ1to0)}
    (hM : (decM : Λfull Λ1to0) ∉ w) : ¬ Applies (decSkipRules : Program (Λfull Λ1to0)) w := by
  apply not_applies_of_not_mem
  intro r hr
  simp only [decSkipRules, scanEmitProg, List.mem_map] at hr
  obtain ⟨a, -, rfl⟩ := hr
  exact ⟨decM, by simp, hM⟩

/-- `decFoundRules` is inert whenever `decM` itself is absent. -/
theorem not_applies_decFoundRules_of_not_mem {w : Word (Λfull Λ1to0)}
    (hM : (decM : Λfull Λ1to0) ∉ w) : ¬ Applies (decFoundRules : Program (Λfull Λ1to0)) w := by
  apply not_applies_of_not_mem
  intro r hr
  simp only [decFoundRules, List.mem_map] at hr
  obtain ⟨q', -, rfl⟩ := hr
  exact ⟨decM, by simp, hM⟩

/-- `decScanRules` is inert whenever `decM'` itself is absent. -/
theorem not_applies_decScanRules_of_not_mem {w : Word (Λfull Λ1to0)}
    (hM' : (decM' : Λfull Λ1to0) ∉ w) : ¬ Applies (decScanRules : Program (Λfull Λ1to0)) w := by
  apply not_applies_of_not_mem
  intro r hr
  simp only [decScanRules, scanEmitProg, List.mem_map] at hr
  obtain ⟨a, -, rfl⟩ := hr
  exact ⟨decM', by simp, hM'⟩

/-- `[decCloseRule]` is inert whenever `decM'` itself is absent. -/
theorem not_applies_decCloseRule_of_not_mem {w : Word (Λfull Λ1to0)}
    (hM' : (decM' : Λfull Λ1to0) ∉ w) : ¬ Applies ([decCloseRule] : Program (Λfull Λ1to0)) w := by
  apply not_applies_of_not_mem
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact ⟨decM', by simp [decCloseRule], hM'⟩

/-- **`decActive` is inert until a decoder marker exists.**  Every rule of every active phase is
anchored at `decM` or at `decM'`, so before the bootstrap rule has run — in particular throughout
the encoder run and throughout the core simulation — the whole block has nothing to match.  This
is the fact that lets `decActive` be placed *ahead* of both in the glued program. -/
theorem not_applies_decActive_of_not_mem {w : Word (Λfull Λ1to0)}
    (hM : (decM : Λfull Λ1to0) ∉ w) (hM' : (decM' : Λfull Λ1to0) ∉ w) :
    ¬ Applies (decActive : Program (Λfull Λ1to0)) w := by
  rw [decActive_def]
  intro h
  rcases applies_append.mp h with h | h
  · exact not_applies_decSkipRules_of_not_mem hM h
  rcases applies_append.mp h with h | h
  · exact not_applies_decFoundRules_of_not_mem hM h
  rcases applies_append.mp h with h | h
  · exact not_applies_decScanRules_of_not_mem hM' h
  · exact not_applies_decCloseRule_of_not_mem hM' h

/-- `decActive` is pinned by the two decoder markers: every rule's left side mentions one of
them.  This is the form `Markov.reaches_middle_of_pinnedBy` consumes when lifting the
core simulation's run past `decActive` in the glued program. -/
theorem pinnedBy_decMarkers_decActive :
    PinnedBy [(decM : Λfull Λ1to0), decM'] (decActive : Program (Λfull Λ1to0)) := by
  rw [decActive_def]
  intro r hr
  simp only [List.mem_append] at hr
  rcases hr with hr | hr | hr | hr
  · simp only [decSkipRules, scanEmitProg, List.mem_map] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact ⟨decM, by simp, by simp⟩
  · simp only [decFoundRules, List.mem_map] at hr
    obtain ⟨q', -, rfl⟩ := hr
    exact ⟨decM, by simp, by simp⟩
  · simp only [decScanRules, scanEmitProg, List.mem_map] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact ⟨decM', by simp, by simp⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨decM', by simp, by simp [decCloseRule]⟩

/-- **The bootstrap rule in isolation.**  Stated separately from `decoderProg_start_step` because
`Models/PartrecGlue.lean` reaches this rule through a *different* stack of higher-priority blocks
(the encoder's `firstFour`, then `decActive`, then the relabelled core simulation), so only the
computation of `decStart`'s own step is shared. -/
theorem decStart_step (X : Word (Λfull Λ1to0)) :
    step ([decStart] : Program (Λfull Λ1to0))
      (Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0) :: X) = .next (decM :: X) := by
  have hrw : rewriteFirst? decStart.lhs decStart.rhs
      (Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0) :: X) = some (decM :: X) := by
    show rewriteFirst? [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)] [decM]
      (Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0) :: X) = _
    have hsw : startsWith [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)]
        (Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0) :: X) = true := by
      simp [startsWith]
    simp only [rewriteFirst?, hsw, if_true]
    rfl
  simp only [step, hrw]
  rfl

/-- **Phase 0.** The bootstrap step: on any word starting with the tape's left sentinel
`Sum.inl Sym.end_`, `decoderProg` matches `decStart` — no earlier phase can apply, since none of
their marker letters (`decM`, `decM'`) exist yet on a core word. -/
theorem decoderProg_start_step (X : Word (Λfull Λ1to0)) (hX : IsCore X) :
    step decoderProg (Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0) :: X) = .next (decM :: X) := by
  set w : Word (Λfull Λ1to0) := Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0) :: X with hw
  have hMw : (decM : Λfull Λ1to0) ∉ w := by
    simp only [hw, List.mem_cons]
    push_neg
    exact ⟨by simp [decM], decM_not_mem_of_isCore hX⟩
  have hM'w : (decM' : Λfull Λ1to0) ∉ w := by
    simp only [hw, List.mem_cons]
    push_neg
    exact ⟨by simp [decM'], decM'_not_mem_of_isCore hX⟩
  have h1 : ¬ Applies (decSkipRules : Program (Λfull Λ1to0)) w :=
    not_applies_decSkipRules_of_not_mem hMw
  have h2 : ¬ Applies (decFoundRules : Program (Λfull Λ1to0)) w :=
    not_applies_decFoundRules_of_not_mem hMw
  have h3 : ¬ Applies (decScanRules : Program (Λfull Λ1to0)) w :=
    not_applies_decScanRules_of_not_mem hM'w
  have h4 : ¬ Applies ([decCloseRule] : Program (Λfull Λ1to0)) w :=
    not_applies_decCloseRule_of_not_mem hM'w
  show step decoderProg w = .next (decM :: X)
  rw [decoderProg_def, step_append_right h1, step_append_right h2, step_append_right h3,
    step_append_right h4]
  exact decStart_step X

/-- **Phase 1 → phase 2 transition.** Once the scan hits the (unique) `state q` marker,
`decActive` matches the corresponding `decFoundRules` entry, discarding both `decM` and
`state q` and installing `decM'`.  `decSkipRules` cannot preempt it: every one of its rules needs
a *non-state* second letter, ruled out here since the actual second letter is `state q` itself. -/
theorem decActive_found_step (q : Λ1to0) (rest : Word (Λfull Λ1to0))
    (hrestM : (decM : Λfull Λ1to0) ∉ rest) :
    step decActive (decM :: Sum.inl (MarkovTM0.Sym.state q) :: rest) = .next (decM' :: rest) := by
  set w : Word (Λfull Λ1to0) := decM :: Sum.inl (MarkovTM0.Sym.state q) :: rest with hwdef
  have hrest : (decM : Λfull Λ1to0) ∉ Sum.inl (MarkovTM0.Sym.state q) :: rest := by
    simp only [List.mem_cons]
    push_neg
    exact ⟨by simp [decM], hrestM⟩
  have h1 : ¬ Applies (decSkipRules : Program (Λfull Λ1to0)) w := by
    rintro ⟨rl, hrl, t, ht⟩
    simp only [decSkipRules, scanEmitProg, List.mem_map] at hrl
    obtain ⟨a, ha, rfl⟩ := hrl
    obtain ⟨y, rfl⟩ := mem_nonStateSymList_shape ha
    rw [hwdef, rewriteFirst?_anchor _ _ hrest] at ht
    have hy : (Sum.inl y : Λfull Λ1to0) ≠ Sum.inl (MarkovTM0.Sym.state q) :=
      not_state_of_mem_nonStateSymList ha q
    have hsw : startsWith [decM, Sum.inl y]
        (decM :: Sum.inl (MarkovTM0.Sym.state q) :: rest) = false := by
      simp only [startsWith, Bool.and_eq_false_iff]
      right
      simpa using hy
    rw [hsw] at ht
    simp at ht
  have hqmem : q ∈ (Finset.univ : Finset Λ1to0).toList := Finset.mem_toList.mpr (Finset.mem_univ q)
  have hr0mem : (⟨[decM, Sum.inl (MarkovTM0.Sym.state q)], [decM'], false⟩ : Rule (Λfull Λ1to0))
      ∈ decFoundRules := by
    simp only [decFoundRules, List.mem_map]
    exact ⟨q, hqmem, rfl⟩
  have hr0 : rewriteFirst? [decM, Sum.inl (MarkovTM0.Sym.state q)] [decM'] w
      = some (decM' :: rest) := by
    rw [hwdef, rewriteFirst?_anchor _ _ hrest]
    have hsw : startsWith [decM, Sum.inl (MarkovTM0.Sym.state q)]
        (decM :: Sum.inl (MarkovTM0.Sym.state q) :: rest) = true := by
      simp [startsWith]
    rw [hsw]
    rfl
  have hothers : ∀ r ∈ (decFoundRules : Program (Λfull Λ1to0)),
      r ≠ ⟨[decM, Sum.inl (MarkovTM0.Sym.state q)], [decM'], false⟩ →
      rewriteFirst? r.lhs r.rhs w = none := by
    intro r hrmem hne
    simp only [decFoundRules, List.mem_map] at hrmem
    obtain ⟨q', -, rfl⟩ := hrmem
    have hqq : q' ≠ q := by
      rintro rfl
      exact hne rfl
    rw [hwdef, rewriteFirst?_anchor _ _ hrest]
    have hsw : startsWith [decM, Sum.inl (MarkovTM0.Sym.state q')]
        (decM :: Sum.inl (MarkovTM0.Sym.state q) :: rest) = false := by
      simp only [startsWith, Bool.and_eq_false_iff]
      right
      simp [hqq]
    simp [hsw]
  have hstepFound : step (decFoundRules : Program (Λfull Λ1to0)) w = .next (decM' :: rest) :=
    step_eq_of_unique hr0mem hr0 rfl hothers
  show step decActive w = .next (decM' :: rest)
  rw [decActive_def, step_append_right h1]
  show step (decFoundRules ++ (decScanRules ++ [decCloseRule])) w = _
  rw [step_append_left (applies_of_step_next hstepFound)]
  exact hstepFound

/-- The same transition inside the full decoder — `decStart` is unreachable leftover suffix. -/
theorem decoderProg_found_step (q : Λ1to0) (rest : Word (Λfull Λ1to0))
    (hrestM : (decM : Λfull Λ1to0) ∉ rest) :
    step decoderProg (decM :: Sum.inl (MarkovTM0.Sym.state q) :: rest)
      = .next (decM' :: rest) := by
  have h := decActive_found_step q rest hrestM
  rw [decoderProg_eq_active, step_append_left (applies_of_step_next h)]
  exact h

/-- **Phase 1, lifted.** Scanning `decM` rightward across the relabelled left tape `L.reverse`
(whatever it contains) until the `state q` boundary, inside the active decoder block. -/
theorem decActive_phase1_reaches (L : List BigΓ') (q : Λ1to0) (rest : Word (Λfull Λ1to0))
    (hrestM : (decM : Λfull Λ1to0) ∉ rest) :
    Reaches decActive
      (decM :: (((L.reverse.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ (Sum.inl (MarkovTM0.Sym.state q) :: rest)))
      (decM :: (Sum.inl (MarkovTM0.Sym.state q) :: rest)) := by
  set w : Word (Λfull Λ1to0) :=
    (L.reverse.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) with hwdef
  have hwCore : ∀ x ∈ w, ∃ y : FullSym Λ1to0, x = Sum.inl y := by
    intro x hx
    simp only [hwdef, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    exact ⟨_, rfl⟩
  have hMw : (decM : Λfull Λ1to0) ∉ w := by
    intro hmem
    obtain ⟨y, hy⟩ := hwCore _ hmem
    simp [decM] at hy
  have hMR : (decM : Λfull Λ1to0) ∉ Sum.inl (MarkovTM0.Sym.state q) :: rest := by
    simp only [List.mem_cons]
    push_neg
    exact ⟨by simp [decM], hrestM⟩
  have hTmem : ∀ a ∈ w, a ∈ nonStateSymList := by
    intro a ha
    obtain ⟨y, rfl⟩ := hwCore a ha
    apply mem_nonStateSymList
    have hex : ∃ v : BigΓ', v ∈ L.reverse ∧ (MarkovTM0.Sym.sym v : FullSym Λ1to0) = y := by
      simpa [hwdef, List.mem_map] using ha
    obtain ⟨v, -, hv⟩ := hex
    rw [← hv]
    rfl
  have hraw := scanEmit_reaches_gen (M := (decM : Λfull Λ1to0)) (T := nonStateSymList)
    (emit := fun _ => ([] : Word (Λfull Λ1to0))) (fun a _ => by simp)
    w [] (Sum.inl (MarkovTM0.Sym.state q) :: rest) (by simp) hMR hMw hTmem
  have hflat : (w.map (fun _ : Λfull Λ1to0 => ([] : Word (Λfull Λ1to0)))).flatten = [] := by
    induction w with
    | nil => rfl
    | cons a w' ih => simpa using ih
  rw [List.nil_append, hflat, List.nil_append] at hraw
  rw [decActive_def]
  exact reaches_append_left hraw

/-- The same scan inside the full decoder. -/
theorem decoderProg_phase1_reaches (L : List BigΓ') (q : Λ1to0) (rest : Word (Λfull Λ1to0))
    (hrestM : (decM : Λfull Λ1to0) ∉ rest) :
    Reaches decoderProg
      (decM :: (((L.reverse.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ (Sum.inl (MarkovTM0.Sym.state q) :: rest)))
      (decM :: (Sum.inl (MarkovTM0.Sym.state q) :: rest)) := by
  rw [decoderProg_eq_active]
  exact reaches_append_left (decActive_phase1_reaches L q rest hrestM)

/-- **Phase 2, lifted.** Scanning `decM'` rightward across the relabelled right tape `R` and the
closing sentinel, tallying `K'.main`-`cons` cells, inside the active decoder block.  The prefix
`decSkipRules ++ decFoundRules` is pinned by `decM` (absent here) and its rules' right sides never
reintroduce `decM`, so `MarkovPosition.lean`'s `reaches_middle_of_pinnedBy` lifts the run;
`decCloseRule` is irrelevant leftover suffix. -/
theorem decActive_phase2_reaches (R : List BigΓ') (m : ℕ)
    (hm : ∀ n, (R.getI n).2 PartrecToTM2.K'.main =
      if n < m then some PartrecToTM2.Γ'.cons else none) :
    Reaches decActive
      (decM' :: (((R.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)]))
      (List.replicate m tallyL ++ [decM']) := by
  set w : Word (Λfull Λ1to0) :=
    ((R.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      ++ [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)] with hwdef
  have hwCore : ∀ x ∈ w, ∃ y : FullSym Λ1to0, x = Sum.inl y := by
    intro x hx
    simp only [hwdef, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨v, -, rfl⟩ | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hM'w : (decM' : Λfull Λ1to0) ∉ w := by
    intro hmem
    obtain ⟨y, hy⟩ := hwCore _ hmem
    simp [decM'] at hy
  have hTmem : ∀ a ∈ w, a ∈ fullSymList := by
    intro a ha
    obtain ⟨y, rfl⟩ := hwCore a ha
    exact mem_fullSymList y
  have hraw := scanEmit_reaches_gen (M := (decM' : Λfull Λ1to0)) (T := fullSymList)
    (emit := decTallyEmitFull) (fun a _ => decTallyEmitFull_not_mem_decM' a)
    w [] [] (by simp) (by simp) hM'w hTmem
  simp only [List.nil_append, List.append_nil] at hraw
  have hflateq : (w.map decTallyEmitFull).flatten = List.replicate m tallyL := by
    have hw2 : w.map decTallyEmitFull
        = ((R.map MarkovTM0.Sym.sym).map (decTallyEmit (Λ1to0 := Λ1to0))) ++ [[]] := by
      simp only [hwdef, List.map_append, List.map_map, List.map_singleton]
      rfl
    rw [hw2, List.flatten_append]
    simpa using flatten_decTallyEmit_eq R m hm
  rw [hflateq] at hraw
  have hp : PinnedBy [(decM : Λfull Λ1to0)]
      (decSkipRules ++ decFoundRules : Program (Λfull Λ1to0)) := by
    intro r hr
    refine ⟨decM, by simp, ?_⟩
    simp only [List.mem_append] at hr
    rcases hr with hr | hr
    · simp only [decSkipRules, scanEmitProg, List.mem_map] at hr
      obtain ⟨a, -, rfl⟩ := hr
      simp
    · simp only [decFoundRules, List.mem_map] at hr
      obtain ⟨q', -, rfl⟩ := hr
      simp
  have hu : ∀ M ∈ [(decM : Λfull Λ1to0)],
      M ∉ decM' :: (((R.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)]) := by
    intro M hM0
    simp only [List.mem_singleton] at hM0
    subst hM0
    simp only [List.mem_cons]
    push_neg
    refine ⟨by simp [decM, decM'], fun hmem => ?_⟩
    obtain ⟨y, hy⟩ := hwCore _ hmem
    simp [decM] at hy
  have hq : RhsAvoids [(decM : Λfull Λ1to0)] (decScanRules : Program (Λfull Λ1to0)) := by
    intro r hr M0 hM0
    simp only [List.mem_singleton] at hM0
    subst hM0
    simp only [decScanRules, scanEmitProg, List.mem_map] at hr
    obtain ⟨a, -, rfl⟩ := hr
    simp only [List.mem_append, List.mem_singleton]
    push_neg
    exact ⟨decTallyEmitFull_not_mem_decM a, by simp [decM, decM']⟩
  have hlift : Reaches (decSkipRules ++ decFoundRules ++ decScanRules ++ [decCloseRule]
      : Program (Λfull Λ1to0))
      (decM' :: (((R.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)]))
      (List.replicate m tallyL ++ [decM']) :=
    reaches_middle_of_pinnedBy hp hu hq hraw
  show Reaches decActive _ _
  rw [decActive_def]
  simpa only [List.append_assoc] using hlift

/-- The same scan inside the full decoder. -/
theorem decoderProg_phase2_reaches (R : List BigΓ') (m : ℕ)
    (hm : ∀ n, (R.getI n).2 PartrecToTM2.K'.main =
      if n < m then some PartrecToTM2.Γ'.cons else none) :
    Reaches decoderProg
      (decM' :: (((R.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)]))
      (List.replicate m tallyL ++ [decM']) := by
  rw [decoderProg_eq_active]
  exact reaches_append_left (decActive_phase2_reaches R m hm)

/-- **Phase 2 close.** Nothing remains after `decM'` finishes scanning: erase the marker and
halt, leaving exactly `unary m`. -/
theorem decActive_close_step (m : ℕ) :
    step decActive (List.replicate m tallyL ++ [decM'] : Word (Λfull Λ1to0))
      = .halt (List.replicate m tallyL) := by
  set w : Word (Λfull Λ1to0) := List.replicate m tallyL ++ [decM'] with hwdef
  have hscratch : ∀ x ∈ w, ∃ s : Scratch, x = Sum.inr s := by
    intro x hx
    simp only [hwdef, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ⟨Scratch.tally, List.eq_of_mem_replicate hx⟩
    · exact ⟨Scratch.decM', rfl⟩
  have h123 : ¬ Applies (decSkipRules ++ decFoundRules ++ decScanRules : Program (Λfull Λ1to0)) w :=
    not_applies_early_of_scratch hscratch
  have h1 : ¬ Applies (decSkipRules : Program (Λfull Λ1to0)) w := fun h =>
    h123 (applies_append.mpr (Or.inl (applies_append.mpr (Or.inl h))))
  have h2 : ¬ Applies (decFoundRules : Program (Λfull Λ1to0)) w := fun h =>
    h123 (applies_append.mpr (Or.inl (applies_append.mpr (Or.inr h))))
  have h3 : ¬ Applies (decScanRules : Program (Λfull Λ1to0)) w := fun h =>
    h123 (applies_append.mpr (Or.inr h))
  have hnotmemM' : (decM' : Λfull Λ1to0) ∉ (List.replicate m tallyL : Word (Λfull Λ1to0)) := by
    intro hmem
    exact decM'_ne_tallyL (List.eq_of_mem_replicate hmem)
  have hrw : rewriteFirst? decCloseRule.lhs decCloseRule.rhs w
      = some (List.replicate m tallyL) := by
    show rewriteFirst? [decM'] ([] : Word (Λfull Λ1to0))
      (List.replicate m tallyL ++ [decM']) = _
    rw [rewriteFirst?_skip ([] : Word (Λfull Λ1to0)) ([] : Word (Λfull Λ1to0))
      (List.replicate m tallyL) hnotmemM' [decM']]
    simp [rewriteFirst?, startsWith]
  show step decActive w = .halt (List.replicate m tallyL)
  rw [decActive_def, step_append_right h1]
  show step (decFoundRules ++ (decScanRules ++ [decCloseRule])) w = _
  rw [step_append_right h2]
  show step (decScanRules ++ [decCloseRule]) w = _
  rw [step_append_right h3]
  show step ([decCloseRule] : Program (Λfull Λ1to0)) w = _
  simp only [step, hrw]
  rfl

/-- The close step is driven by a *terminal* rule, so lifting it into the full decoder needs the
halting counterpart of `applies_of_step_next`: the halt lands on a strictly shorter word than the
one it started from, hence some rule of `decActive` must have fired. -/
theorem applies_decActive_close (m : ℕ) :
    Applies (decActive : Program (Λfull Λ1to0)) (List.replicate m tallyL ++ [decM']) := by
  refine applies_of_step_halt_ne (decActive_close_step m) ?_
  intro heq
  have hlen := congrArg List.length heq
  simp at hlen

/-! ### Marker discipline for the glued program

The decoder's rules must be shown never to *write* an encoder marker, so that a decoder run can be
lifted past the encoder's four conditional rules in `Models/PartrecGlue.lean` via
`MarkovPosition.lean`'s `reaches_middle_of_pinnedBy`. -/

theorem eq_tallyL_of_mem_decTallyEmit {a : FullSym Λ1to0} {x : Λfull Λ1to0}
    (hx : x ∈ decTallyEmit a) : x = tallyL := by
  cases a with
  | sym v =>
    simp only [decTallyEmit] at hx
    split at hx
    · simpa using hx
    · simp at hx
  | state _ => simp [decTallyEmit] at hx
  | blank => simp [decTallyEmit] at hx
  | end_ => simp [decTallyEmit] at hx

theorem eq_tallyL_of_mem_decTallyEmitFull {a x : Λfull Λ1to0}
    (hx : x ∈ decTallyEmitFull a) : x = tallyL := by
  cases a with
  | inl a => exact eq_tallyL_of_mem_decTallyEmit hx
  | inr b => simp [decTallyEmitFull] at hx

/-- **No decoder rule ever writes an encoder marker.**  Every right side of `decActive` is built
only from `decM`, `decM'`, `tallyL` and the empty word, and all three of those are distinct from
`encM` and `encM'`.  Together with `pinnedBy_encMarkers_firstFour` this is what lets a decoder run
be lifted past the encoder's four conditional rules in the glued program. -/
theorem rhsAvoids_encMarkers_decActive :
    RhsAvoids [(encM : Λfull Λ1to0), encM'] (decActive : Program (Λfull Λ1to0)) := by
  have hne : ∀ M ∈ [(encM : Λfull Λ1to0), encM'], M ≠ decM ∧ M ≠ decM' ∧ M ≠ tallyL := by
    intro M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · exact ⟨by simp [encM, decM], by simp [encM, decM'], encM_ne_tallyL⟩
    · exact ⟨by simp [encM', decM], by simp [encM', decM'], encM'_ne_tallyL⟩
  rw [decActive_def]
  intro r hr M hM
  obtain ⟨hMdecM, hMdecM', hMtally⟩ := hne M hM
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | hr | hr | hr
  · simp only [decSkipRules, scanEmitProg, List.mem_map] at hr
    obtain ⟨a, -, rfl⟩ := hr
    simpa using hMdecM
  · simp only [decFoundRules, List.mem_map] at hr
    obtain ⟨q', -, rfl⟩ := hr
    simpa using hMdecM'
  · simp only [decScanRules, scanEmitProg, List.mem_map] at hr
    obtain ⟨a, -, rfl⟩ := hr
    show M ∉ decTallyEmitFull a ++ [decM']
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hMtally (eq_tallyL_of_mem_decTallyEmitFull h)
    · exact hMdecM' (by simpa using h)
  · subst hr
    simp [decCloseRule]

/-- **The decoder's active run.**  Everything between the bootstrap step and the closing terminal
step, over `decActive` alone.  Factored out of `decoderProg_correct` because
`Models/PartrecGlue.lean` needs exactly this segment: in the glued program `decActive` and
`decStart` are separated by the relabelled core simulation, so the two cannot be lifted as a single
block. -/
theorem decActive_reaches_close (q : Λ1to0) (L R : List BigΓ') (m : ℕ)
    (hm : ∀ n, (R.getI n).2 PartrecToTM2.K'.main =
      if n < m then some PartrecToTM2.Γ'.cons else none) :
    Reaches decActive
      (decM :: (((L.reverse.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ (Sum.inl (MarkovTM0.Sym.state q) :: (((R.map MarkovTM0.Sym.sym).map
          (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) ++ [Sum.inl MarkovTM0.Sym.end_]))))
      (List.replicate m tallyL ++ [decM']) := by
  have hR : (decM : Λfull Λ1to0) ∉
      (((R.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)]) := by
    intro hmem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨v, -, hv⟩ | hv
    · simp [decM] at hv
    · simp [decM] at hv
  refine Reaches.trans (decActive_phase1_reaches L q _ hR) ?_
  refine Reaches.head (decActive_found_step q _ hR) ?_
  exact decActive_phase2_reaches (Λ1to0 := Λ1to0) R m hm

/-- The same close step inside the full decoder. -/
theorem decoderProg_close_step (m : ℕ) :
    step decoderProg (List.replicate m tallyL ++ [decM'] : Word (Λfull Λ1to0))
      = .halt (List.replicate m tallyL) := by
  rw [decoderProg_eq_active, step_append_left (applies_decActive_close m)]
  exact decActive_close_step m

/-- **The decoder's correctness theorem.** On the (relabelled) halted machine word
`encodeCfg q L R`, `decoderProg` produces exactly `unary m`, where `m` is the number of
`K'.main`-`cons` cells recorded in `R` — regardless of what `L` contains, matching the design
note at the top of this file. -/
theorem decoderProg_correct (q : Λ1to0) (L R : List BigΓ') (m : ℕ)
    (hm : ∀ n, (R.getI n).2 PartrecToTM2.K'.main =
      if n < m then some PartrecToTM2.Γ'.cons else none) :
    Outputs decoderProg
      ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      (List.replicate m tallyL) := by
  have hR : (decM : Λfull Λ1to0) ∉
      (((R.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ [Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0)]) := by
    intro hmem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨v, -, hv⟩ | hv
    · simp [decM] at hv
    · simp [decM] at hv
  have heq : (MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)
      = Sum.inl (MarkovTM0.Sym.end_ : FullSym Λ1to0) ::
        (((L.reverse.map MarkovTM0.Sym.sym).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
          ++ (Sum.inl (MarkovTM0.Sym.state q) :: (((R.map MarkovTM0.Sym.sym).map
            (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) ++ [Sum.inl MarkovTM0.Sym.end_]))) := by
    simp only [MarkovTM0.encodeCfg, MarkovTM0.encodeLSR, List.map_cons, List.map_append,
      List.map_singleton, List.map_nil]
  have hstep0 : step decoderProg
      ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      = .next (decM :: (((L.reverse.map MarkovTM0.Sym.sym).map
          (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
        ++ (Sum.inl (MarkovTM0.Sym.state q) :: (((R.map MarkovTM0.Sym.sym).map
          (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) ++ [Sum.inl MarkovTM0.Sym.end_])))) := by
    rw [heq]
    apply decoderProg_start_step
    intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨v, -, rfl⟩ | rfl | ⟨v, -, rfl⟩ | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hall : Reaches decoderProg
      ((MarkovTM0.encodeCfg q L R).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0))
      (List.replicate m tallyL ++ [decM']) := by
    refine Reaches.head hstep0 ?_
    rw [decoderProg_eq_active]
    exact reaches_append_left (decActive_reaches_close q L R m hm)
  exact outputs_of_reaches hall (outputs_of_step_halt (decoderProg_close_step m))

end ComputabilityEquivalence
