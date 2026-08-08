import ComputabilityEquivalence.Models.DetlovsBlocks

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false

/-!
# Detlovs-faithful compiler: the solo-control-letter discipline

Second layer of the constructor-induction proof of the Markov compilation
direction (design overview: `docs/ARCHITECTURE.md`), and the layer that makes the
remaining ones affordable.

A normal algorithm has no program counter.  The block specification
`MCompiled` (`Models/DetlovsBlocks.lean`) nonetheless demands three
semantic clauses of every compiled constructor, the third of which — the
**exit characterization**, "a reachable word carries the done marker only
if it *is* the exit" — quantifies over every word the block can reach.
Proving it by enumerating reachable words would cost more than the rest of
each constructor put together.

This file replaces that enumeration by a purely *syntactic* discipline.
`ctrlOf lo hi w` is the subword of control letters of `w`; a word is `Solo`
when it carries at most one, and a program is `SoloProg` when every rule
consumes exactly one control letter and produces at most one.  Firing a
rule replaces `L ++ lhs ++ R` by `L ++ rhs ++ R`, so control letters split
as `ctrlOf L ++ ctrlOf lhs ++ ctrlOf R`; with `ctrlOf lhs` of length one
inside a `Solo` word, `L` and `R` carry none, and the successor carries
exactly `ctrlOf rhs`.  So **`Solo` is preserved along every run**
(`solo_step`, `solo_reaches`) — the marker is the program counter, and the
discipline says there is only ever one of it.

Two payoffs:

* `not_applies_of_solo_done`: in a solo word carrying the done marker, the
  done marker is the *unique* control letter, so every rule's left side
  needs a control letter that is absent — nothing applies.  Hence
  `mcompiled_of_solo`: **clause 3 of `MCompiled` is free**, derivable from
  clause 1, clause 2 and the syntactic checks alone, via
  `stuck_reaches_eq`.  Every later constructor pays for its exit
  characterization with a `decide`-sized syntactic obligation.
* `reaches_embed_phase` / `step_embed_phase`: a *phase* of a block — a group
  of rules all keyed on one marker `M` — runs inside the whole block exactly
  as it runs standalone, because every other rule is pinned at a control
  letter the word does not contain (`PinnedAway`, `not_applies_of_pinnedAway`).
  This is what defeats the first-rule-priority hazard without any reasoning
  about rule order, and it lets the marker-travel primitives of
  `Models/MarkovPrimitives.lean` (`travelProg`, `travelLeftProg`,
  `eraseProg`) be dropped into a compiled block whole, with their existing
  `_reaches_gen` correctness lemmas.

Generic substrate added on the way (namespace `Markov`): the firing
decomposition `rewriteFirst?_decompose` (a successful rewrite really does
split the word around the left side), the rule extractor `step_next_rule`,
and `step_of_unique_result` — a step lemma that needs no rule-order
argument, only that every rule which matches at all produces the same word.
-/

namespace ComputabilityEquivalence

namespace Markov

variable {α : Type} [DecidableEq α]

/-! ## Rule firing: decomposition and uniqueness -/

/-- **A successful leftmost rewrite splits the word around the left side.**
The converse direction of `rewriteFirst?`'s definition, and the engine of
the solo discipline: it turns the operational fact "a rule fired" into the
structural fact `w = L ++ lhs ++ R`, on which the control-letter count is
computed. -/
theorem rewriteFirst?_decompose {l r : Word α} :
    ∀ {w w' : Word α}, rewriteFirst? l r w = some w' →
      ∃ L R : Word α, w = L ++ l ++ R ∧ w' = L ++ r ++ R := by
  intro w
  induction w with
  | nil =>
    intro w' h
    cases l with
    | nil =>
      refine ⟨[], [], rfl, ?_⟩
      simp only [rewriteFirst?] at h
      simp [← Option.some.inj h]
    | cons a as => simp [rewriteFirst?] at h
  | cons a tail ih =>
    intro w' h
    by_cases hsw : startsWith l (a :: tail) = true
    · rw [rewriteFirst?_cons_pos hsw] at h
      refine ⟨[], (a :: tail).drop l.length, ?_, ?_⟩
      · have ht : (a :: tail).take l.length = l :=
          (startsWith_eq_true_iff l (a :: tail)).mp hsw
        simp only [List.nil_append]
        conv_lhs => rw [← List.take_append_drop l.length (a :: tail)]
        rw [ht]
      · simp only [List.nil_append]
        exact (Option.some.inj h).symm
    · rw [Bool.not_eq_true] at hsw
      rw [rewriteFirst?_cons_neg hsw] at h
      cases ht : rewriteFirst? l r tail with
      | none => rw [ht] at h; simp at h
      | some t =>
        rw [ht] at h
        obtain ⟨L, R, h1, h2⟩ := ih ht
        refine ⟨a :: L, R, ?_, ?_⟩
        · rw [List.cons_append, List.cons_append, ← h1]
        · simp only [Option.map_some] at h
          rw [← Option.some.inj h, h2, List.cons_append, List.cons_append]

/-- **A non-terminal step is witnessed by some rule of the program.**
Deliberately forgets *which* rule fired (that is first-rule priority's
business); all the solo discipline needs is that the resulting word is the
image of some rule's left side, which is enough to bound its control
letters. -/
theorem step_next_rule {p : Program α} : ∀ {w w' : Word α},
    step p w = .next w' → ∃ r ∈ p, rewriteFirst? r.lhs r.rhs w = some w' := by
  induction p with
  | nil => intro w w' h; simp [step] at h
  | cons r rs ih =>
    intro w w' h
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | none =>
      simp only [step, hrw] at h
      obtain ⟨r', hr', h'⟩ := ih h
      exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩
    | some v =>
      by_cases ht : r.terminal = true
      · simp only [step, hrw, ht] at h
        exact absurd h (by simp)
      · rw [Bool.not_eq_true] at ht
        simp only [step, hrw, ht] at h
        exact ⟨r, List.mem_cons_self, by rw [hrw, StepResult.next.inj h]⟩

/-- **Order-free converse: if every rule that matches agrees on the answer,
that answer is the step.**

The usual way to compute `step p w` is to walk `p` and argue about which
rule comes first.  This lemma removes the walk: it suffices that *some*
rule matches and that *every* matching rule is non-terminal and produces
`w'`.  Under the solo discipline that hypothesis is cheap — at most one
rule can match a word carrying a single control letter — so per-constructor
proofs never reason about rule order. -/
theorem step_of_unique_result {w w' : Word α} : ∀ {p : Program α},
    (∃ r ∈ p, rewriteFirst? r.lhs r.rhs w = some w') →
    (∀ r ∈ p, ∀ v, rewriteFirst? r.lhs r.rhs w = some v →
      v = w' ∧ r.terminal = false) →
    step p w = .next w' := by
  intro p
  induction p with
  | nil =>
    intro hex _
    obtain ⟨r, hr, -⟩ := hex
    exact absurd hr List.not_mem_nil
  | cons r rs ih =>
    intro hex hall
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | some v =>
      obtain ⟨hv, hterm⟩ := hall r List.mem_cons_self v hrw
      subst hv
      simp [step, hrw, hterm]
    | none =>
      have hex' : ∃ r' ∈ rs, rewriteFirst? r'.lhs r'.rhs w = some w' := by
        obtain ⟨r', hr', h'⟩ := hex
        rcases List.mem_cons.mp hr' with rfl | hm
        · rw [hrw] at h'; simp at h'
        · exact ⟨r', hm, h'⟩
      simp only [step, hrw]
      exact ih hex' (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'))

end Markov

namespace Detlovs

open Markov

/-! ## The control-letter projection -/

/-- **The control letters of a word, in order.**  The block's own control
interval is `[lo, hi)`; data letters (`stick`, `sep`, `bnd`, all `<
dataBound ≤ lo`) and the caller's letters (outside `[lo, hi)` by `FrameOK`)
are dropped.  This is the surrogate for the program counter a normal
algorithm does not have. -/
def ctrlOf (lo hi : ℕ) (w : Word ℕ) : Word ℕ :=
  w.filter (fun x => decide (lo ≤ x ∧ x < hi))

theorem mem_ctrlOf {lo hi x : ℕ} {w : Word ℕ} :
    x ∈ ctrlOf lo hi w ↔ x ∈ w ∧ lo ≤ x ∧ x < hi := by
  simp [ctrlOf, List.mem_filter]

/-- `ctrlOf` is a monoid homomorphism on words — the fact the whole
discipline runs on, since firing a rule concatenates. -/
theorem ctrlOf_append {lo hi : ℕ} (u v : Word ℕ) :
    ctrlOf lo hi (u ++ v) = ctrlOf lo hi u ++ ctrlOf lo hi v := by
  simp [ctrlOf, List.filter_append]

theorem ctrlOf_cons {lo hi a : ℕ} {w : Word ℕ} :
    ctrlOf lo hi (a :: w) =
      if lo ≤ a ∧ a < hi then a :: ctrlOf lo hi w else ctrlOf lo hi w := by
  by_cases h : lo ≤ a ∧ a < hi <;> simp [ctrlOf, h]

/-- A word made only of foreign letters carries no control letters.  Used to
show the payload and the caller's frame are invisible to the discipline. -/
theorem ctrlOf_eq_nil {lo hi : ℕ} {w : Word ℕ}
    (h : ∀ x ∈ w, ¬ (lo ≤ x ∧ x < hi)) : ctrlOf lo hi w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : ¬ (lo ≤ a ∧ a < hi) := h a List.mem_cons_self
    have hw : ctrlOf lo hi w = [] := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [ctrlOf_cons, if_neg ha, hw]

/-- In a list of length at most one, any two members coincide.  The
pigeonhole behind "the control letter of a solo word is *the* control
letter". -/
theorem eq_of_mem_of_length_le_one {γ : Type} {l : List γ} (h : l.length ≤ 1)
    {a b : γ} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  cases l with
  | nil => exact absurd ha List.not_mem_nil
  | cons c t =>
    cases t with
    | nil => rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
    | cons d t' => simp only [List.length_cons] at h; omega

/-! ## The solo discipline -/

/-- **A word carries at most one control letter.**  The invariant that
stands in for "the machine is in exactly one state". -/
def Solo (lo hi : ℕ) (w : Word ℕ) : Prop := (ctrlOf lo hi w).length ≤ 1

/-- **Every rule consumes exactly one control letter and produces at most
one.**  Purely syntactic, hence `decide`-able on any concrete emitted
program.  "Exactly one" on the left is what pins rules (nothing fires in a
control-free word); "at most one" on the right is what preserves `Solo`,
with equality for ordinary steps and zero for a rule that retires the
marker. -/
def SoloProg (lo hi : ℕ) (p : Program ℕ) : Prop :=
  ∀ r ∈ p, (ctrlOf lo hi r.lhs).length = 1 ∧ (ctrlOf lo hi r.rhs).length ≤ 1

/-- **Every rule needs a control letter other than `M`.**  The certificate
that a group of rules is dormant while the word's marker is `M`; the
hypothesis on the *other* phases in `step_embed_phase`/`reaches_embed_phase`. -/
def PinnedAway (lo hi M : ℕ) (p : Program ℕ) : Prop :=
  ∀ r ∈ p, ∃ x ∈ r.lhs, (lo ≤ x ∧ x < hi) ∧ x ≠ M

/-! ### Decidability

As with the disciplines of `Models/DetlovsBlocks.lean`: bounded
quantification over finite lists, so `decide` settles each of these on a
concrete word or program.  The instances are stated explicitly because a
plain `def` returning `Prop` is not unfolded by typeclass resolution. -/

instance instDecidableSolo (lo hi : ℕ) (w : Word ℕ) : Decidable (Solo lo hi w) :=
  inferInstanceAs (Decidable ((ctrlOf lo hi w).length ≤ 1))

instance instDecidableSoloProg (lo hi : ℕ) (p : Program ℕ) :
    Decidable (SoloProg lo hi p) :=
  inferInstanceAs (Decidable (∀ r ∈ p,
    (ctrlOf lo hi r.lhs).length = 1 ∧ (ctrlOf lo hi r.rhs).length ≤ 1))

instance instDecidablePinnedAway (lo hi M : ℕ) (p : Program ℕ) :
    Decidable (PinnedAway lo hi M p) :=
  inferInstanceAs (Decidable (∀ r ∈ p, ∃ x ∈ r.lhs, (lo ≤ x ∧ x < hi) ∧ x ≠ M))

/-- The solo discipline subsumes `MCompiled`'s `LhsPinned` obligation, so
emitted blocks discharge it for free. -/
theorem lhsPinned_of_soloProg {lo hi : ℕ} {p : Program ℕ}
    (h : SoloProg lo hi p) : LhsPinned lo hi p := by
  intro r hr
  have h1 := (h r hr).1
  cases hc : ctrlOf lo hi r.lhs with
  | nil => rw [hc] at h1; simp at h1
  | cons x t =>
    have hx : x ∈ ctrlOf lo hi r.lhs := by rw [hc]; exact List.mem_cons_self
    obtain ⟨hxl, hxi⟩ := mem_ctrlOf.mp hx
    exact ⟨x, hxl, hxi⟩

/-- Control letters of a three-way split add up.  Combined with
`rewriteFirst?_decompose`, this is the arithmetic that `omega` closes in
`solo_step`. -/
theorem ctrlOf_length_split {lo hi : ℕ} (L u R : Word ℕ) :
    (ctrlOf lo hi (L ++ u ++ R)).length
      = (ctrlOf lo hi L).length + (ctrlOf lo hi u).length
        + (ctrlOf lo hi R).length := by
  simp only [ctrlOf_append, List.length_append]

/-- **`Solo` is a step invariant of a `SoloProg`.**  The word splits as
`L ++ lhs ++ R` with `‖ctrlOf lhs‖ = 1`, so a solo word forces
`ctrlOf L = ctrlOf R = []`, and the successor's count is `‖ctrlOf rhs‖ ≤ 1`. -/
theorem solo_step {lo hi : ℕ} {p : Program ℕ} (hp : SoloProg lo hi p)
    {w w' : Word ℕ} (hs : step p w = .next w') (hw : Solo lo hi w) :
    Solo lo hi w' := by
  obtain ⟨r, hr, hrw⟩ := step_next_rule hs
  obtain ⟨L, R, hwe, hw'e⟩ := rewriteFirst?_decompose hrw
  obtain ⟨hlhs, hrhs⟩ := hp r hr
  have hwlen : (ctrlOf lo hi L).length + (ctrlOf lo hi r.lhs).length
      + (ctrlOf lo hi R).length ≤ 1 := by
    have := hw
    unfold Solo at this
    rw [hwe, ctrlOf_length_split] at this
    exact this
  unfold Solo
  rw [hw'e, ctrlOf_length_split]
  omega

/-- …hence a run invariant: **every word a `SoloProg` reaches from a solo
word is solo**. -/
theorem solo_reaches {lo hi : ℕ} {p : Program ℕ} (hp : SoloProg lo hi p)
    {u w : Word ℕ} (h : Reaches p u w) : Solo lo hi u → Solo lo hi w := by
  induction h with
  | refl _ => exact id
  | head hs _ ih => exact fun hu => ih (solo_step hp hs hu)

/-- A marker in front of a control-free tail is solo — whether or not `M`
itself lies in `[lo, hi)`. -/
theorem solo_cons {lo hi M : ℕ} {w : Word ℕ} (h : ctrlOf lo hi w = []) :
    Solo lo hi (M :: w) := by
  unfold Solo
  rw [ctrlOf_cons, h]
  by_cases hM : lo ≤ M ∧ M < hi <;> simp [hM]

/-- **The calling convention is solo.**  A `cword` is `M` followed by the
unary encoding (letters `stick`/`sep`, both `< dataBound ≤ lo`), the
boundary `bnd` (likewise), and a `FrameOK` suffix (letters either
`< dataBound` or `≥ hi`) — so `M` is the only possible control letter.  This
is the base case that starts every block's `Solo` induction. -/
theorem solo_cword {lo hi M : ℕ} (hd : dataBound ≤ lo) {l : List ℕ}
    {suffix : Word ℕ} (hs : FrameOK lo hi suffix) :
    Solo lo hi (cword M l suffix) := by
  have hcw : cword M l suffix = M :: (encList stick sep l ++ bnd :: suffix) := rfl
  rw [hcw]
  refine solo_cons (ctrlOf_eq_nil ?_)
  intro x hx hxi
  have h0 : stick < dataBound := by decide
  have h1 : sep < dataBound := by decide
  have h2 : bnd < dataBound := by decide
  rcases List.mem_append.mp hx with hx | hx
  · rcases mem_encList hx with rfl | rfl
    · omega
    · omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · rcases hs x hx with h | h <;> omega

/-- Upgrade `Solo` to an exact reading: a solo word that *does* contain the
control letter `M` has `ctrlOf … = [M]` on the nose.  This is the form the
phase-embedding lemmas consume. -/
theorem ctrlOf_eq_singleton {lo hi M : ℕ} {w : Word ℕ}
    (hsolo : Solo lo hi w) (hM : M ∈ w) (hMi : lo ≤ M ∧ M < hi) :
    ctrlOf lo hi w = [M] := by
  have hmem : M ∈ ctrlOf lo hi w := mem_ctrlOf.mpr ⟨hM, hMi⟩
  cases hc : ctrlOf lo hi w with
  | nil => rw [hc] at hmem; exact absurd hmem List.not_mem_nil
  | cons x t =>
    cases t with
    | nil =>
      rw [hc] at hmem
      rw [List.mem_singleton.mp hmem]
    | cons y t' =>
      exfalso
      have := hsolo
      unfold Solo at this
      rw [hc] at this
      simp only [List.length_cons] at this
      omega

/-! ## The done marker terminates a solo block -/

/-- **A solo word carrying the done marker is stuck.**

`DoneFree (lo+1) p` says no rule's left side mentions the done marker.  A
solo word containing it has it as its *only* control letter, and every rule
of a `SoloProg` needs one on its left side — which therefore must be the
done marker, which no rule has.  So no left side is even a sub-multiset of
the word, and nothing applies.

The point of the whole file: it is what turns clause 3 of `MCompiled` from
a reachability enumeration into `stuck_reaches_eq`. -/
theorem not_applies_of_solo_done {lo hi : ℕ} {p : Program ℕ}
    (hp : SoloProg lo hi p) (hdf : DoneFree (lo + 1) p) (hhi : lo + 1 < hi)
    {w : Word ℕ} (hw : Solo lo hi w) (hdone : (lo + 1) ∈ w) : ¬ Applies p w := by
  have hmemd : (lo + 1) ∈ ctrlOf lo hi w :=
    mem_ctrlOf.mpr ⟨hdone, by omega, hhi⟩
  apply not_applies_of_not_mem
  intro r hr
  have hlhs := (hp r hr).1
  obtain ⟨x, hxc⟩ : ∃ x, x ∈ ctrlOf lo hi r.lhs := by
    cases hc : ctrlOf lo hi r.lhs with
    | nil => rw [hc] at hlhs; simp at hlhs
    | cons y t => exact ⟨y, List.mem_cons_self⟩
  obtain ⟨hxl, hxi⟩ := mem_ctrlOf.mp hxc
  refine ⟨x, hxl, fun hxw => ?_⟩
  have hxcw : x ∈ ctrlOf lo hi w := mem_ctrlOf.mpr ⟨hxw, hxi⟩
  have hxd : x = lo + 1 := eq_of_mem_of_length_le_one hw hxcw hmemd
  exact hdf r hr (hxd ▸ hxl)

/-- **Rules keyed on other markers are dormant.**  If the word's only
control letter is `M` and every rule of `p` demands a control letter `≠ M`,
then no rule of `p` applies.  The mechanism that makes rule *order*
irrelevant inside a compiled block. -/
theorem not_applies_of_pinnedAway {lo hi M : ℕ} {p : Program ℕ}
    (hP : PinnedAway lo hi M p) {w : Word ℕ} (hw : ctrlOf lo hi w = [M]) :
    ¬ Applies p w := by
  apply not_applies_of_not_mem
  intro r hr
  obtain ⟨x, hxl, hxi, hxM⟩ := hP r hr
  refine ⟨x, hxl, fun hxw => hxM ?_⟩
  have hx : x ∈ ctrlOf lo hi w := mem_ctrlOf.mpr ⟨hxw, hxi⟩
  rw [hw] at hx
  exact List.mem_singleton.mp hx

/-! ## Phase embedding -/

/-- **A marker-preserving program keeps the marker exactly.**  Sharper than
`solo_step`: when every rule both consumes and produces precisely `M`, the
word's control reading stays `[M]` rather than merely staying short.  The
shuttle gadgets of `Models/MarkovPrimitives.lean` (`travelProg`,
`travelLeftProg`, `eraseProg`) are all of this shape. -/
theorem ctrlOf_step_eq {lo hi M : ℕ} {p : Program ℕ}
    (hp : ∀ r ∈ p, ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M])
    {w w' : Word ℕ} (hs : step p w = .next w') (hw : ctrlOf lo hi w = [M]) :
    ctrlOf lo hi w' = [M] := by
  obtain ⟨r, hr, hrw⟩ := step_next_rule hs
  obtain ⟨L, R, hwe, hw'e⟩ := rewriteFirst?_decompose hrw
  obtain ⟨hl, hrh⟩ := hp r hr
  have hlen : (ctrlOf lo hi L).length + (ctrlOf lo hi r.lhs).length
      + (ctrlOf lo hi R).length = 1 := by
    rw [← ctrlOf_length_split, ← hwe, hw]
    rfl
  rw [hl] at hlen
  simp only [List.length_singleton] at hlen
  have hL0 : ctrlOf lo hi L = [] := by
    cases hc : ctrlOf lo hi L with
    | nil => rfl
    | cons a t => rw [hc] at hlen; simp only [List.length_cons] at hlen; omega
  have hR0 : ctrlOf lo hi R = [] := by
    cases hc : ctrlOf lo hi R with
    | nil => rfl
    | cons a t => rw [hc] at hlen; simp only [List.length_cons] at hlen; omega
  rw [hw'e, ctrlOf_append, ctrlOf_append, hL0, hR0, hrh]
  simp

/-- …and along a whole run.  Supplies the "inert at every intermediate
word" side condition of `reaches_append_right_of_inert`. -/
theorem ctrlOf_reaches_eq {lo hi M : ℕ} {p : Program ℕ}
    (hp : ∀ r ∈ p, ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M])
    {u w : Word ℕ} (h : Reaches p u w) :
    ctrlOf lo hi u = [M] → ctrlOf lo hi w = [M] := by
  induction h with
  | refl _ => exact id
  | head hs _ ih => exact fun hu => ih (ctrlOf_step_eq hp hs hu)

/-- **One step of a phase survives being surrounded by the rest of the
block.**  For `Q = P ++ prog ++ S`: the prefix `P` is dormant because it is
`PinnedAway` from the word's marker `M`, and the suffix `S` never gets a
look in because `prog` applies.  No hypothesis at all is needed on `S` — it
is shadowed by first-rule priority rather than fighting it.  Phase seams
(single rules that retire one marker and raise the next) are discharged
with this. -/
theorem step_embed_phase {lo hi M : ℕ} {Q P prog S : Program ℕ}
    (hQ : Q = P ++ prog ++ S) (hP : PinnedAway lo hi M P)
    {u v : Word ℕ} (hu : ctrlOf lo hi u = [M])
    (h : step prog u = .next v) : step Q u = .next v := by
  have happ : Applies prog u := applies_of_step_next h
  have hnp : ¬ Applies P u := not_applies_of_pinnedAway hP hu
  rw [hQ, List.append_assoc, step_append_right hnp, step_append_left happ]
  exact h

/-- **A whole phase run survives being surrounded by the rest of the
block.**  The marker-preserving hypothesis `hprog` keeps the prefix dormant
at *every* intermediate word, which is what a multi-step embedding needs and
`step_embed_phase` does not.

This is the lemma that lets `Models/MarkovPrimitives.lean`'s gadgets be
reused verbatim: `travel_reaches_gen`, `travelLeft_reaches_gen` and
`erase_reaches_gen` are proved for the gadget *alone*, and this transports
them into the emitted block unchanged.  `hQ` is stated as an equation (and
left-associated, `(P ++ prog) ++ S`) so call sites discharge it by
`simp [..., List.append_assoc]` on the concrete program. -/
theorem reaches_embed_phase {lo hi M : ℕ} {Q P prog S : Program ℕ}
    (hQ : Q = P ++ prog ++ S) (hP : PinnedAway lo hi M P)
    (hprog : ∀ r ∈ prog, ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M])
    {u v : Word ℕ} (hu : ctrlOf lo hi u = [M])
    (h : Reaches prog u v) : Reaches Q u v := by
  subst hQ
  have h1 : Reaches (P ++ prog) u v :=
    reaches_append_right_of_inert
      (fun w hw => not_applies_of_pinnedAway hP (ctrlOf_reaches_eq hprog hw hu)) h
  exact reaches_append_left (q := S) h1

/-! ## Packaging: clause 3 is free -/

/-- **`MCompiled` from clauses 1 and 2 plus syntax.**

The block-construction interface for every remaining constructor.  What a
caller must supply is the four syntactic disciplines — `LettersIn`,
`SoloProg`, `DoneFree`, `NonTerminal`, all `decide`-able on a concrete
program — plus the two *semantic* facts one actually has to prove about the
algorithm: it reaches the exit on each value (`hval`), and getting stuck
means the value existed (`hdom`).  Clause 3 of `MCompiled`, the exit
characterization, comes out for free.

The derivation: a reachable `w` mentioning the done marker is solo
(`solo_cword` + `solo_reaches`), hence stuck (`not_applies_of_solo_done`);
`hdom` then gives `(f v).Dom`, `hval` gives a genuine exit reachable from
the same start, that exit is itself stuck (`not_applies_done`), and
`stuck_reaches_eq` identifies the two.  `LhsPinned` is `lhsPinned_of_soloProg`.

Note the direction of work: `hdom` is used to *prove* clause 3, so a block
still owes a real argument that it cannot get stuck off-domain — the
discipline removes the enumeration, not the mathematics. -/
theorem mcompiled_of_solo {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    {prog : Program ℕ} {lo hi : ℕ}
    (hd : dataBound ≤ lo) (hhi : lo + 2 ≤ hi)
    (hL : LettersIn lo hi prog) (hsolo : SoloProg lo hi prog)
    (hdf : DoneFree (lo + 1) prog) (hnt : NonTerminal prog)
    (hval : ∀ (v : List.Vector ℕ n) (suffix : Word ℕ), FrameOK lo hi suffix →
      ∀ y, y ∈ f v →
        Reaches prog (cword lo v.toList suffix) (cword (lo + 1) [y] suffix))
    (hdom : ∀ (v : List.Vector ℕ n) (suffix : Word ℕ), FrameOK lo hi suffix →
      ∀ w, Reaches prog (cword lo v.toList suffix) w → ¬ Applies prog w →
        (f v).Dom) :
    MCompiled n f := by
  refine ⟨prog, lo, hi, hd, hhi, hL, lhsPinned_of_soloProg hsolo, hdf, hnt, ?_⟩
  intro v suffix hs
  refine ⟨hval v suffix hs, hdom v suffix hs, ?_⟩
  intro w hw hdone
  have hstart : Solo lo hi (cword lo v.toList suffix) := solo_cword hd hs
  have hwsolo : Solo lo hi w := solo_reaches hsolo hw hstart
  have hna : ¬ Applies prog w :=
    not_applies_of_solo_done hsolo hdf (by omega) hwsolo hdone
  have hdomv : (f v).Dom := hdom v suffix hs w hw hna
  refine ⟨(f v).get hdomv, Part.get_mem hdomv, ?_⟩
  exact stuck_reaches_eq hw hna (hval v suffix hs _ (Part.get_mem hdomv))
    (not_applies_done hd (lhsPinned_of_soloProg hsolo) hdf hs)

end Detlovs

end ComputabilityEquivalence
