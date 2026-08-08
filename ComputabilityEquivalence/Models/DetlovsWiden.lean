import ComputabilityEquivalence.Models.DetlovsReflect

-- Every binder in this file is written out.  With auto-bound implicits on, a
-- fixture named before it is defined silently becomes a universally
-- quantified variable and the `example` that was meant to pin down a numeral
-- turns into a weaker general claim; turning them off makes that a hard
-- error instead.
set_option autoImplicit false

/-!
# Detlovs compiler: discipline plumbing

`Models/DetlovsReflect.lean` gave the two transport lemmas the `comp` case runs on
(`reaches_embed_nested`, `exists_stuck_nested`).  Both are stated against the
nested-interval predicates `Confined` and `KeyedOutside`, and neither says
where those hypotheses come from.  This file is the answer: it turns the
*syntactic* disciplines this file has to move — `LettersIn`, `SoloProg` and
`LhsPinned`, which a compiled block carries; `LhsMarkedIn`, which an emitted
gadget carries; and `FrameOK`, which a caller hands *down* rather than
carries — into the nested-interval form, and makes each of them survive the
two interval moves a composite performs.  (A `Block` carries `DoneFree` and
`NonTerminal` too; those are not transported here.)

Throughout the prose and the display blocks below, `enc l` abbreviates
`encList stick sep l`; every Lean statement spells it out.

There are exactly two moves, and they go in opposite directions:

* **Widening.**  A callee's own disciplines are stated for its private
  interval `[a, c)`; the composite must read them at its own wider `[lo, hi)`.
  `lettersIn_mono` and `lhsPinned_mono` (`Models/DetlovsRelocate.lean`)
  already do this.  `soloProg_mono` is added here — and it is the one that
  does **not** widen for free.
* **Narrowing.**  The composite's frame discipline is stated for `[lo, hi)`;
  each callee must read it at its own `[a, c)`.  `frameOK_mono`
  (`Models/DetlovsReflect.lean`) does this, and `frameOK_stage` packages the
  form a stage hand-off actually produces.

## The one genuine obstruction

Three program disciplines have to move in the widening direction:
`LettersIn`, `LhsPinned` and `SoloProg`.  The first two widen outright
(`lettersIn_mono`, `lhsPinned_mono`).  The third does not.

`SoloProg lo hi p` counts: it says each left side carries **exactly one**
letter of `[lo, hi)`, and each right side at most one.  A rule keyed on a
marker of `[lo, hi)` but also mentioning some letter that is outside
`[lo, hi)` yet inside `[lo', hi')` is `SoloProg` for the narrow interval and
not for the wide one; `wBad` in the audit section below is exactly that.
What rules it out is `LettersIn lo hi p`, which says the extra letters are
not there to be counted — every letter is either a data letter (below
`dataBound ≤ lo'`) or already inside `[lo, hi)`.  So `soloProg_mono` takes
`LettersIn` as a hypothesis, and the proof goes through a genuine equality of
control projections, `ctrlOf_widen`, rather than an inclusion.

The word-level `Solo` asks only for a bound, `≤ 1`, not for an exact count.
Under the same letter certificate the projection can only shrink
(`ctrlOf_length_le`), so `solo_mono` holds for *any* interval whose lower end
is at least `dataBound`, widening or not, and carries no containment
hypothesis at all.  The exact-count clause on left sides is what makes
`SoloProg` the harder one: dropping either of `soloProg_mono`'s two interval
hypotheses genuinely breaks it, and both failures are exhibited below.

Non-monotonicity is not peculiar to `SoloProg`, though — it is only peculiar
among the disciplines that move in the widening direction.  Each
nested-interval predicate moves one way and fails the other: `FrameOK`
narrows, `Confined` narrows in its outer interval and widens in its inner
one, and `KeyedOutside` does the reverse.  Every one of those failures is
exhibited on numerals in the audit section.

## `KeyedOutside` from disjointness

The remaining bulk is the bridge into `KeyedOutside`.  A composite's prefix
is a concatenation of other stages' gadgets and other callees' blocks, and
what is known about each of them is that its left sides are pinned to some
window `[a, c)` — `LhsPinned` for a block (via `Block.lhsPinned`),
`LhsMarkedIn` for a gadget.  Whenever that window misses the callee's
interval, `keyedOutside_of_lhsPinned` / `keyedOutside_of_lhsMarkedIn` deliver
`KeyedOutside`, and `keyedOutside_append` glues the pieces.  Because marker
allocation is greedy — each stage placed above everything laid down so far —
the disjointness side conditions are `≤`-chains and never need arranging in
advance.
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-! ## Widening the control projection

`ctrlOf` is a `filter`, so two intervals that classify the letters of a word
identically give literally the same projection.  That equality, not any
inequality, is what carries a counting discipline across an interval change.
-/

/-- **Two intervals that agree on the letters of a word give the same control
projection.** -/
theorem ctrlOf_congr {lo hi lo' hi' : ℕ} {w : Word ℕ}
    (h : ∀ x ∈ w, ((lo ≤ x ∧ x < hi) ↔ (lo' ≤ x ∧ x < hi'))) :
    ctrlOf lo hi w = ctrlOf lo' hi' w :=
  List.filter_congr fun x hx => decide_eq_decide.mpr (h x hx)

/-- **Widening leaves the control projection alone**, provided every letter of
the word is already either data or a control letter of the narrow interval.

This is the substance behind `soloProg_mono`: the wide interval sees no letter
the narrow one did not, so a *count* is preserved and not merely bounded. -/
theorem ctrlOf_widen {lo hi lo' hi' : ℕ} (hd : dataBound ≤ lo') (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') {w : Word ℕ}
    (hw : ∀ x ∈ w, x < dataBound ∨ (lo ≤ x ∧ x < hi)) :
    ctrlOf lo' hi' w = ctrlOf lo hi w := by
  refine (ctrlOf_congr ?_).symm
  intro x hx
  rcases hw x hx with h | h <;> constructor <;> intro hc <;> omega

/-- **Any interval above `dataBound` projects to no more than the certified
one.**

The bound half of `ctrlOf_widen`, and it needs no relation between the two
intervals whatsoever: a letter the new interval keeps is at least
`lo' ≥ dataBound`, so `hw` places it inside `[lo, hi)` as well.  Where
`ctrlOf_widen` is what an exact count needs, this is all a bound needs, and
it is what lets `solo_mono` drop both containment hypotheses. -/
theorem ctrlOf_length_le {lo hi lo' hi' : ℕ} (hd : dataBound ≤ lo')
    {w : Word ℕ} (hw : ∀ x ∈ w, x < dataBound ∨ (lo ≤ x ∧ x < hi)) :
    (ctrlOf lo' hi' w).length ≤ (ctrlOf lo hi w).length := by
  simp only [ctrlOf, ← List.countP_eq_length_filter]
  refine List.countP_mono_left ?_
  intro x hx h
  simp only [decide_eq_true_eq] at h ⊢
  rcases hw x hx with h' | h' <;> omega

/-- **The solo discipline widens — but only against `LettersIn`.**

The other two widening-direction disciplines are monotone outright
(`lettersIn_mono` and `lhsPinned_mono`, both `Models/DetlovsRelocate.lean`).
This one is not, because its left-side clause is an exact count;
`LettersIn lo hi p` is exactly the certificate that the wider interval finds
nothing new to count.  `wBad` in the audit section below is what goes wrong
without it.

`lhsMarkedIn_mono` (`Models/DetlovsRegions.lean`) is not a fourth member of
that group: it widens a gadget's *window* `[a, c)` at a fixed control
interval `[lo, hi)`, which is a different move. -/
theorem soloProg_mono {lo hi lo' hi' : ℕ} {p : Program ℕ}
    (h : SoloProg lo hi p) (hL : LettersIn lo hi p) (hd : dataBound ≤ lo')
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : SoloProg lo' hi' p := by
  intro r hr
  rw [ctrlOf_widen hd h1 h2 (hL r hr).1, ctrlOf_widen hd h1 h2 (hL r hr).2]
  exact h r hr

/-- **`Solo` survives any interval whose lower end is above `dataBound`.**

The word-level companion.  Because `Solo` is a bound rather than a count,
`ctrlOf_length_le` suffices and no containment between the intervals is
needed: the composite reads a callee's `Solo` at its own wider interval, and
a stage may equally read a word's `Solo` at a narrower one. -/
theorem solo_mono {lo hi lo' hi' : ℕ} {w : Word ℕ} (h : Solo lo hi w)
    (hd : dataBound ≤ lo')
    (hw : ∀ x ∈ w, x < dataBound ∨ (lo ≤ x ∧ x < hi)) : Solo lo' hi' w :=
  le_trans (ctrlOf_length_le hd hw) h

/-! ## `KeyedOutside` from a disjoint window -/

theorem keyedOutside_append {lo hi lo' hi' : ℕ} {p q : Program ℕ}
    (hp : KeyedOutside lo hi lo' hi' p) (hq : KeyedOutside lo hi lo' hi' q) :
    KeyedOutside lo hi lo' hi' (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · exact hq r h

/-- **The outer interval widens.**  Enlarging the composite's own interval
cannot invalidate a dormancy certificate: the marker a rule demands is still
one of the composite's, and still not the callee's. -/
theorem keyedOutside_mono_outer {lo hi lo' hi' L H : ℕ} {p : Program ℕ}
    (h : KeyedOutside lo hi lo' hi' p) (h1 : L ≤ lo) (h2 : hi ≤ H) :
    KeyedOutside L H lo' hi' p := by
  intro r hr
  obtain ⟨x, hx, hout, hin⟩ := h r hr
  exact ⟨x, hx, ⟨by omega, by omega⟩, hin⟩

/-- **The inner interval shrinks.**  A rule that avoids the callee's whole
interval avoids any part of it. -/
theorem keyedOutside_mono_inner {lo hi lo' hi' a b : ℕ} {p : Program ℕ}
    (h : KeyedOutside lo hi lo' hi' p) (h1 : lo' ≤ a) (h2 : b ≤ hi') :
    KeyedOutside lo hi a b p := by
  intro r hr
  obtain ⟨x, hx, hout, hin⟩ := h r hr
  exact ⟨x, hx, hout, fun hc => hin ⟨by omega, by omega⟩⟩

/-- **A program pinned to a window disjoint from the callee's interval is
keyed outside it.**

This is the bridge the composite's prefix is assembled from.  `LhsPinned a c`
is what a compiled block carries for its own interval (`Block.lhsPinned`), so
the whole side condition is `lo ≤ a`, `c ≤ hi`, and the callee sitting wholly
below or wholly above — three `≤`s that greedy marker allocation supplies. -/
theorem keyedOutside_of_lhsPinned {lo hi lo' hi' a c : ℕ} {p : Program ℕ}
    (h : LhsPinned a c p) (h1 : lo ≤ a) (h2 : c ≤ hi)
    (hdisj : c ≤ lo' ∨ hi' ≤ a) : KeyedOutside lo hi lo' hi' p := by
  intro r hr
  obtain ⟨x, hx, hx1, hx2⟩ := h r hr
  refine ⟨x, hx, ⟨by omega, by omega⟩, ?_⟩
  rcases hdisj with hd | hd <;> omega

/-- The window half of `LhsMarkedIn`.  `lhsPinned_of_lhsMarkedIn`
(`Models/DetlovsRegions.lean`) keeps the *control-interval* half; this keeps
the other one, which is the half a disjointness argument needs. -/
theorem lhsPinned_window_of_lhsMarkedIn {lo hi a c : ℕ} {p : Program ℕ}
    (h : LhsMarkedIn lo hi a c p) : LhsPinned a c p := by
  intro r hr
  obtain ⟨x, hx, -, hwin⟩ := h r hr
  exact ⟨x, hx, hwin⟩

/-- **A gadget marked in a disjoint window is keyed outside the callee.**  The
same bridge for the emitted gadgets — `fetchProg`, `joinProg`, `dropProg`,
the relays — which carry `LhsMarkedIn` rather than a bare `LhsPinned`.  No
`lo ≤ a` or `c ≤ hi` is needed here: `LhsMarkedIn` already places the trigger
letter inside `[lo, hi)`. -/
theorem keyedOutside_of_lhsMarkedIn {lo hi lo' hi' a c : ℕ} {p : Program ℕ}
    (h : LhsMarkedIn lo hi a c p) (hdisj : c ≤ lo' ∨ hi' ≤ a) :
    KeyedOutside lo hi lo' hi' p := by
  intro r hr
  obtain ⟨x, hx, hctrl, hwin⟩ := h r hr
  refine ⟨x, hx, hctrl, ?_⟩
  rcases hdisj with hd | hd <;> omega

/-- **An earlier or later callee is dormant on this callee's words.**  The
`Block` form of `keyedOutside_of_lhsPinned`, and the one the stage chain
instantiates once per sibling stage.  It *is* that lemma applied to
`B.lhsPinned`, so its three side conditions are literally that lemma's. -/
theorem Block.keyedOutside {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    {prog : Program ℕ} {a c lo hi lo' hi' : ℕ} (B : Block n f prog a c)
    (h1 : lo ≤ a) (h2 : c ≤ hi) (hdisj : c ≤ lo' ∨ hi' ≤ a) :
    KeyedOutside lo hi lo' hi' prog :=
  keyedOutside_of_lhsPinned B.lhsPinned h1 h2 hdisj

/-! ## `Confined` bookkeeping -/

theorem confined_append {lo hi lo' hi' : ℕ} {u v : Word ℕ}
    (hu : Confined lo hi lo' hi' u) (hv : Confined lo hi lo' hi' v) :
    Confined lo hi lo' hi' (u ++ v) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hu x h
  · exact hv x h

/-- **A word with no outer markers at all is confined to anything.**  The
frame of a composite word is of this shape, so a hand-off never has to say
anything about it beyond `FrameOK`. -/
theorem confined_of_inert {lo hi lo' hi' : ℕ} {w : Word ℕ}
    (h : Inert lo hi w) : Confined lo hi lo' hi' w := by
  intro x hx hc
  rcases h x hx with h' | h' <;> omega

/-- **The outer interval narrows.**  Fewer letters count as outer markers, so
the constraint is weaker. -/
theorem confined_mono_outer {lo hi lo' hi' L H : ℕ} {w : Word ℕ}
    (h : Confined lo hi lo' hi' w) (h1 : lo ≤ L) (h2 : H ≤ hi) :
    Confined L H lo' hi' w := fun x hx hc => h x hx ⟨by omega, by omega⟩

/-- **The inner interval widens.**  More markers are permitted, so the
constraint is weaker. -/
theorem confined_mono_inner {lo hi lo' hi' a b : ℕ} {w : Word ℕ}
    (h : Confined lo hi lo' hi' w) (h1 : a ≤ lo') (h2 : hi' ≤ b) :
    Confined lo hi a b w := by
  intro x hx hc
  obtain ⟨h3, h4⟩ := h x hx hc
  exact ⟨by omega, by omega⟩

/-! ## `FrameOK` and `Inert`

The two are the same predicate under two names — `Inert` is stated for the
letters a *run* must not disturb, `FrameOK` for the letters a *caller* hands
down — and the bridge in each direction is the identity, `:= h`
(`inert_of_frameOK` is at `Models/DetlovsLeaves.lean`).  Keeping the names
apart is what makes a hand-off readable, so the bridges are stated rather
than the predicate collapsed.

Two consequences worth stating rather than leaving implicit.  First,
`frameOK_of_inert`'s hypothesis and its conclusion are the *same*
proposition, so the audit's blanket claim that every hypothesis is dropped
and its failure exhibited is satisfied for this one only in the letter: any
`¬ FrameOK` example below is simultaneously the negated hypothesis and the
negated conclusion.  Second, that same identity is what makes `¬ FrameOK` a
sound stand-in for `¬ Inert` further down: there is no `Decidable` instance
for `Inert` to negate directly, and what turns a decided `¬ FrameOK` into the
`¬ Inert` that is wanted is `frameOK_of_inert`'s own direction,
`Inert → FrameOK`, contraposed.  That direction alone would already be sound;
the identity gives the converse too, so the stand-in is not merely sufficient
but exactly as strong as the thing it stands in for. -/

theorem frameOK_of_inert {lo hi : ℕ} {w : Word ℕ} (h : Inert lo hi w) :
    FrameOK lo hi w := h

theorem frameOK_append {lo hi : ℕ} {u v : Word ℕ} (hu : FrameOK lo hi u)
    (hv : FrameOK lo hi v) : FrameOK lo hi (u ++ v) :=
  frameOK_of_inert (inert_append (inert_of_frameOK hu) (inert_of_frameOK hv))

/-- **The frame a stage hands its callee.**

The word a stage hands down is

    M' :: enc v ++ bnd :: (enc acc ++ bnd :: (enc v ++ bnd :: U))

— that is what `fetch_reaches_enc` produces, and `cword_fetch` below is the
`rfl` that says so.  The callee is entered at `M'` on the *first* encoded
region, so what it sees as its frame is everything from the second region on:
`enc acc ++ bnd :: (enc v ++ bnd :: U)`, the accumulator followed by the
master copy of the tuple followed by the caller's own tail.

So the caller's `FrameOK lo hi` has to survive two encoded regions being
parked in front of it *and* being read at the callee's narrower interval.
That is `frameOK_encList` twice and then `frameOK_mono`, which is exactly
what every hand-off of the stage chain needs and is packaged here so the
chain induction can discharge it in one step.  In the intended instance `l₁`
is the accumulator and `l₂` the argument tuple, and the word is exactly the
frame of the callee's entry `cword` — `cword_fetch` below is the identity
that says so.  No separate call-site alias is stated for that instance: with
`l₁` and `l₂` already universally quantified, one would be this lemma with
its binders renamed rather than a specialisation of it. -/
theorem frameOK_stage {lo hi lo' hi' : ℕ} (hd : dataBound ≤ lo)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) (l₁ l₂ : List ℕ) {s : Word ℕ}
    (h : FrameOK lo hi s) :
    FrameOK lo' hi'
      (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ bnd :: s)) :=
  frameOK_mono h1 h2 (frameOK_encList hd l₁ (frameOK_encList hd l₂ h))

/-- **The two-region shape is the gadget's, not a guess.**

`fetch_reaches_enc` (`Models/DetlovsFetch.lean`) lands on

    M' :: (enc v ++ bnd :: (enc acc ++ bnd :: (enc v ++ bnd :: U)))

and a callee invoked at `M'` on the argument tuple `v` expects
`cword M' v frame`.  Those two are the same word — `::` binds tighter than
`++`, so `cword` splits off exactly the first encoded region — which pins the
callee's frame to `enc acc ++ bnd :: (enc v ++ bnd :: U)`: the accumulator, the
master copy of the tuple, and only then the caller's own tail.  That is the
argument `frameOK_stage` is stated at, and this `rfl` is why. -/
theorem cword_fetch (M' : ℕ) (acc v : List ℕ) (U : Word ℕ) :
    cword M' v (encList stick sep acc ++ bnd ::
        (encList stick sep v ++ bnd :: U)) =
      M' :: (encList stick sep v ++ bnd :: (encList stick sep acc ++ bnd ::
        (encList stick sep v ++ bnd :: U))) :=
  rfl

/-- **The fetch run, in calling-convention form.**

The shape claim above, machine-checked rather than asserted: this is
`fetch_reaches_enc` verbatim, with both endpoints written as `cword`s.  It
type-checks only because `cword b acc (enc v ++ bnd :: U)` *is* the gadget's
source word and `cword M' v (enc acc ++ bnd :: (enc v ++ bnd :: U))` *is* its
target — so a stage may read its own entry word and its callee's entry word
through the calling convention throughout, and never unfold `fetchProg`'s
output by hand.  The frame hypothesis is stated as `FrameOK` (what a caller
carries) rather than `Inert` (what the gadget asks for); the bridge is
`inert_of_frameOK`. -/
theorem fetch_reaches_cword {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    (acc v : List ℕ) {U : Word ℕ} (hU : FrameOK lo hi U) :
    Reaches Q (cword b acc (encList stick sep v ++ bnd :: U))
      (cword M' v (encList stick sep acc ++ bnd ::
        (encList stick sep v ++ bnd :: U))) :=
  fetch_reaches_enc hQ hd hlo hhi hP acc v (inert_of_frameOK hU)

/-! ## Audit

Every lemma above is *applied* to numerals below, so each is exercised rather
than having its conclusion re-decided.  Each hypothesis is then dropped in
turn and the resulting failure exhibited, with the exceptions listed and
justified under "Hypotheses with no control" at the end of this section.

The numbers mimic the intended layout: the composite owns `[3, 20)`, the
callee `[10, 13)`, and `dataBound = 3`. -/

/-! ### `soloProg_mono` and its `LettersIn` hypothesis

The positive instance first: a rule keyed on the callee's marker `10`, whose
only other left-side letter is data, and which hands control to `11` — a
second marker of the callee's own interval, not a data letter. -/

private def wGood : Program ℕ := [⟨[10, 0], [0, 11], false⟩]

example : SoloProg 10 13 wGood := by decide
example : LettersIn 10 13 wGood := by decide
example : SoloProg 3 20 wGood := by decide

/-- …and the same conclusion *through the lemma*, so the widening step is
exercised and not merely its result re-decided. -/
example : SoloProg 3 20 wGood :=
  soloProg_mono (lo := 10) (hi := 13) (by decide) (by decide) (by decide)
    (by omega) (by omega)

/-- The two projection lemmas the widening runs on, likewise applied. -/
example : ctrlOf 10 13 [10, 0] = ctrlOf 3 20 [10, 0] := ctrlOf_congr (by decide)

example : ctrlOf 3 20 [10, 0] = ctrlOf 10 13 [10, 0] :=
  ctrlOf_widen (lo := 10) (hi := 13) (by decide) (by omega) (by omega)
    (by decide)

/-- `ctrlOf_length_le` needs no containment, so it applies where
`ctrlOf_widen` does not: here the interval moves *up*, and the projection
duly shrinks from one letter to none. -/
example : (ctrlOf 11 20 [10, 0]).length ≤ (ctrlOf 10 13 [10, 0]).length :=
  ctrlOf_length_le (lo := 10) (hi := 13) (by decide) (by decide)

/-- Its two hypotheses, dropped.  Without `dataBound ≤ lo'` the separator
`sep = 1` starts counting; without the letter certificate the stray letter
`7` does. -/
example : ¬ ((ctrlOf 1 20 [10, 1]).length ≤ (ctrlOf 10 13 [10, 1]).length) := by
  decide

example : ¬ ((ctrlOf 3 20 [10, 7]).length ≤ (ctrlOf 10 13 [10, 7]).length) := by
  decide

/-- The word-level companion, applied in both directions — widening to the
composite's interval and narrowing to a sliver — since `solo_mono` carries no
containment hypothesis. -/
example : Solo 10 13 [10, 0, 0, 2] := by decide

example : Solo 3 20 [10, 0, 0, 2] :=
  solo_mono (lo := 10) (hi := 13) (by decide) (by decide) (by decide)

example : Solo 11 12 [10, 0, 0, 2] :=
  solo_mono (lo := 10) (hi := 13) (by decide) (by decide) (by decide)

/-- The narrowing direction lands on an *empty* projection, so the bound it
delivers is `0 ≤ 1`.  That is not a weakness of the example but the reason
`solo_mono` is stated as a bound at all: at this move `ctrlOf_widen`'s
equality is outright false, and only `ctrlOf_length_le` survives. -/
example : ctrlOf 11 12 [10, 0, 0, 2] = [] := rfl
example : ctrlOf 10 13 [10, 0, 0, 2] = [10] := rfl
example : ctrlOf 11 12 [10, 0, 0, 2] ≠ ctrlOf 10 13 [10, 0, 0, 2] := by decide

/-- `solo_mono`'s two remaining hypotheses, dropped.  The certificate `hw`
fails at `7`, and `dataBound ≤ lo'` fails at `lo' = 1`, where `sep = 1`
counts. -/
example : Solo 10 13 [10, 7] := by decide
example : ¬ Solo 3 20 [10, 7] := by decide

example : Solo 10 13 [10, 1] := by decide
example : ¬ Solo 1 20 [10, 1] := by decide

/-- And `h` itself: a word already carrying two of the callee's markers is
`Solo` for no interval containing both. -/
example : ¬ Solo 10 13 [10, 11] := by decide
example : ¬ Solo 3 20 [10, 11] := by decide

/-- `soloProg_mono`'s `LettersIn` hypothesis, dropped.  `wBad` is keyed on
`10`, so it is `SoloProg` for the callee's own interval — but it also
mentions `7`, which is a *composite* marker.  Widen and the count goes to
two. -/
private def wBad : Program ℕ := [⟨[10, 7], [10, 7], false⟩]

example : SoloProg 10 13 wBad := by decide
example : ¬ LettersIn 10 13 wBad := by decide
example : ¬ SoloProg 3 20 wBad := by decide

/-- The count, exhibited: one control letter at the callee's interval, two at
the composite's. -/
example : ctrlOf 10 13 [10, 7] = [10] := rfl
example : ctrlOf 3 20 [10, 7] = [10, 7] := rfl

/-- `ctrlOf_widen`'s conclusion is an *equality*, and it fails here — which is
why `soloProg_mono` cannot be proved by an inclusion.  This is also the
control for `ctrlOf_widen`'s own certificate `hw`, which fails at `7`. -/
example : ctrlOf 3 20 [10, 7] ≠ ctrlOf 10 13 [10, 7] := by decide

/-- `soloProg_mono`'s `SoloProg` hypothesis, dropped: a rule carrying two of
the callee's markers satisfies `LettersIn` but no `SoloProg`, at either
interval. -/
private def wTwo : Program ℕ := [⟨[10, 11], [10, 11], false⟩]

example : LettersIn 10 13 wTwo := by decide
example : ¬ SoloProg 10 13 wTwo := by decide
example : ¬ SoloProg 3 20 wTwo := by decide

/-- `dataBound ≤ lo'` is load-bearing too: drop it and the data letters
themselves start counting.  At `lo' = 1` the separator `sep = 1` is a control
letter of `[1, 20)`. -/
example : ctrlOf 1 20 [10, 0] = [10] := rfl
example : ctrlOf 1 20 [10, 1] = [10, 1] := rfl
example : ctrlOf 1 20 [10, 1] ≠ ctrlOf 10 13 [10, 1] := by decide
example : ¬ SoloProg 1 20 [⟨[10, 1], [10, 1], false⟩] := by decide
example : SoloProg 10 13 [⟨[10, 1], [10, 1], false⟩] := by decide
example : LettersIn 10 13 [⟨[10, 1], [10, 1], false⟩] := by decide

/-- And the two containment hypotheses, dropped one at a time.  `wGood`'s
trigger `10` leaves the interval from below when `lo'` climbs past it, and
from above when `hi'` drops below it; either way the exact-count clause on
left sides goes from one to zero, and `ctrlOf_widen`'s equality fails at the
same two numerals, on `wGood`'s own left side. -/
example : ¬ SoloProg 11 20 wGood := by decide
example : ctrlOf 11 20 [10, 0] = [] := rfl
example : ctrlOf 11 20 [10, 0] ≠ ctrlOf 10 13 [10, 0] := by decide

example : ¬ SoloProg 3 10 wGood := by decide
example : ctrlOf 3 10 [10, 0] = [] := rfl
example : ctrlOf 3 10 [10, 0] ≠ ctrlOf 10 13 [10, 0] := by decide

/-- `hi'` has to fall *past* the trigger and not merely towards it.  At
`[3, 11)` the trigger `10` is still inside, so `wGood` is still `SoloProg`
there and nothing has been dropped; that is why the second drop above is
stated at `[3, 10)`. -/
example : SoloProg 3 11 wGood := by decide

/-- A disagreement of the same kind at a third pair of intervals, on a bare
word rather than on a program, which shows it is the interval and not the
rule shape that decides it: `12` lies in `[10, 13)` but not in `[3, 11)`, so
the two filters differ already on the one-letter word — while on `wGood`'s
own left side, at those very same two intervals, they agree.  That is the
whole content of the widening hypotheses: which letters the move admits, not
which rules use them. -/
example : ctrlOf 3 11 [12] = [] := rfl
example : ctrlOf 10 13 [12] = [12] := rfl
example : ctrlOf 3 11 [12] ≠ ctrlOf 10 13 [12] := by decide
example : ctrlOf 3 11 [10, 0] = ctrlOf 10 13 [10, 0] := rfl

/-! ### `keyedOutside_of_lhsPinned` and its disjointness

`wBelow` is a stage sitting below the callee, `wAbove` one above it; both are
keyed outside `[10, 13)`, and so is their union. -/

private def wBelow : Program ℕ := [⟨[7], [8], false⟩, ⟨[8, 0], [0, 8], false⟩]

private def wAbove : Program ℕ := [⟨[15], [16], false⟩]

/-- The counterexample stage, kept here beside the other two because it is
needed in three roles below: as the bad half of a concatenation, as the
control for the disjointness hypothesis of *both* bridge lemmas, and as the
dropped input of both `keyedOutside_mono` lemmas.  Its window `[11, 12)` sits
strictly *inside* the callee's `[10, 13)` — this is the relay situation that forces
`exists_stuck_reflect` (`Models/DetlovsReflect.lean`) to carry no suffix
hypothesis. -/
private def wInside : Program ℕ := [⟨[11], [17], false⟩]

example : LhsPinned 7 9 wBelow := by decide
example : LhsPinned 15 16 wAbove := by decide
example : KeyedOutside 3 20 10 13 wBelow := by decide
example : KeyedOutside 3 20 10 13 wAbove := by decide
example : KeyedOutside 3 20 10 13 (wBelow ++ wAbove) := by decide

example : KeyedOutside 3 20 10 13 (wBelow ++ wAbove) :=
  keyedOutside_append (by decide) (by decide)

/-- `keyedOutside_append` needs *both* halves, and neither position is
privileged: the same bad stage spoils the concatenation from the right and
from the left. -/
example : ¬ KeyedOutside 3 20 10 13 (wBelow ++ wInside) := by decide
example : ¬ KeyedOutside 3 20 10 13 (wInside ++ wBelow) := by decide

/-- The lemma itself on those numerals, disjointness supplied on the left for
one and on the right for the other. -/
example : KeyedOutside 3 20 10 13 wBelow :=
  keyedOutside_of_lhsPinned (a := 7) (c := 9) (by decide) (by omega) (by omega)
    (Or.inl (by omega))

example : KeyedOutside 3 20 10 13 wAbove :=
  keyedOutside_of_lhsPinned (a := 15) (c := 16) (by decide) (by omega)
    (by omega) (Or.inr (by omega))

/-- `lo ≤ a` is load-bearing: raise the composite's own lower end past the
window's left end `a = 7` and `wBelow`'s first rule, whose only letter *is*
that trigger, is no longer keyed on a letter of `[8, 20)` at all.  Its second
rule still is — `8` lies in `[8, 20)` and outside `[10, 13)` — but one rule
without a witness is already enough to break the `∀`. -/
example : ¬ KeyedOutside 8 20 10 13 wBelow := by decide

/-- The control for the disjointness, on the overlapping stage declared
above: `wInside` is pinned inside `[10, 13)` and so is not keyed outside
it. -/
example : LhsPinned 11 12 wInside := by decide
example : ¬ KeyedOutside 3 20 10 13 wInside := by decide

/-- And `c ≤ hi` is load-bearing: a rule keyed *above* the composite's own
interval is not `KeyedOutside` it either, because the first conjunct fails. -/
private def wOutOfRange : Program ℕ := [⟨[25], [26], false⟩]

example : LhsPinned 25 26 wOutOfRange := by decide
example : ¬ KeyedOutside 3 20 10 13 wOutOfRange := by decide

/-- And the pinning itself is load-bearing.  Every fixture so far *has* a
control letter; this one has none — its rule reads and writes data only.  So
it is pinned to no window above `dataBound`, marked in none either, and not
keyed outside the callee, while `lo ≤ a`, `c ≤ hi` and the disjointness all
still hold at `a = 7`, `c = 9`.  It is the control that
`keyedOutside_of_lhsPinned`, `keyedOutside_of_lhsMarkedIn` and
`lhsPinned_window_of_lhsMarkedIn` share, since a pinning or a marking is the
only substantive input each of the three takes. -/
private def wDataOnly : Program ℕ := [⟨[0, 1], [1, 0], false⟩]

example : ¬ LhsPinned 7 9 wDataOnly := by decide
example : ¬ LhsMarkedIn 3 20 7 9 wDataOnly := by decide
example : ¬ KeyedOutside 3 20 10 13 wDataOnly := by decide

/-! ### `keyedOutside_of_lhsMarkedIn`, on a fixture and on a real gadget -/

example : LhsMarkedIn 3 20 7 9 wBelow := by decide

example : KeyedOutside 3 20 10 13 wBelow :=
  keyedOutside_of_lhsMarkedIn (a := 7) (c := 9) (by decide) (Or.inl (by omega))

/-- The same on a gadget the compiler actually emits, with the `LhsMarkedIn`
supplied by `lhsMarkedIn_fetchProg` rather than decided: a fetch gadget
occupying `[4, 12)` is dormant on a callee owning `[12, 14)`. -/
example : KeyedOutside 3 20 12 14 (fetchProg 4 13) :=
  keyedOutside_of_lhsMarkedIn (a := 4) (c := 12)
    (lhsMarkedIn_fetchProg (by decide) (by omega) (by omega))
    (Or.inl (by omega))

/-- Its disjointness hypothesis, dropped: `wInside` is marked in `[11, 12)`,
which meets the callee's `[10, 13)`.  That it is then *not* keyed outside the
callee is the example `¬ KeyedOutside 3 20 10 13 wInside` under
`keyedOutside_of_lhsPinned` above; the marking is the half that belongs
here. -/
example : LhsMarkedIn 3 20 11 12 wInside := by decide

/-- The window half, extracted. -/
example : LhsPinned 7 9 wBelow :=
  lhsPinned_window_of_lhsMarkedIn (lo := 3) (hi := 20) (by decide)

/-- And the `Block` form, on a real compiled block rather than a fixture:
`block_zero` owns `[3, 5)`, which sits wholly below the callee's `[10, 13)`. -/
example : KeyedOutside 0 40 10 13 zeroProg :=
  block_zero.keyedOutside (by omega) (by omega) (Or.inl (by omega))

/-- Dormancy is the point of that certificate, so here it is drawn:
`not_applies_of_keyedOutside` turns it, plus `Confined`, into the statement
that `zeroProg` cannot fire on a word of the callee's. -/
example : ¬ Applies zeroProg [10, 0, 0, 2, 25] :=
  not_applies_of_keyedOutside (lo := 3) (hi := 20) (lo' := 10) (hi' := 13)
    (block_zero.keyedOutside (by omega) (by omega) (Or.inl (by omega)))
    (by decide)

/-- `Block.keyedOutside`'s `lo ≤ a`, dropped: `block_zero` is keyed on `3`,
so a composite starting at `4` has no witness. -/
example : ¬ KeyedOutside 4 40 10 13 zeroProg := by decide

/-- Widening the composite's interval and shrinking the callee's both
preserve the certificate. -/
example : KeyedOutside 0 40 11 12 wBelow :=
  keyedOutside_mono_inner (lo' := 10) (hi' := 13)
    (keyedOutside_mono_outer (lo := 3) (hi := 20) (by decide) (by omega)
      (by omega))
    (by omega) (by omega)

/-- Both moves are one-directional.  `keyedOutside_mono_outer` may only widen
`[lo, hi)`: narrow it from either end and `wAbove`'s witness `15` leaves
it. -/
example : ¬ KeyedOutside 3 14 10 13 wAbove := by decide
example : ¬ KeyedOutside 16 20 10 13 wAbove := by decide

/-- And `keyedOutside_mono_inner` may only shrink `[lo', hi')`: widen it from
either end and the witness is swallowed. -/
example : ¬ KeyedOutside 3 20 7 13 wBelow := by decide
example : ¬ KeyedOutside 3 20 10 16 wAbove := by decide

/-- Both also need their input, which is easy to miss because the two side
conditions are the interesting ones.  `wInside` is keyed *in* — that failure
is exhibited under `keyedOutside_of_lhsPinned` above — and neither move
rescues it: not the widest outer interval, and not an inner interval that
still contains its trigger `11`.  (Shrink the inner interval *past* `11` and
the conclusion does become true — `KeyedOutside 3 20 12 13 wInside` holds —
but it is then true outright and still not derivable, since what the lemma
would need as input is the false hypothesis dropped here.) -/
example : ¬ KeyedOutside 0 40 10 13 wInside := by decide
example : ¬ KeyedOutside 3 20 11 12 wInside := by decide
example : KeyedOutside 3 20 12 13 wInside := by decide

/-! ### `Confined` -/

example : Confined 3 20 10 13 [10, 0, 0, 2, 25] := by decide
example : ¬ Confined 3 20 10 13 [10, 0, 7, 2, 25] := by decide

/-- `Inert` is the one discipline here with no `Decidable` instance — it is a
plain `def … : Prop`, so typeclass resolution never sees its body.  Every
`Inert` goal below is therefore built, not decided: either from the letters
directly (`inert_cons`/`inert_nil`) or across the `FrameOK` bridge. -/
example : Inert 3 20 [0, 1, 2, 25] :=
  inert_cons (by decide) (inert_cons (by decide) (inert_cons (by decide)
    (inert_cons (by decide) inert_nil)))

/-- The conclusion here holds *vacuously* — not one letter of the word lies
in `[3, 20)` — and that is exactly `confined_of_inert`'s content: an inert
word has nothing in the outer interval for the inner one to have to contain,
so the implication `Confined` asks for is empty.  It is applied rather than
decided so that the vacuity is derived from inertness instead of stumbled
into. -/
example : Confined 3 20 10 13 [0, 1, 2, 25] :=
  confined_of_inert (inert_of_frameOK (by decide))

/-- `confined_of_inert`'s hypothesis, dropped — stated through the `FrameOK`
bridge because `Inert` has no instance to negate.  The word carrying the
composite marker `7` is not inert, and indeed not confined. -/
example : ¬ FrameOK 3 20 [10, 0, 7, 2, 25] := by decide

example : Confined 3 20 10 13 ([10, 0] ++ [0, 2, 25]) :=
  confined_append (by decide) (by decide)

/-- `confined_append` needs both halves, in either position. -/
example : Confined 3 20 10 13 [10, 0] := by decide
example : ¬ Confined 3 20 10 13 ([10, 0] ++ [7]) := by decide
example : ¬ Confined 3 20 10 13 ([7] ++ [10, 0]) := by decide

/-- Narrowing the outer interval and widening the inner one both weaken
`Confined`; the word that fails at `[3, 20)`/`[10, 13)` passes once either
move is made far enough.  The failure they start from is the first line
below, which is also the `mono` lemmas' own hypothesis — so neither of the
two weakenings after it can be *derived* from this word, and both are decided
outright; that is the point of exhibiting them directly.  Neither is vacuous:
`10` still lies in `[8, 11)`, and both `10` and `7` still lie in `[3, 20)`. -/
example : ¬ Confined 3 20 10 13 [10, 0, 7, 2, 25] := by decide

example : Confined 8 11 10 13 [10, 0, 7, 2, 25] := by decide

example : Confined 3 20 7 13 [10, 0, 7, 2, 25] := by decide

/-- The two `mono` lemmas themselves, on a word for which the hypothesis
does hold. -/
example : Confined 8 12 10 13 [10, 0, 0, 2, 25] :=
  confined_mono_outer (lo := 3) (hi := 20) (by decide) (by omega) (by omega)

example : Confined 3 20 7 14 [10, 0, 0, 2, 25] :=
  confined_mono_inner (lo' := 10) (hi' := 13) (by decide) (by omega) (by omega)

/-- And their four side conditions, dropped one at a time.
`confined_mono_outer` may only *narrow*: drop `lo ≤ L` and the data letters
come into range, drop `H ≤ hi` and the frame letter `25` does. -/
example : ¬ Confined 0 20 10 13 [10, 0, 0, 2, 25] := by decide
example : ¬ Confined 3 40 10 13 [10, 0, 0, 2, 25] := by decide

/-- `confined_mono_inner` may only *widen*: drop `a ≤ lo'` and the marker
`10` falls out of the inner interval from below, drop `hi' ≤ b` and a marker
at `12` falls out from above. -/
example : ¬ Confined 3 20 11 13 [10, 0, 0, 2, 25] := by decide

example : Confined 3 20 10 13 [12] := by decide
example : ¬ Confined 3 20 10 12 [12] := by decide

/-- And both `mono` lemmas need that input.  Stopping an interval move short
does not rescue the word: a narrowed outer interval that still contains the
composite's marker `7` fails, and a widened inner interval that still misses
it fails too.  In each of these two the lemma's own side conditions hold
(`3 ≤ 6`, `20 ≤ 20`; `10 ≤ 10`, `13 ≤ 16`), so what is dropped is the input
alone. -/
example : ¬ Confined 6 20 10 13 [10, 0, 7, 2, 25] := by decide
example : ¬ Confined 3 20 10 16 [10, 0, 7, 2, 25] := by decide

/-! ### The frame chain

The stage frame, end to end, at the numerals the compiler will actually
produce: the composite owns `[3, 20)`, the callee `[10, 13)`, the accumulator
is `[2]`, the argument tuple is `[1, 0]`, and the caller's own frame is
`[0, 1, 2, 45]`. -/

example : FrameOK 3 20 [0, 1, 2, 45] := by decide

example : FrameOK 10 13
    (encList stick sep [2] ++ bnd :: (encList stick sep [1, 0] ++
      bnd :: [0, 1, 2, 45])) :=
  frameOK_stage (lo := 3) (hi := 20) (by decide) (by omega) (by omega) [2]
    [1, 0] (by decide)

/-- The word that lemma is about, evaluated. -/
example : encList stick sep [2] ++ bnd :: (encList stick sep [1, 0] ++
    bnd :: [0, 1, 2, 45]) = [0, 0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 45] := rfl

/-- The `cword` identity on the same numerals: the callee entered at `10` on
the tuple `[1, 0]`, with accumulator `[2]` and caller's tail `[0, 1, 2, 45]`,
sees exactly the word `fetch_reaches_enc` hands it. -/
example : cword 10 [1, 0] (encList stick sep [2] ++ bnd ::
    (encList stick sep [1, 0] ++ bnd :: [0, 1, 2, 45])) =
      [10, 0, 1, 1, 2, 0, 0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 45] := rfl

example : cword 10 [1, 0] (encList stick sep [2] ++ bnd ::
    (encList stick sep [1, 0] ++ bnd :: [0, 1, 2, 45])) =
      10 :: (encList stick sep [1, 0] ++ bnd :: (encList stick sep [2] ++
        bnd :: (encList stick sep [1, 0] ++ bnd :: [0, 1, 2, 45]))) :=
  cword_fetch 10 [2] [1, 0] [0, 1, 2, 45]

/-! …and the frame of that word — everything from the second encoded region
on — is character for character the word `frameOK_stage` was applied to at
the head of this section, so the callee's `FrameOK 10 13` obligation is
discharged by
that application.  That is why no call-site alias for it is stated: at this
generality an alias would be `frameOK_stage` with renamed binders. -/

/-- `frameOK_stage`'s three interval side conditions, dropped one at a time,
all at its own two-region word; its fourth hypothesis, the caller's own
`FrameOK`, is dropped after them.  Without `dataBound ≤ lo` the punctuation
the encodings introduce becomes control material: at `lo = 1` both the
separator `sep = 1` and the boundary `bnd = 2` land inside `[1, 40)`, so the
pushed word offends twice over.  The hypothesis `FrameOK 1 40 [45]` still
holds, so this really is the drop of `hd` alone. -/
example : FrameOK 1 40 [45] := by decide

example : encList stick sep [2] ++ bnd ::
    (encList stick sep [1, 0] ++ bnd :: [45]) = [0, 0, 1, 2, 0, 1, 1, 2, 45] :=
  rfl

example : ¬ FrameOK 1 40 (encList stick sep [2] ++ bnd ::
    (encList stick sep [1, 0] ++ bnd :: [45])) := by decide

/-- Without `lo ≤ lo'` the conclusion's interval reaches below the caller's
and picks up the same encoding letters, from the hypothesis
`FrameOK 3 20 [45]`. -/
example : FrameOK 3 20 [45] := by decide

example : ¬ FrameOK 1 20 (encList stick sep [2] ++ bnd ::
    (encList stick sep [1, 0] ++ bnd :: [45])) := by decide

/-- And without `hi' ≤ hi` it reaches above the caller's and swallows the
frame letter, here `25`, from the hypothesis `FrameOK 3 20 [25]`. -/
example : FrameOK 3 20 [25] := by decide

example : ¬ FrameOK 3 40 (encList stick sep [2] ++ bnd ::
    (encList stick sep [1, 0] ++ bnd :: [25])) := by decide

/-- And the fourth hypothesis, the caller's own certificate, dropped: put the
callee's marker `10` — a letter of the composite's `[3, 20)`, so not frame
material — into the frame, and there is nothing to transport.
All three interval conditions still hold here — `3 ≤ 3`, `3 ≤ 3`, `20 ≤ 20` —
so this is the drop of `h` alone, and the conclusion fails at exactly the
letter the hypothesis fails at. -/
example : ¬ FrameOK 3 20 [10] := by decide

example : ¬ FrameOK 3 20 (encList stick sep [2] ++ bnd ::
    (encList stick sep [1, 0] ++ bnd :: [10])) := by decide

/-- `frameOK_append` and the `Inert` bridges, on the frame the epilogue
concatenates — positively, and with each half spoiled in turn. -/
example : FrameOK 3 20 ([0, 1, 2] ++ [45, 46]) :=
  frameOK_append (by decide) (by decide)

example : FrameOK 3 20 [0, 1, 2] := by decide
example : ¬ FrameOK 3 20 ([0, 1, 2] ++ [10]) := by decide
example : ¬ FrameOK 3 20 ([10] ++ [0, 1, 2]) := by decide

example : Inert 3 20 [0, 1, 2, 45] := inert_of_frameOK (by decide)

example : FrameOK 3 20 (List.replicate 4 stick ++ [45]) :=
  frameOK_of_inert (inert_append (inert_replicate (by decide) 4)
    (inert_cons (by decide) inert_nil))

/-! ### The fetch hand-off, run -/

/-- `fetch_reaches_cword` applied: a fetch gadget at `10` handing control to
`12`, embedded between a prefix pinned to `[3, 10)` by `LhsMarkedIn` and a
suffix carrying no hypothesis at all.  That `S` is unconstrained is why
`wAbove`, keyed on `15`, may sit *inside* the gadget's own marker window
`[10, 18)` here without breaking anything.  The source and target are written
purely through the calling convention. -/
example : Reaches (wBelow ++ fetchProg 10 12 ++ wAbove)
    (cword 10 [2] (encList stick sep [1, 0] ++ bnd :: [45]))
    (cword 12 [1, 0] (encList stick sep [2] ++ bnd ::
      (encList stick sep [1, 0] ++ bnd :: [45]))) :=
  fetch_reaches_cword (lo := 3) (hi := 20) rfl (by decide) (by omega)
    (by omega) (by decide) [2] [1, 0] (by decide)

/-! ### The two moves are genuinely opposite

A last control, since the direction of each `mono` is easy to misread:
`FrameOK` narrows and does not widen, while `LettersIn` widens and does not
narrow.  The two failures are at different objects — a word for `FrameOK`, a
program for `LettersIn` — because that is what each predicate takes. -/

example : FrameOK 3 20 [25] := by decide
example : ¬ FrameOK 3 40 [25] := by decide

example : LettersIn 10 13 wGood := by decide
example : ¬ LettersIn 11 13 wGood := by decide

/-! ### Hypotheses with no control

Two groups, and no others:

* `Block.keyedOutside`'s `B : Block n f prog a c`, its `c ≤ hi` and its
  disjointness.  The lemma is definitionally
  `keyedOutside_of_lhsPinned B.lhsPinned h1 h2 hdisj`, and the latter two side
  conditions are that lemma's own, controlled above by `wOutOfRange` and
  `wInside` respectively.  Its `lo ≤ a` does get a control here, because
  `block_zero` gives a real block to state it at.  `B` itself is a structure
  over a partial function and carries no `Decidable` instance, so its failure
  cannot be exhibited by `decide` at all.
* `fetch_reaches_cword`'s six.  It is `fetch_reaches_enc` with the frame
  hypothesis restated across `inert_of_frameOK`, and its conclusion is a
  `Reaches`, which has no decision procedure — a failure cannot be exhibited
  by `decide` at this layer.  Those six hypotheses are audited where the
  gadget is built, in `Models/DetlovsFetch.lean`.

Every other hypothesis of every theorem above — including the input of each
`mono` lemma and each half of each `append` lemma — is dropped somewhere in
this file with the resulting failure exhibited.  One of them,
`frameOK_of_inert`'s, satisfies that only degenerately, because its
hypothesis and its conclusion are the same proposition; the reason is set out
where the two predicates are introduced. -/

end Detlovs

end ComputabilityEquivalence
