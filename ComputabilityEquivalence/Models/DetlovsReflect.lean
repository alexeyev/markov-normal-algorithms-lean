import ComputabilityEquivalence.Models.DetlovsFetch

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false

/-!
# Detlovs compiler: reflection out of an ordered union

The register spoke sequences two compiled blocks with `seq A B`, and its
divergence argument rests on `blockTrans_seq_iff`: a halting run of `seq A B`
*factors* into a halting run of `A` followed by one of `B`, because the two
blocks occupy disjoint stretches of the instruction list and the program
counter says which one is running.

A Markov composite has no program counter.  Stages are glued by ordered
union, `Q = P ++ prog ++ S`, and which stage is running is recorded in the
*word* — by the control marker it carries — not in the program.  So a run of
`Q` does not factor syntactically, and the register spoke's lemma has no
analogue here.

This file supplies the replacement.  Two facts do the work:

* `step_reflect`: when the word is dormant for both the earlier rules `P`
  and the later rules `S`, one step of the union is one step of `prog`
  *exactly* — including the halting case, where `prog` and `S` are both
  stuck and the union halts on the unchanged word.  `step_append_left` alone
  cannot say this: it needs `prog` to apply.
* `reaches_reflect`: lifted along a run, given any invariant that implies
  both dormancy hypotheses and is preserved by `prog`'s own steps.

The intended instance is the nested-interval one at the bottom of the file.
The composite occupies an outer control interval `[lo, hi)`; a callee block
sits inside it at `[lo', hi') ⊆ [lo, hi)`.  A word is `Confined` when the
only outer markers it carries are the callee's own, and the surrounding
rules are `KeyedOutside` when each of them demands an outer marker the
callee never writes.  Then

* `reaches_embed_nested` pushes a callee run *into* the composite, and
* `reaches_reflect_nested` pulls a composite run back *out* to the callee,

which is precisely the pair the `comp` case needs: the first for the
convergent half, the second to feed a stuck composite word to the callee's
own `dom` clause.

`reaches_stuck_forward` is the third ingredient, and it is where the absence
of a program counter is actually an advantage: because `step` is a function,
a stuck word reachable from `u` lies *after* every other word reachable from
`u`.  So a stage chain can be walked one stage at a time, re-basing the
stuck word at each stage exit, with no reverse analysis at all.
-/

namespace ComputabilityEquivalence

namespace Markov

variable {α : Type} [DecidableEq α]

/-! ## Stuck words lie ahead of everything -/

/-- **A stuck word is reachable from every word reachable from the same
start.**  `step` is a function, so the run out of `u` is a single line;
`reaches_reaches` says `x` and `w` are comparable along it, and a stuck `w`
cannot come first because nothing follows it.

This is the whole of the "advance past a stage already proved" move: given
`Reaches p u x` for a stage exit `x`, any stuck word `w` of the same run can
be re-based at `x` and the argument continues from there. -/
theorem reaches_stuck_forward {p : Program α} {u x w : Word α}
    (hx : Reaches p u x) (hw : Reaches p u w) (hstuck : ¬ Applies p w) :
    Reaches p x w := by
  rcases reaches_reaches hx hw with h | h
  · exact h
  · have hxw : x = w := reaches_of_stuck (step_halt_of_not_applies hstuck) h
    subst hxw
    exact Reaches.refl _

/-! ## Reflection -/

/-- **A firing middle block owns the step, whatever the suffix is.**  Only
the earlier rules have to be dormant: the later ones are shielded by
first-rule priority, so `S` is completely unconstrained.

This is the half of `step_reflect` that survives without any hypothesis on
`S`, and it is the whole of what `exists_stuck_reflect` needs. -/
theorem step_append_mid {P prog S : Program α} {w : Word α}
    (hP : ¬ Applies P w) (hp : Applies prog w) :
    step (P ++ prog ++ S) w = step prog w := by
  rw [List.append_assoc, step_append_right hP]
  exact step_append_left hp

/-- **One step of an ordered union is one step of the middle block**, when
the word is dormant for the rules on either side.

Both halting and non-halting steps are covered, and the halting case is the
one that matters: `step_append_left` needs an `Applies` witness and so says
nothing when `prog` is stuck, yet that is exactly the situation a divergence
argument inspects.  Here `prog` stuck and `S` stuck make the union halt on
the unchanged word, which is what `prog` alone does too.

The `S` hypothesis is used *only* in that halting case — the firing case is
`step_append_mid`. -/
theorem step_reflect {Q P prog S : Program α} (hQ : Q = P ++ prog ++ S)
    {w : Word α} (hP : ¬ Applies P w) (hS : ¬ Applies S w) :
    step Q w = step prog w := by
  subst hQ
  by_cases hp : Applies prog w
  · exact step_append_mid hP hp
  · rw [List.append_assoc, step_append_right hP, step_append_right hp,
      step_halt_of_not_applies hS, step_halt_of_not_applies hp]

/-- **Stuckness reflects with no side conditions at all.**  `prog` is a
sublist of `Q`, so any rule of `prog` that applied would be a rule of `Q`
that applied. -/
theorem not_applies_reflect {Q P prog S : Program α} (hQ : Q = P ++ prog ++ S)
    {w : Word α} (h : ¬ Applies Q w) : ¬ Applies prog w := by
  subst hQ
  exact fun hp => h (applies_append.mpr (Or.inl (applies_append.mpr (Or.inr hp))))

/-- **A whole run of the union is a run of the middle block**, given an
invariant that supplies dormancy on both sides at every word and survives
`prog`'s own steps.

The invariant is what replaces the register spoke's program counter: it is
carried by the word, and `hstep` is the obligation that `prog` cannot write
its way out of it. -/
theorem reaches_reflect {Q P prog S : Program α} (hQ : Q = P ++ prog ++ S)
    {inv : Word α → Prop}
    (hP : ∀ w, inv w → ¬ Applies P w) (hS : ∀ w, inv w → ¬ Applies S w)
    (hstep : ∀ w w', inv w → step prog w = .next w' → inv w')
    {u v : Word α} (h : Reaches Q u v) : inv u → Reaches prog u v := by
  induction h with
  | refl w => exact fun _ => Reaches.refl w
  | @head w w' w'' hs _ ih =>
    intro hu
    have he : step prog w = .next w' := by
      rw [← step_reflect hQ (hP w hu) (hS w hu)]
      exact hs
    exact Reaches.head he (ih (hstep w w' hu he))

/-- **A stuck union run means the middle block got stuck somewhere**, with
*no hypothesis at all on the later rules*.

This is weaker than `reaches_reflect` in its conclusion — it does not say
the union's endpoint is the block's endpoint, only that some stuck word of
the block is reachable — and correspondingly stronger in its hypotheses.
The trade is exactly right for a domain argument: a `Block`'s `dom` clause
asks only for *a* stuck word the callee reaches, never for a particular one.

Dropping the `S` hypothesis is what makes a composite's stage chain
expressible.  A stage hands control on with a relay rule keyed on the
callee's *own* done marker, which is precisely a later rule that is not
`KeyedOutside` the callee's interval; `reaches_reflect` cannot see past it,
because the union does keep going after the callee sticks.  Here that is
harmless: the run is followed only as far as the callee is firing, and the
moment it is not, the witness is the word in hand.

The `¬ Applies Q v` hypothesis sits in the motive so that `induction` carries
it to the far end of the run. -/
theorem exists_stuck_reflect {Q P prog S : Program α} (hQ : Q = P ++ prog ++ S)
    {inv : Word α → Prop}
    (hP : ∀ w, inv w → ¬ Applies P w)
    (hstep : ∀ w w', inv w → step prog w = .next w' → inv w')
    {u v : Word α} (h : Reaches Q u v) :
    ¬ Applies Q v → inv u → ∃ x, Reaches prog u x ∧ ¬ Applies prog x := by
  subst hQ
  induction h with
  | refl w => exact fun hv _ => ⟨w, Reaches.refl w, not_applies_reflect rfl hv⟩
  | @head w w' w'' hs _ ih =>
    intro hv hu
    by_cases hp : Applies prog w
    · have he : step prog w = .next w' := by
        rw [← step_append_mid (S := S) (hP w hu) hp]
        exact hs
      obtain ⟨x, hx, hxs⟩ := ih hv (hstep w w' hu he)
      exact ⟨x, Reaches.head he hx, hxs⟩
    · exact ⟨w, Reaches.refl w, hp⟩

end Markov

namespace Detlovs

open Markov

/-! ## The nested-interval instance

The composite's markers live in an outer interval `[lo, hi)`; the callee
being reflected owns an inner sub-interval `[lo', hi')`.  Nothing below
requires `lo ≤ lo'` or `hi' ≤ hi` — the two predicates say all that is
needed on their own — but that is the intended configuration. -/

/-- **The word's outer markers are all the inner block's.**  Data letters
and letters from outside `[lo, hi)` altogether are unconstrained; what is
forbidden is an outer marker belonging to some *other* stage. -/
def Confined (lo hi lo' hi' : ℕ) (w : Word ℕ) : Prop :=
  ∀ x ∈ w, (lo ≤ x ∧ x < hi) → (lo' ≤ x ∧ x < hi')

/-- **Every rule demands an outer marker the inner block never carries.**
The surrounding stages of a composite are of this shape: each of their rules
is keyed on one of the composite's own markers, and marker allocation gives
each stage a private range. -/
def KeyedOutside (lo hi lo' hi' : ℕ) (p : Program ℕ) : Prop :=
  ∀ r ∈ p, ∃ x ∈ r.lhs, (lo ≤ x ∧ x < hi) ∧ ¬ (lo' ≤ x ∧ x < hi')

instance instDecidableConfined (lo hi lo' hi' : ℕ) (w : Word ℕ) :
    Decidable (Confined lo hi lo' hi' w) :=
  inferInstanceAs (Decidable
    (∀ x ∈ w, (lo ≤ x ∧ x < hi) → (lo' ≤ x ∧ x < hi')))

instance instDecidableKeyedOutside (lo hi lo' hi' : ℕ) (p : Program ℕ) :
    Decidable (KeyedOutside lo hi lo' hi' p) :=
  inferInstanceAs (Decidable
    (∀ r ∈ p, ∃ x ∈ r.lhs, (lo ≤ x ∧ x < hi) ∧ ¬ (lo' ≤ x ∧ x < hi')))

/-- A `KeyedOutside` program is dormant on a `Confined` word: the marker its
rule demands is not there. -/
theorem not_applies_of_keyedOutside {lo hi lo' hi' : ℕ} {p : Program ℕ}
    (hp : KeyedOutside lo hi lo' hi' p) {w : Word ℕ}
    (hw : Confined lo hi lo' hi' w) : ¬ Applies p w :=
  not_applies_of_not_mem fun r hr =>
    let ⟨x, hxl, hxo, hxi⟩ := hp r hr
    ⟨x, hxl, fun hxw => hxi (hw x hxw hxo)⟩

/-- **Confinement is a step invariant of a block that stays in its own
interval.**  A rule of `p` can only introduce a data letter or a letter of
`[lo', hi')`; everything else in the successor was already there. -/
theorem confined_step {lo hi lo' hi' : ℕ} (hd : dataBound ≤ lo)
    {p : Program ℕ} (hL : LettersIn lo' hi' p) {w w' : Word ℕ}
    (hs : step p w = .next w') (hw : Confined lo hi lo' hi' w) :
    Confined lo hi lo' hi' w' := by
  intro x hx hxo
  rcases mem_of_step_next hs x hx with hxw | ⟨r, hr, hxr⟩
  · exact hw x hxw hxo
  · rcases (hL r hr).2 x hxr with hdd | hii
    · omega
    · exact hii

/-- …hence a run invariant. -/
theorem confined_reaches {lo hi lo' hi' : ℕ} (hd : dataBound ≤ lo)
    {p : Program ℕ} (hL : LettersIn lo' hi' p) {u w : Word ℕ}
    (h : Reaches p u w) :
    Confined lo hi lo' hi' u → Confined lo hi lo' hi' w := by
  induction h with
  | refl _ => exact id
  | head hs _ ih => exact fun hu => ih (confined_step hd hL hs hu)

/-! ### Frame bookkeeping

Two facts about `FrameOK` that a stage chain needs at every hand-off: a
frame legal for the composite's interval is legal for any callee's
sub-interval, and parking an encoded region in front of a frame leaves it a
frame. -/

/-- Decidability of `FrameOK`, so the audit below can `decide` it.  The
predicate is `Models/DetlovsBlocks.lean`'s; the instance lives here because
this is the first file that evaluates it on numerals. -/
instance instDecidableFrameOK (lo hi : ℕ) (s : Word ℕ) :
    Decidable (FrameOK lo hi s) :=
  inferInstanceAs (Decidable (∀ x ∈ s, x < lo ∨ hi ≤ x))

/-- **A frame narrows.**  `FrameOK` says the letters miss the interval; a
smaller interval is missed too. -/
theorem frameOK_mono {lo hi lo' hi' : ℕ} (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    {s : Word ℕ} (h : FrameOK lo hi s) : FrameOK lo' hi' s := by
  intro x hx
  rcases h x hx with hxl | hxr
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **An encoded region in front of a frame is still a frame.**  The stage
word parks the accumulator and the argument tuple between the marker and the
caller's own suffix; this is why the callee still sees a legal frame. -/
theorem frameOK_encList {lo hi : ℕ} (hd : dataBound ≤ lo) (l : List ℕ)
    {s : Word ℕ} (h : FrameOK lo hi s) :
    FrameOK lo hi (encList stick sep l ++ bnd :: s) := by
  have h0 : stick < dataBound := by decide
  have h1 : sep < dataBound := by decide
  have h2 : bnd < dataBound := by decide
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases mem_encList hx with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl (by omega)
    · exact h x hx

/-- **The calling-convention word is confined.**  Its marker is the callee's
start marker, the argument encoding is data, and the frame avoids the whole
outer interval — so no foreign stage marker is present. -/
theorem confined_cword {lo hi lo' hi' M : ℕ} (hd : dataBound ≤ lo)
    (hM : lo' ≤ M ∧ M < hi') {l : List ℕ} {suffix : Word ℕ}
    (hs : FrameOK lo hi suffix) :
    Confined lo hi lo' hi' (cword M l suffix) := by
  intro x hx hxo
  have h0 : stick < dataBound := by decide
  have h1 : sep < dataBound := by decide
  have h2 : bnd < dataBound := by decide
  rcases mem_cword x hx with rfl | rfl | rfl | rfl | hxs
  · exact hM
  · omega
  · omega
  · omega
  · rcases hs x hxs with h | h <;> omega

/-! ## The two transport lemmas -/

/-- **Embedding: a callee run runs inside the composite.**  The earlier
rules `P` are dormant at every word the callee reaches, because confinement
is preserved; the later rules `S` never get a look in, by first-rule
priority.

Compare `reaches_embed_interval` (`Models/DetlovsBlocks.lean`), which asks
`P` to be pinned in a *single* interval disjoint from the callee's.  A
composite's prefix is not of that shape — it holds stages from both below
and above the callee — so the disjointness has to be stated rule-by-rule
instead, which is what `KeyedOutside` does. -/
theorem reaches_embed_nested {P prog S : Program ℕ} {lo hi lo' hi' : ℕ}
    (hd : dataBound ≤ lo) (hP : KeyedOutside lo hi lo' hi' P)
    (hL : LettersIn lo' hi' prog) {u v : Word ℕ}
    (hu : Confined lo hi lo' hi' u) (h : Reaches prog u v) :
    Reaches (P ++ prog ++ S) u v :=
  reaches_append_left (q := S)
    (reaches_append_right_of_inert
      (fun _ hw => not_applies_of_keyedOutside hP (confined_reaches hd hL hw hu)) h)

/-- **Reflection: a composite run out of a callee's start word is a callee
run.**  The converse direction to `reaches_embed_nested`, and the one with
no analogue anywhere else in the substrate.

This is what lets the composite's stuck word be handed to the callee's own
`dom` clause: `not_applies_reflect` turns "the composite is stuck" into "the
callee is stuck", and this turns "the composite got there" into "the callee
got there". -/
theorem reaches_reflect_nested {Q P prog S : Program ℕ} {lo hi lo' hi' : ℕ}
    (hQ : Q = P ++ prog ++ S) (hd : dataBound ≤ lo)
    (hP : KeyedOutside lo hi lo' hi' P) (hS : KeyedOutside lo hi lo' hi' S)
    (hL : LettersIn lo' hi' prog) {u v : Word ℕ}
    (hu : Confined lo hi lo' hi' u) (h : Reaches Q u v) : Reaches prog u v :=
  reaches_reflect (inv := Confined lo hi lo' hi') hQ
    (fun _ hw => not_applies_of_keyedOutside hP hw)
    (fun _ hw => not_applies_of_keyedOutside hS hw)
    (fun _ _ hw hstep => confined_step hd hL hstep hw) h hu

/-- **A stuck composite run means the callee got stuck**, with the later
stages left entirely free.

The instance of `exists_stuck_reflect` the `comp` case runs on, and the one
that makes the stage chain work: a stage's relay rule is keyed on the
callee's own done marker and so is *not* `KeyedOutside lo hi lo' hi'`, which
puts it out of reach of `reaches_reflect_nested`.  Here `S` carries no
hypothesis, so the relay — and every later stage, and the epilogue — costs
nothing.

What comes back is exactly the shape a `Block`'s `dom` clause consumes. -/
theorem exists_stuck_nested {Q P prog S : Program ℕ} {lo hi lo' hi' : ℕ}
    (hQ : Q = P ++ prog ++ S) (hd : dataBound ≤ lo)
    (hP : KeyedOutside lo hi lo' hi' P) (hL : LettersIn lo' hi' prog)
    {u v : Word ℕ} (hu : Confined lo hi lo' hi' u)
    (h : Reaches Q u v) (hv : ¬ Applies Q v) :
    ∃ x, Reaches prog u x ∧ ¬ Applies prog x :=
  exists_stuck_reflect (inv := Confined lo hi lo' hi') hQ
    (fun _ hw => not_applies_of_keyedOutside hP hw)
    (fun _ _ hw hstep => confined_step hd hL hstep hw) h hv hu

/-! ## Audit: reflection on a concrete union

The lemmas above are proved for symbolic programs, so this section runs them
on numerals.  The arena is an outer control interval `[3, 20)` with an inner
one `[10, 13)`:

* `rProg` is the inner block — the marker `10` walks right past sticks and
  becomes `11` at the boundary;
* `rPre` is an earlier stage keyed on `5` and `6`, `rPost` a later one keyed
  on `15`; both are `KeyedOutside 3 20 10 13`.

The run out of `[10, 0, 0, 2, 25]` takes three rewrites and then sticks, and
the union reproduces it word for word — including the final halt, which is
the case `step_append_left` cannot see. -/

private def rProg : Program ℕ :=
  [⟨[10, 0], [0, 10], false⟩, ⟨[10, 2], [11, 2], false⟩]

private def rPre : Program ℕ :=
  [⟨[5], [6], false⟩, ⟨[6, 0], [0, 6], false⟩]

private def rPost : Program ℕ :=
  [⟨[15, 0], [0, 15], false⟩, ⟨[15, 2], [16], false⟩]

private def rQ : Program ℕ := rPre ++ rProg ++ rPost

example : LettersIn 10 13 rProg := by decide
example : KeyedOutside 3 20 10 13 rPre := by decide
example : KeyedOutside 3 20 10 13 rPost := by decide
example : Confined 3 20 10 13 [10, 0, 0, 2, 25] := by decide

/-- The letter `25` is a frame letter from beyond the outer interval, and
`0`, `2` are data: neither kind is constrained by `Confined`. -/
example : Confined 3 20 10 13 [0, 2, 25, 25] := by decide

/-! ### The four words of the run, one step at a time -/

example : step rQ [10, 0, 0, 2, 25] = .next [0, 10, 0, 2, 25] := rfl
example : step rProg [10, 0, 0, 2, 25] = .next [0, 10, 0, 2, 25] := rfl

example : step rQ [0, 10, 0, 2, 25] = .next [0, 0, 10, 2, 25] := rfl
example : step rProg [0, 10, 0, 2, 25] = .next [0, 0, 10, 2, 25] := rfl

example : step rQ [0, 0, 10, 2, 25] = .next [0, 0, 11, 2, 25] := rfl
example : step rProg [0, 0, 10, 2, 25] = .next [0, 0, 11, 2, 25] := rfl

/-- **The halting case.**  All three of `rPre`, `rProg`, `rPost` are dormant
here, so the union halts on the unchanged word exactly as the block alone
does.  `step_append_left` needs `Applies rProg`, which is false; this is what
`step_reflect` adds. -/
example : step rQ [0, 0, 11, 2, 25] = .halt [0, 0, 11, 2, 25] := rfl
example : step rProg [0, 0, 11, 2, 25] = .halt [0, 0, 11, 2, 25] := rfl

/-! ### …and end to end -/

example : run 4 rQ [10, 0, 0, 2, 25] = some [0, 0, 11, 2, 25] := rfl
example : run 4 rProg [10, 0, 0, 2, 25] = some [0, 0, 11, 2, 25] := rfl

/-- Fuel-tight from below on both sides, so the two runs really have the
same length and not merely the same endpoint. -/
example : run 3 rQ [10, 0, 0, 2, 25] = none := rfl
example : run 3 rProg [10, 0, 0, 2, 25] = none := rfl

/-! ### Every hypothesis is load-bearing

Each control drops one hypothesis and exhibits a word at which the union and
the block disagree — so none of the four is decorative. -/

/-- **`Confined u`.**  Put a foreign stage marker `5` in the word and the
prefix fires while the block is stuck. -/
example : ¬ Confined 3 20 10 13 [10, 5, 0, 2, 25] := by decide
example : step rQ [10, 5, 0, 2, 25] = .next [10, 6, 0, 2, 25] := rfl
example : step rProg [10, 5, 0, 2, 25] = .halt [10, 5, 0, 2, 25] := rfl

/-- **`KeyedOutside P`.**  A prefix rule keyed on a *data* letter is not
pinned to any stage, and it pre-empts the block outright. -/
private def rPreBad : Program ℕ := [⟨[0], [1], false⟩]

example : ¬ KeyedOutside 3 20 10 13 rPreBad := by decide
example : step (rPreBad ++ rProg ++ rPost) [10, 0, 0, 2, 25]
    = .next [10, 1, 0, 2, 25] := rfl

/-- **`KeyedOutside S`.**  A suffix rule keyed on a data letter is invisible
while the block runs — first-rule priority shields it — but it takes over the
moment the block sticks, so the union does not halt where the block does.
This is precisely the word at which `step_append_left` has nothing to say. -/
private def rPostBad : Program ℕ := [⟨[2], [0], false⟩]

example : ¬ KeyedOutside 3 20 10 13 rPostBad := by decide
example : step (rPre ++ rProg ++ rPostBad) [0, 0, 11, 2, 25]
    = .next [0, 0, 11, 0, 25] := rfl

/-- **`LettersIn prog`.**  A block that writes a marker outside its own
interval breaks confinement mid-run.  The first step is still faithful — the
one-step lemma needs no `LettersIn` — but the second is the prefix's, not the
block's, so the multi-step statement fails. -/
private def rProgBad : Program ℕ := [⟨[10, 0], [5, 10], false⟩]

example : ¬ LettersIn 10 13 rProgBad := by decide
example : step (rPre ++ rProgBad ++ rPost) [10, 0, 0, 2, 25]
    = .next [5, 10, 0, 2, 25] := rfl
example : step rProgBad [10, 0, 0, 2, 25] = .next [5, 10, 0, 2, 25] := rfl
example : step (rPre ++ rProgBad ++ rPost) [5, 10, 0, 2, 25]
    = .next [6, 10, 0, 2, 25] := rfl
example : step rProgBad [5, 10, 0, 2, 25] = .next [5, 5, 10, 2, 25] := rfl

/-! ### …except on the suffix, where `exists_stuck_reflect` asks for nothing

`rRelay` is the rule a stage really hands control on with: it is keyed on the
callee's *done* marker `11`, so it lies inside `[10, 13)` and is not
`KeyedOutside 3 20 10 13`.  The union therefore does **not** halt where the
callee halts — it takes one more step — and `reaches_reflect_nested` has
nothing to say.  `exists_stuck_reflect` still does. -/

private def rRelay : Program ℕ := [⟨[11], [17], false⟩]

example : ¬ KeyedOutside 3 20 10 13 rRelay := by decide

/-- The union's run is the callee's three rewrites and then the relay's. -/
example : run 5 (rPre ++ rProg ++ rRelay) [10, 0, 0, 2, 25]
    = some [0, 0, 17, 2, 25] := rfl
example : run 4 (rPre ++ rProg ++ rRelay) [10, 0, 0, 2, 25] = none := rfl
example : step (rPre ++ rProg ++ rRelay) [0, 0, 17, 2, 25]
    = .halt [0, 0, 17, 2, 25] := rfl

private theorem rProg_reaches_end :
    Reaches rProg [10, 0, 0, 2, 25] [0, 0, 11, 2, 25] := by
  refine Reaches.head (w' := [0, 10, 0, 2, 25]) rfl ?_
  refine Reaches.head (w' := [0, 0, 10, 2, 25]) rfl ?_
  exact Reaches.single rfl

private theorem rProg_stuck_end : ¬ Applies rProg [0, 0, 11, 2, 25] :=
  not_applies_of_all_none (by decide)

/-- The union's endpoint is off the callee's run entirely, so the conclusion
of `reaches_reflect_nested` is *false* at this instance.  (Proved, not
asserted: the callee is stuck at `[0, 0, 17, 2, 25]`, so by
`reaches_stuck_forward` and `reaches_of_stuck` it would have to coincide with
the callee's own endpoint.) -/
example : ¬ Reaches rProg [10, 0, 0, 2, 25] [0, 0, 17, 2, 25] := by
  intro h
  have hfwd : Reaches rProg [0, 0, 17, 2, 25] [0, 0, 11, 2, 25] :=
    reaches_stuck_forward h rProg_reaches_end rProg_stuck_end
  have hstuck : step rProg [0, 0, 17, 2, 25] = .halt [0, 0, 17, 2, 25] := rfl
  exact absurd (reaches_of_stuck hstuck hfwd) (by decide)

private theorem rRelay_reaches_end :
    Reaches (rPre ++ rProg ++ rRelay) [10, 0, 0, 2, 25] [0, 0, 17, 2, 25] := by
  refine Reaches.head (w' := [0, 10, 0, 2, 25]) rfl ?_
  refine Reaches.head (w' := [0, 0, 10, 2, 25]) rfl ?_
  refine Reaches.head (w' := [0, 0, 11, 2, 25]) rfl ?_
  exact Reaches.single rfl

/-- …and here is the new lemma actually run on those numerals: every
hypothesis of `exists_stuck_nested` is discharged by `decide` or `rfl`, and
the callee's stuck word comes back. -/
example : ∃ x, Reaches rProg [10, 0, 0, 2, 25] x ∧ ¬ Applies rProg x :=
  exists_stuck_nested (lo := 3) (hi := 20) (lo' := 10) (hi' := 13)
    (P := rPre) (S := rRelay) rfl (by decide) (by decide) (by decide)
    (by decide) rRelay_reaches_end (not_applies_of_all_none (by decide))

/-! ### The prefix, by contrast, is not free

The one hypothesis `exists_stuck_reflect` keeps is `P`-dormancy, and it is
load-bearing — but showing that needs a callee that never sticks, since the
conclusion is satisfied by any callee whose own run terminates.

`rBounce` is such a callee: it lives in `[10, 13)` and oscillates forever.
`rPreIn` is a prefix rule keyed *inside* `[10, 13)`, so it is not
`KeyedOutside 3 20 10 13`; it deletes the callee's marker at the first step
and the union sticks immediately, while the callee alone never does. -/

private def rBounce : Program ℕ := [⟨[10], [11], false⟩, ⟨[11], [10], false⟩]

private def rPreIn : Program ℕ := [⟨[10], [1], false⟩]

example : LettersIn 10 13 rBounce := by decide
example : Confined 3 20 10 13 [10] := by decide
example : ¬ KeyedOutside 3 20 10 13 rPreIn := by decide

/-- The union halts, in one step. -/
example : run 2 (rPreIn ++ rBounce ++ rPost) [10] = some [1] := rfl
example : run 1 (rPreIn ++ rBounce ++ rPost) [10] = none := rfl
example : step (rPreIn ++ rBounce ++ rPost) [1] = .halt [1] := rfl

/-- The callee does not: its run out of `[10]` is the two-word cycle. -/
private theorem rBounce_bounces {v w : Word ℕ}
    (h : Reaches rBounce v w) : (v = [10] ∨ v = [11]) → (w = [10] ∨ w = [11]) := by
  induction h with
  | refl _ => exact id
  | @head a b c hs _ ih =>
    intro hv
    refine ih ?_
    rcases hv with rfl | rfl
    · rw [show step rBounce [10] = StepResult.next [11] from rfl] at hs
      exact Or.inr (StepResult.next.inj hs).symm
    · rw [show step rBounce [11] = StepResult.next [10] from rfl] at hs
      exact Or.inl (StepResult.next.inj hs).symm

private theorem rBounce_never_stuck {w : Word ℕ}
    (h : Reaches rBounce [10] w) : Applies rBounce w := by
  rcases rBounce_bounces h (Or.inl rfl) with rfl | rfl
  · exact applies_of_step_next (show step rBounce [10] = .next [11] from rfl)
  · exact applies_of_step_next (show step rBounce [11] = .next [10] from rfl)

/-- So the conclusion of `exists_stuck_reflect` is outright false here: no
`P`-dormancy, no lemma. -/
example : ¬ ∃ x, Reaches rBounce [10] x ∧ ¬ Applies rBounce x :=
  fun ⟨_, hx, hs⟩ => hs (rBounce_never_stuck hx)

/-! ### …and neither is `LettersIn`

The other hypothesis `exists_stuck_reflect` keeps, in the form
`exists_stuck_nested` uses it: `LettersIn` is what makes `Confined` a step
invariant, and so what keeps a perfectly well-behaved prefix dormant.

`rCycleBad` cycles `[10] → [11] → [5] → [10] → …`, and the `5` is a foreign
outer marker — the one letter `LettersIn 10 13` forbids.  Confinement fails
exactly there, and `rPre`, which is `KeyedOutside` and was dormant for three
words, fires and parks the union on a word nothing rewrites. -/

private def rCycleBad : Program ℕ :=
  [⟨[10], [11], false⟩, ⟨[11], [5], false⟩, ⟨[5], [10], false⟩]

example : ¬ LettersIn 10 13 rCycleBad := by decide
example : Confined 3 20 10 13 [10] := by decide

/-- The word the block breaks confinement on. -/
example : ¬ Confined 3 20 10 13 [5] := by decide

/-- The union halts after three rewrites — the block's two, then `rPre`'s. -/
example : run 4 (rPre ++ rCycleBad ++ rPost) [10] = some [6] := rfl
example : run 3 (rPre ++ rCycleBad ++ rPost) [10] = none := rfl
example : step (rPre ++ rCycleBad ++ rPost) [6] = .halt [6] := rfl

private theorem rCycleBad_cycles {v w : Word ℕ} (h : Reaches rCycleBad v w) :
    (v = [10] ∨ v = [11] ∨ v = [5]) → (w = [10] ∨ w = [11] ∨ w = [5]) := by
  induction h with
  | refl _ => exact id
  | @head a b c hs _ ih =>
    intro hv
    refine ih ?_
    rcases hv with rfl | rfl | rfl
    · rw [show step rCycleBad [10] = StepResult.next [11] from rfl] at hs
      exact Or.inr (Or.inl (StepResult.next.inj hs).symm)
    · rw [show step rCycleBad [11] = StepResult.next [5] from rfl] at hs
      exact Or.inr (Or.inr (StepResult.next.inj hs).symm)
    · rw [show step rCycleBad [5] = StepResult.next [10] from rfl] at hs
      exact Or.inl (StepResult.next.inj hs).symm

private theorem rCycleBad_never_stuck {w : Word ℕ}
    (h : Reaches rCycleBad [10] w) : Applies rCycleBad w := by
  rcases rCycleBad_cycles h (Or.inl rfl) with rfl | rfl | rfl
  · exact applies_of_step_next (show step rCycleBad [10] = .next [11] from rfl)
  · exact applies_of_step_next (show step rCycleBad [11] = .next [5] from rfl)
  · exact applies_of_step_next (show step rCycleBad [5] = .next [10] from rfl)

example : ¬ ∃ x, Reaches rCycleBad [10] x ∧ ¬ Applies rCycleBad x :=
  fun ⟨_, hx, hs⟩ => hs (rCycleBad_never_stuck hx)

/-! ### The real gadgets

The stages a `comp` composite is actually built from.  `fetchProg b M'` is
keyed on `b … b+7`, `joinProg b M'` on `b … b+2` and `dropProg b M'` on
`b … b+3`, so each is `KeyedOutside` any callee interval that avoids its own
range — and none is keyed outside its own. -/

example : KeyedOutside 3 40 20 30 (fetchProg 4 12) := by decide
example : KeyedOutside 3 40 20 30 (joinProg 13 16) := by decide
example : KeyedOutside 3 40 20 30 (dropProg 16 19) := by decide

/-- A whole prefix of stages at once. -/
example : KeyedOutside 3 40 20 30
    (fetchProg 4 12 ++ joinProg 13 16 ++ dropProg 16 19) := by decide

/-- The control: a stage sitting *inside* the callee's interval is keyed on
nothing the callee avoids, so no rule of it qualifies. -/
example : ¬ KeyedOutside 3 40 20 30 (fetchProg 20 12) := by decide
example : ¬ KeyedOutside 3 40 4 12 (fetchProg 4 12) := by decide

/-- The callee's calling-convention word carries no foreign stage marker:
the start marker `20` is its own, the encoding is data, and the frame letter
`45` is beyond the outer interval.  This is `confined_cword` at numerals. -/
example : Confined 3 40 20 30 (cword 20 [1, 0] [0, 1, 2, 45]) := by decide

/-- …and the exit word likewise, with the done marker `21`. -/
example : Confined 3 40 20 30 (cword 21 [2] [0, 1, 2, 45]) := by decide

/-- The control: a frame letter that *is* an outer marker — a live marker of
some other stage — is exactly what `FrameOK` forbids, and it breaks
confinement. -/
example : ¬ Confined 3 40 20 30 (cword 20 [1] [0, 1, 2, 13]) := by decide

/-! ### Frame bookkeeping at numerals

The frame `[0, 1, 2, 45]` is data followed by a letter from beyond the whole
outer interval — the shape a caller hands down. -/

/-- Legal for the composite's interval `[3, 40)`… -/
example : FrameOK 3 40 [0, 1, 2, 45] := by decide

/-- …hence for a callee's `[20, 30)`.  This is `frameOK_mono`. -/
example : FrameOK 20 30 [0, 1, 2, 45] := by decide

/-- The control: `frameOK_mono` only runs one way.  A frame carrying the
foreign outer marker `35` passes the callee's narrower test and fails the
composite's, so the wide statement is not recoverable from the narrow one. -/
example : FrameOK 20 30 [0, 1, 2, 35] := by decide
example : ¬ FrameOK 3 40 [0, 1, 2, 35] := by decide

/-- Parking one encoded region in front of the frame — the stage word's
accumulator — keeps it a frame.  This is `frameOK_encList`; note the pushed
word is exactly the tail of the corresponding `cword`. -/
example : encList stick sep [1, 0] ++ bnd :: [0, 1, 2, 45]
    = [0, 1, 1, 2, 0, 1, 2, 45] := rfl
example : cword 20 [1, 0] [0, 1, 2, 45] = [20, 0, 1, 1, 2, 0, 1, 2, 45] := rfl
example : FrameOK 3 40 (encList stick sep [1, 0] ++ bnd :: [0, 1, 2, 45]) := by
  decide

/-- …and it composes, which is what a stage word needs: accumulator, then
argument tuple, then the caller's own frame. -/
example : encList stick sep [2] ++ bnd ::
      (encList stick sep [1, 0] ++ bnd :: [0, 1, 2, 45])
    = [0, 0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 45] := rfl
example : FrameOK 3 40 (encList stick sep [2] ++ bnd ::
    (encList stick sep [1, 0] ++ bnd :: [0, 1, 2, 45])) := by decide

/-- The control: `frameOK_encList`'s `dataBound ≤ lo` is load-bearing.  At
`lo = 1` the frame `[45]` is legal, but the pushed encoding is not — the
separator `sep = 1` is itself inside `[1, 40)`. -/
example : FrameOK 1 40 [45] := by decide
example : encList stick sep [1] ++ bnd :: [45] = [0, 1, 2, 45] := rfl
example : ¬ FrameOK 1 40 (encList stick sep [1] ++ bnd :: [45]) := by decide

end Detlovs

end ComputabilityEquivalence
