import ComputabilityEquivalence.Models.DetlovsRegions

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false

/-!
# Detlovs compiler: the `fetch` gadget

`Models/DetlovsRegions.lean` gave the two gadgets that *destroy* structure: `joinProg` merges two
adjacent regions and `dropProg` erases one.  The `comp` construction also needs
the one gadget that *creates* it.  Between consecutive callees the stage word
reads

```
b :: enc(acc) ++ bnd :: enc(v) ++ bnd :: suffix
```

and the next callee `g i` must be handed its own private copy of the argument
vector `v`, because it will consume it.  `fetchProg b M'` produces that copy:

```
b   :: enc(acc) ++ bnd :: enc(v) ++ bnd :: suffix
  ⟶ M' :: enc(v) ++ bnd :: enc(acc) ++ bnd :: enc(v) ++ bnd :: suffix
```

The fresh copy is delivered *at the front*, immediately behind the exit marker,
which is exactly the shape `cword M' v suffix'` that a compiled block expects —
so the callee's block can be dropped in behind this gadget with no further
plumbing.  The original `v` survives untouched at the far right, ready for the
callee after that.

## Why a copy is hard, and how the loop works

Copying is the one operation a normal algorithm cannot do in a single sweep.
A rewriting rule sees a bounded window, so a letter can only be duplicated
where it stands; carrying the duplicate across an arbitrary distance takes a
loop, and the loop must remember *how far along the source it has got*.  With
no counters available, the position is remembered by the tape itself: the gadget
maintains four regions

```
C ++ bnd :: A ++ bnd :: Rst ++ bnd :: (b+2) :: V ++ bnd :: suffix
```

(`loopWord` below), where `C` is the copy built so far, `A` is the accumulator
parked in the middle, `Rst` is the part of the source already restored behind
the read head, and `V` is the part not yet read.  The marker `b+2` sits exactly
at the boundary between `Rst` and `V`, so *the marker's own position is the loop
counter*.

One round moves the first letter `a` of `V` to the end of both `C` and `Rst`,
in nine steps: read `a` off (`fPickProg`, which duplicates it in place), carry
one copy left across `Rst` (`carryLeftProg (b+3)`), cross the wall into the
accumulator region (`fCrossProg`), carry it left across `A`
(`carryLeftProg (b+4)`), deposit it at the end of `C` (`fDropProg`), then walk
the marker back right across `A` (`travelProg (b+5)`, `fBack`) and across
`Rst ++ [a]` (`travelProg (b+6)`, `fLoop`) to re-establish the invariant.  The
loop is entered by `fEnter`/`travelProg (b+1)`/`fSplit` and left by `fDone` as
soon as the letter to the right of the marker is a wall rather than a data
letter — the second dormancy guard of `wallKeyedProg`.  A final leftward sweep
(`travelLeftProg (b+7)`) and a rename (`fExit`) publish the result.

Twenty-nine rules, control window `[b, b+8)`.  As with `joinProg` and
`dropProg` the exit marker `M'` is external and unconstrained.

## Cost

An exact step count follows from the round decomposition: with `m = |enc v|`
and `k = |enc acc|` the gadget takes

```
2k + 7 + 8m + m² + 2mk
```

steps.  The quadratic term is the price of re-walking the restored prefix once
per copied letter, and is unavoidable for a single-marker copy.

## Proof shape

Every one of the fifteen moves is stated once, over an *arbitrary* inert left
context `L` and right context `R` (`fetch_step_*` for single rules,
`fetch_phase_*` for the primitive loops).  Each such lemma discharges its own
seam obligation — dormancy of everything earlier in the rule list — using
`LhsMarkedIn` for the rules keyed on smaller markers plus one bespoke
`not_applies_*` for the immediately preceding phase.  `fetch_round` then chains
the fifteen with no seam reasoning at all, only word-shape bookkeeping; that is
what keeps the proof linear in the number of moves rather than quadratic.
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-! ## Data words

`joinProg` and `dropProg` only ever saw whole `encList` blocks, so
`inert_encList` sufficed.  The copy loop cuts a block in two: `C`, `Rst` and
`V` are a *prefix* and a *suffix* of `enc v`, and neither is `encList` of
anything.  What survives the cut is the weaker property that every letter is
`stick` or `sep`, which is all the gadget's rules ever need. -/

/-- Every letter is a data letter. -/
def DataWord (w : Word ℕ) : Prop := ∀ x ∈ w, x ∈ ([stick, sep] : List ℕ)

theorem dataWord_nil : DataWord [] := by
  intro x hx
  exact absurd hx List.not_mem_nil

theorem dataWord_cons {a : ℕ} {w : Word ℕ} (ha : a ∈ ([stick, sep] : List ℕ))
    (hw : DataWord w) : DataWord (a :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hw x hx

theorem dataWord_append {u v : Word ℕ} (hu : DataWord u) (hv : DataWord v) :
    DataWord (u ++ v) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hu x hx
  · exact hv x hx

theorem dataWord_singleton {a : ℕ} (ha : a ∈ ([stick, sep] : List ℕ)) :
    DataWord [a] :=
  dataWord_cons ha dataWord_nil

theorem dataWord_encList (l : List ℕ) : DataWord (encList stick sep l) := by
  intro x hx
  rcases mem_encList hx with rfl | rfl <;> simp

/-- A data word is inert for any control window that starts at or above
`dataBound`. -/
theorem inert_of_dataWord {lo hi : ℕ} (hd : dataBound ≤ lo) {w : Word ℕ}
    (hw : DataWord w) : Inert lo hi w := by
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  intro x hx
  rcases mem_pair (hw x hx) with rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)

/-- Every letter is a data letter *or a region wall*.  The gadget's final
leftward sweep crosses all three regions and both walls between them, so its
alphabet is `[stick, sep, bnd]` rather than `[stick, sep]`; every other phase
stops at a wall and so uses `DataWord`. -/
def Data3Word (w : Word ℕ) : Prop := ∀ x ∈ w, x ∈ ([stick, sep, bnd] : List ℕ)

theorem data3Word_nil : Data3Word [] := by
  intro x hx
  exact absurd hx List.not_mem_nil

theorem data3Word_cons {a : ℕ} {w : Word ℕ}
    (ha : a ∈ ([stick, sep, bnd] : List ℕ)) (hw : Data3Word w) :
    Data3Word (a :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hw x hx

theorem data3Word_append {u v : Word ℕ} (hu : Data3Word u) (hv : Data3Word v) :
    Data3Word (u ++ v) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hu x hx
  · exact hv x hx

/-- The two payload letters are among the three, so every data word is a
`Data3Word`.  This is how the three regions are lifted into the sweep's
alphabet. -/
theorem data3Word_of_dataWord {w : Word ℕ} (hw : DataWord w) : Data3Word w := by
  intro x hx
  rcases mem_pair (hw x hx) with rfl | rfl <;> simp

theorem data3Word_bnd : Data3Word [bnd] := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · simp
  · exact absurd hx List.not_mem_nil

/-- A wall-crossing word is inert too: `bnd` is below `dataBound` just as the
payload letters are. -/
theorem inert_of_data3Word {lo hi : ℕ} (hd : dataBound ≤ lo) {w : Word ℕ}
    (hw : Data3Word w) : Inert lo hi w := by
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  intro x hx
  have hx3 := hw x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3
  rcases hx3 with rfl | rfl | rfl <;> exact Or.inl (by omega)

/-! ## The rules

`fPickProg`, `fCrossProg` and `fDropProg` are the three wall-keyed families:
each fires only with the marker pressed against a `bnd`, and each dispatches on
the data letter to the marker's right. -/

/-- Lay a scratch wall at the left end and arm the right-traveller. -/
def fEnter (b : ℕ) : Rule ℕ := ⟨[b], [bnd, b + 1], false⟩

/-- Split the accumulator off with a second wall and enter the loop. -/
def fSplit (b : ℕ) : Rule ℕ := ⟨[b + 1, bnd], [bnd, bnd, b + 2], false⟩

/-- Read the next source letter, leaving a copy of it in place. -/
def fPickProg (b : ℕ) : Program ℕ :=
  wallKeyedProg bnd (b + 2) [stick, sep] fun a => [a, b + 3, a, bnd]

/-- The source is exhausted: hand over to the exit sweep. -/
def fDone (b : ℕ) : Rule ℕ := ⟨[b + 2, bnd], [b + 7], false⟩

/-- The ferried letter crosses from the restore region into the accumulator. -/
def fCrossProg (b : ℕ) : Program ℕ :=
  wallKeyedProg bnd (b + 3) [stick, sep] fun a => [b + 4, a, bnd]

/-- Deposit the ferried letter at the end of the copy. -/
def fDropProg (b : ℕ) : Program ℕ :=
  wallKeyedProg bnd (b + 4) [stick, sep] fun a => [a, bnd, b + 5]

/-- Cross back over the accumulator's right wall. -/
def fBack (b : ℕ) : Rule ℕ := ⟨[b + 5, bnd], [bnd, b + 6], false⟩

/-- Re-establish the loop invariant. -/
def fLoop (b : ℕ) : Rule ℕ := ⟨[b + 6, bnd], [bnd, b + 2], false⟩

/-- Eat nothing, publish the exit marker. -/
def fExit (b M' : ℕ) : Rule ℕ := ⟨[b + 7], [M'], false⟩

/-! ### The rule list, in seam order

The gadget is spelled as a chain of *prefixes* rather than as one long
`++`-expression: `fPre2 b` is everything strictly before the first wall-keyed
family, `fPre3 b` everything before the first carry, and so on.  Each prefix is
exactly the dormancy obligation of the move that follows it, so the seam lemmas
below can name it instead of re-deriving it. -/

/-- Entry: lay the walls and arm the loop. -/
def fPre2 (b : ℕ) : Program ℕ :=
  fEnter b :: (travelProg (b + 1) [stick, sep] ++ [fSplit b])

/-- …through the read-and-dispatch step. -/
def fPre3 (b : ℕ) : Program ℕ := fPre2 b ++ (fPickProg b ++ [fDone b])

/-- …through the crossing into the accumulator. -/
def fPre5 (b : ℕ) : Program ℕ :=
  fPre3 b ++ (carryLeftProg (b + 3) [stick, sep] [stick, sep] ++ fCrossProg b)

/-- …through the deposit at the end of the copy. -/
def fPre7 (b : ℕ) : Program ℕ :=
  fPre5 b ++ (carryLeftProg (b + 4) [stick, sep] [stick, sep] ++ fDropProg b)

/-- …through the return across the accumulator. -/
def fPre9 (b : ℕ) : Program ℕ :=
  fPre7 b ++ (travelProg (b + 5) [stick, sep] ++ [fBack b])

/-- …through the return across the restored source. -/
def fPre11 (b : ℕ) : Program ℕ :=
  fPre9 b ++ (travelProg (b + 6) [stick, sep] ++ [fLoop b])

/-- The twenty-nine rule copier. -/
def fetchProg (b M' : ℕ) : Program ℕ :=
  fPre11 b ++ (travelLeftProg (b + 7) [stick, sep, bnd] ++ [fExit b M'])

/-- The gadget really is built from the `Models/MarkovPrimitives.lean`
primitives, so their `_reaches_gen` lemmas apply verbatim.  Spelling the whole
rule list out once also pins the *order*, which every seam lemma depends on. -/
example (b M' : ℕ) :
    fetchProg b M' =
      [⟨[b], [bnd, b + 1], false⟩,
       ⟨[b + 1, stick], [stick, b + 1], false⟩,
       ⟨[b + 1, sep], [sep, b + 1], false⟩,
       ⟨[b + 1, bnd], [bnd, bnd, b + 2], false⟩,
       ⟨[bnd, b + 2, stick], [stick, b + 3, stick, bnd], false⟩,
       ⟨[bnd, b + 2, sep], [sep, b + 3, sep, bnd], false⟩,
       ⟨[b + 2, bnd], [b + 7], false⟩,
       ⟨[stick, b + 3, stick], [b + 3, stick, stick], false⟩,
       ⟨[stick, b + 3, sep], [b + 3, sep, stick], false⟩,
       ⟨[sep, b + 3, stick], [b + 3, stick, sep], false⟩,
       ⟨[sep, b + 3, sep], [b + 3, sep, sep], false⟩,
       ⟨[bnd, b + 3, stick], [b + 4, stick, bnd], false⟩,
       ⟨[bnd, b + 3, sep], [b + 4, sep, bnd], false⟩,
       ⟨[stick, b + 4, stick], [b + 4, stick, stick], false⟩,
       ⟨[stick, b + 4, sep], [b + 4, sep, stick], false⟩,
       ⟨[sep, b + 4, stick], [b + 4, stick, sep], false⟩,
       ⟨[sep, b + 4, sep], [b + 4, sep, sep], false⟩,
       ⟨[bnd, b + 4, stick], [stick, bnd, b + 5], false⟩,
       ⟨[bnd, b + 4, sep], [sep, bnd, b + 5], false⟩,
       ⟨[b + 5, stick], [stick, b + 5], false⟩,
       ⟨[b + 5, sep], [sep, b + 5], false⟩,
       ⟨[b + 5, bnd], [bnd, b + 6], false⟩,
       ⟨[b + 6, stick], [stick, b + 6], false⟩,
       ⟨[b + 6, sep], [sep, b + 6], false⟩,
       ⟨[b + 6, bnd], [bnd, b + 2], false⟩,
       ⟨[stick, b + 7], [b + 7, stick], false⟩,
       ⟨[sep, b + 7], [b + 7, sep], false⟩,
       ⟨[bnd, b + 7], [b + 7, bnd], false⟩,
       ⟨[b + 7], [M'], false⟩] := rfl

/-- Twenty-nine rules, independent of the base. -/
example (b M' : ℕ) : (fetchProg b M').length = 29 := rfl

/-! ## Alphabet side conditions

Every move lemma below needs the same handful of facts about the three data
letters: they sit below any legal control window, `stick` and `sep` are not
`bnd`, and no control letter is a data letter.  Proving them once here keeps
the fifteen move lemmas down to their actual content. -/

/-- The data letters sit below any legal control window. -/
theorem data_below {lo : ℕ} (hd : dataBound ≤ lo) :
    stick < lo ∧ sep < lo ∧ bnd < lo := by
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  exact ⟨by omega, by omega, by omega⟩

/-- …so neither `stick` nor `sep` is a control letter. -/
theorem data_ctrl_free {lo hi : ℕ} (hd : dataBound ≤ lo) :
    ∀ x ∈ ([stick, sep] : List ℕ), ¬ (lo ≤ x ∧ x < hi) := by
  obtain ⟨hstL, hspL, -⟩ := data_below hd
  intro x hx
  rcases mem_pair hx with rfl | rfl <;> omega

/-- …nor is `bnd`. -/
theorem data3_ctrl_free {lo hi : ℕ} (hd : dataBound ≤ lo) :
    ∀ x ∈ ([stick, sep, bnd] : List ℕ), ¬ (lo ≤ x ∧ x < hi) := by
  obtain ⟨hstL, hspL, hbnL⟩ := data_below hd
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> omega

/-- `stick` and `sep` are not `bnd`: the guard that stops a travelling marker
at a region wall. -/
theorem data_ne_bnd : ∀ x ∈ ([stick, sep] : List ℕ), x ≠ bnd := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  intro x hx
  rcases mem_pair hx with rfl | rfl <;> omega

/-- A control letter differs from every data letter. -/
theorem ctrl_ne_data {lo M : ℕ} (hd : dataBound ≤ lo) (hM : lo ≤ M) :
    ∀ x ∈ ([stick, sep] : List ℕ), M ≠ x := by
  obtain ⟨hstL, hspL, -⟩ := data_below hd
  intro x hx
  rcases mem_pair hx with rfl | rfl <;> omega

/-- …including `bnd`. -/
theorem ctrl_ne_data3 {lo M : ℕ} (hd : dataBound ≤ lo) (hM : lo ≤ M) :
    ∀ x ∈ ([stick, sep, bnd] : List ℕ), M ≠ x := by
  obtain ⟨hstL, hspL, hbnL⟩ := data_below hd
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> omega

theorem ctrl_not_mem_data {lo M : ℕ} (hd : dataBound ≤ lo) (hM : lo ≤ M) :
    M ∉ ([stick, sep] : List ℕ) := fun h => ctrl_ne_data hd hM M h rfl

theorem ctrl_not_mem_data3 {lo M : ℕ} (hd : dataBound ≤ lo) (hM : lo ≤ M) :
    M ∉ ([stick, sep, bnd] : List ℕ) := fun h => ctrl_ne_data3 hd hM M h rfl

/-- The letters of an encoded region are exactly the two payload letters —
the alphabet hypothesis of every `travel`/`carry` phase. -/
theorem mem_data_encList {l : List ℕ} :
    ∀ a ∈ encList stick sep l, a ∈ ([stick, sep] : List ℕ) := by
  intro a ha
  rcases mem_encList ha with rfl | rfl <;> simp

/-! ## The wall-keyed gadget's generic halves

`wallKeyedProg` is the one primitive whose right-hand sides are not a
marker-preserving rename of its left-hand sides — each of the three families
*hands the marker on* to the next phase — so `soloProg_of_ctrl` and
`lhsMarkedIn_of_ctrl` do not apply and the disciplines are proved directly.
The left side is always `[W, M, a]`, so `ctrlOf_triple_mid` reads it. -/

theorem ctrlOf_wallKeyed_lhs {lo hi W M : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hW : ¬ (lo ≤ W ∧ W < hi)) {A : List ℕ}
    (hA : ∀ x ∈ A, ¬ (lo ≤ x ∧ x < hi)) {f : ℕ → Word ℕ} :
    ∀ r ∈ wallKeyedProg W M A f, ctrlOf lo hi r.lhs = [M] := by
  intro r hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
  exact ctrlOf_triple_mid hM hW (hA d hd)

theorem lhsMarkedIn_wallKeyed {lo hi a c W M : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hac : a ≤ M ∧ M < c) {A : List ℕ} {f : ℕ → Word ℕ} :
    LhsMarkedIn lo hi a c (wallKeyedProg W M A f) := by
  intro r hr
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hr
  exact ⟨M, by simp, hM, hac⟩

theorem soloProg_wallKeyed {lo hi W M : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hW : ¬ (lo ≤ W ∧ W < hi)) {A : List ℕ}
    (hA : ∀ x ∈ A, ¬ (lo ≤ x ∧ x < hi)) {f : ℕ → Word ℕ}
    (hf : ∀ x ∈ A, (ctrlOf lo hi (f x)).length ≤ 1) :
    SoloProg lo hi (wallKeyedProg W M A f) := by
  intro r hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
  have h1 : ctrlOf lo hi (⟨[W, M, d], f d, false⟩ : Rule ℕ).lhs = [M] :=
    ctrlOf_triple_mid hM hW (hA d hd)
  exact ⟨by simp [h1], hf d hd⟩

theorem lettersIn_wallKeyed {lo hi W M : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hW : W < dataBound) {A : List ℕ} (hA : ∀ x ∈ A, x < dataBound)
    {f : ℕ → Word ℕ}
    (hf : ∀ x ∈ A, ∀ z ∈ f x, z < dataBound ∨ (lo ≤ z ∧ z < hi)) :
    LettersIn lo hi (wallKeyedProg W M A f) := by
  intro r hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
  refine ⟨?_, hf d hd⟩
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact Or.inl hW
  · exact Or.inr hM
  · exact Or.inl (hA _ hd)

theorem doneFree_wallKeyed {d W M : ℕ} (hdW : d ≠ W) (hdM : d ≠ M)
    {A : List ℕ} (hdA : ∀ x ∈ A, d ≠ x) {f : ℕ → Word ℕ} :
    DoneFree d (wallKeyedProg W M A f) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  intro hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact hdW rfl
  · exact hdM rfl
  · exact hdA _ he rfl

theorem nonTerminal_wallKeyed {W M : ℕ} {A : List ℕ} {f : ℕ → Word ℕ} :
    NonTerminal (wallKeyedProg W M A f) := by
  intro r hr
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hr
  rfl

/-! ### The other primitives' window halves

`travel`, `travelLeft` and `carry` all preserve their marker, so their
`ctrlOf` lemmas feed `lhsMarkedIn_of_ctrl` directly. -/

theorem lhsMarkedIn_travel {lo hi a c M : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hac : a ≤ M ∧ M < c) {T : List ℕ}
    (hT : ∀ x ∈ T, ¬ (lo ≤ x ∧ x < hi)) :
    LhsMarkedIn lo hi a c (travelProg M T) :=
  lhsMarkedIn_of_ctrl (ctrlOf_travelProg hM hT) hac

theorem lhsMarkedIn_travelLeft {lo hi a c M : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hac : a ≤ M ∧ M < c) {T : List ℕ}
    (hT : ∀ x ∈ T, ¬ (lo ≤ x ∧ x < hi)) :
    LhsMarkedIn lo hi a c (travelLeftProg M T) :=
  lhsMarkedIn_of_ctrl (ctrlOf_travelLeftProg hM hT) hac

theorem lhsMarkedIn_carryLeft {lo hi a c M : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hac : a ≤ M ∧ M < c) {T A : List ℕ}
    (hT : ∀ x ∈ T, ¬ (lo ≤ x ∧ x < hi))
    (hA : ∀ x ∈ A, ¬ (lo ≤ x ∧ x < hi)) :
    LhsMarkedIn lo hi a c (carryLeftProg M T A) :=
  lhsMarkedIn_of_ctrl (ctrlOf_carryLeftProg hM hT hA) hac

/-! ## The seven prefix windows

Each `fPreK` is exactly the set of rules that must be dormant at the seam
following it, and each is pinned by the window `[lo, b + j)` that excludes
the marker the seam fires on.  The chain is stated once so the move lemmas
can cite it; every link is `lhsMarkedIn_append` over the previous one. -/

theorem lhsMarkedIn_fEnter {lo hi b : ℕ} {P : Program ℕ} (_hd : dataBound ≤ lo)
    (hlo : lo ≤ b) (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P) :
    LhsMarkedIn lo hi lo (b + 1) (P ++ [fEnter b]) :=
  lhsMarkedIn_append (lhsMarkedIn_mono hP (le_refl _) (by omega))
    (lhsMarkedIn_cons ⟨b, by simp [fEnter], ⟨by omega, by omega⟩, by omega⟩
      lhsMarkedIn_nil)

theorem lhsMarkedIn_fPre2 {lo hi b : ℕ} {P : Program ℕ} (hd : dataBound ≤ lo)
    (hlo : lo ≤ b) (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P) :
    LhsMarkedIn lo hi lo (b + 2) (P ++ fPre2 b) := by
  have hsplit : P ++ fPre2 b =
      (P ++ [fEnter b]) ++ (travelProg (b + 1) [stick, sep] ++ [fSplit b]) := by
    rw [fPre2]; simp
  rw [hsplit]
  refine lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_fEnter hd hlo hhi hP) (le_refl _) (by omega))
    (lhsMarkedIn_append
      (lhsMarkedIn_travel ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (data_ctrl_free hd))
      (lhsMarkedIn_cons ⟨b + 1, by simp [fSplit], ⟨by omega, by omega⟩, by omega⟩
        lhsMarkedIn_nil))

theorem lhsMarkedIn_fPre3 {lo hi b : ℕ} {P : Program ℕ} (hd : dataBound ≤ lo)
    (hlo : lo ≤ b) (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P) :
    LhsMarkedIn lo hi lo (b + 3) (P ++ fPre3 b) := by
  have hsplit : P ++ fPre3 b =
      (P ++ fPre2 b) ++ (fPickProg b ++ [fDone b]) := by
    rw [fPre3]; simp
  rw [hsplit]
  refine lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_fPre2 hd hlo hhi hP) (le_refl _) (by omega))
    (lhsMarkedIn_append
      (lhsMarkedIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩)
      (lhsMarkedIn_cons ⟨b + 2, by simp [fDone], ⟨by omega, by omega⟩, by omega⟩
        lhsMarkedIn_nil))

theorem lhsMarkedIn_fPre5 {lo hi b : ℕ} {P : Program ℕ} (hd : dataBound ≤ lo)
    (hlo : lo ≤ b) (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P) :
    LhsMarkedIn lo hi lo (b + 4) (P ++ fPre5 b) := by
  have hsplit : P ++ fPre5 b = (P ++ fPre3 b) ++
      (carryLeftProg (b + 3) [stick, sep] [stick, sep] ++ fCrossProg b) := by
    rw [fPre5]; simp
  rw [hsplit]
  refine lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_fPre3 hd hlo hhi hP) (le_refl _) (by omega))
    (lhsMarkedIn_append
      (lhsMarkedIn_carryLeft ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (data_ctrl_free hd) (data_ctrl_free hd))
      (lhsMarkedIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩))

theorem lhsMarkedIn_fPre7 {lo hi b : ℕ} {P : Program ℕ} (hd : dataBound ≤ lo)
    (hlo : lo ≤ b) (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P) :
    LhsMarkedIn lo hi lo (b + 5) (P ++ fPre7 b) := by
  have hsplit : P ++ fPre7 b = (P ++ fPre5 b) ++
      (carryLeftProg (b + 4) [stick, sep] [stick, sep] ++ fDropProg b) := by
    rw [fPre7]; simp
  rw [hsplit]
  refine lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_fPre5 hd hlo hhi hP) (le_refl _) (by omega))
    (lhsMarkedIn_append
      (lhsMarkedIn_carryLeft ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (data_ctrl_free hd) (data_ctrl_free hd))
      (lhsMarkedIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩))

theorem lhsMarkedIn_fPre9 {lo hi b : ℕ} {P : Program ℕ} (hd : dataBound ≤ lo)
    (hlo : lo ≤ b) (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P) :
    LhsMarkedIn lo hi lo (b + 6) (P ++ fPre9 b) := by
  have hsplit : P ++ fPre9 b =
      (P ++ fPre7 b) ++ (travelProg (b + 5) [stick, sep] ++ [fBack b]) := by
    rw [fPre9]; simp
  rw [hsplit]
  refine lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_fPre7 hd hlo hhi hP) (le_refl _) (by omega))
    (lhsMarkedIn_append
      (lhsMarkedIn_travel ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (data_ctrl_free hd))
      (lhsMarkedIn_cons ⟨b + 5, by simp [fBack], ⟨by omega, by omega⟩, by omega⟩
        lhsMarkedIn_nil))

theorem lhsMarkedIn_fPre11 {lo hi b : ℕ} {P : Program ℕ} (hd : dataBound ≤ lo)
    (hlo : lo ≤ b) (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P) :
    LhsMarkedIn lo hi lo (b + 7) (P ++ fPre11 b) := by
  have hsplit : P ++ fPre11 b =
      (P ++ fPre9 b) ++ (travelProg (b + 6) [stick, sep] ++ [fLoop b]) := by
    rw [fPre11]; simp
  rw [hsplit]
  refine lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_fPre9 hd hlo hhi hP) (le_refl _) (by omega))
    (lhsMarkedIn_append
      (lhsMarkedIn_travel ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (data_ctrl_free hd))
      (lhsMarkedIn_cons ⟨b + 6, by simp [fLoop], ⟨by omega, by omega⟩, by omega⟩
        lhsMarkedIn_nil))

/-! ## The fifteen seam decompositions

Every move lemma cites `step_seam`, `step_embed` or `reaches_embed_phase`, and
each of those wants `Q` presented as `pinned-prefix ++ firing-program ++ rest`.
The prefixes already have names — they are the `fPreK` of the previous section —
so all that is missing is a name for each *suffix*.  The `fPostK b M'` below are
exactly the complements: `fetchProg b M' = fPreK b ++ fPostK b M'` for every
`K`, and `fPost0` is the complement of the single entry rule.

Naming the suffixes is what keeps the fifteen decomposition lemmas one line
each instead of re-spelling up to fourteen chunks apiece; `fetchProg_eq` and
the length audits below check that the two chains really do reassemble into
`fetchProg`, so nothing is taken on trust. -/

/-- Everything after `fPre11 b`: the final leftward walk and the exit rule. -/
def fPost11 (b M' : ℕ) : Program ℕ :=
  travelLeftProg (b + 7) [stick, sep, bnd] ++ [fExit b M']

/-- Everything after `fPre9 b`. -/
def fPost9 (b M' : ℕ) : Program ℕ :=
  travelProg (b + 6) [stick, sep] ++ [fLoop b] ++ fPost11 b M'

/-- Everything after `fPre7 b`. -/
def fPost7 (b M' : ℕ) : Program ℕ :=
  travelProg (b + 5) [stick, sep] ++ [fBack b] ++ fPost9 b M'

/-- Everything after `fPre5 b`. -/
def fPost5 (b M' : ℕ) : Program ℕ :=
  carryLeftProg (b + 4) [stick, sep] [stick, sep] ++ fDropProg b ++ fPost7 b M'

/-- Everything after `fPre3 b`. -/
def fPost3 (b M' : ℕ) : Program ℕ :=
  carryLeftProg (b + 3) [stick, sep] [stick, sep] ++ fCrossProg b ++ fPost5 b M'

/-- Everything after `fPre2 b`. -/
def fPost2 (b M' : ℕ) : Program ℕ :=
  fPickProg b ++ [fDone b] ++ fPost3 b M'

/-- Everything after the single entry rule `fEnter b`. -/
def fPost0 (b M' : ℕ) : Program ℕ :=
  travelProg (b + 1) [stick, sep] ++ [fSplit b] ++ fPost2 b M'

/-- The two chains really are complements: reading `fetchProg` forwards from
the entry rule gives back the whole program. -/
theorem fetchProg_eq (b M' : ℕ) : fetchProg b M' = fEnter b :: fPost0 b M' := by
  simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2,
    fPost0, fPost2, fPost3, fPost5, fPost7, fPost9, fPost11]

/-- Twenty-eight rules follow the entry rule. -/
example (b M' : ℕ) : (fPost0 b M').length = 28 := rfl

/-- …and the six intermediate complements have the lengths the prefix chain
predicts. -/
example (b M' : ℕ) :
    ((fPost2 b M').length, (fPost3 b M').length, (fPost5 b M').length,
      (fPost7 b M').length, (fPost9 b M').length, (fPost11 b M').length)
      = (25, 22, 16, 10, 7, 4) := rfl

/-- …and each complement is exactly the twenty-nine rules minus its prefix. -/
example (b : ℕ) :
    ((fPre2 b).length, (fPre3 b).length, (fPre5 b).length, (fPre7 b).length,
      (fPre9 b).length, (fPre11 b).length) = (4, 7, 13, 19, 22, 25) := rfl

/-- Prefix and complement partition the program at every seam. -/
example (b M' : ℕ) : fetchProg b M' = fPre2 b ++ fPost2 b M' := by
  simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2,
    fPost2, fPost3, fPost5, fPost7, fPost9, fPost11]

example (b M' : ℕ) : fetchProg b M' = fPre11 b ++ fPost11 b M' := by
  simp [fetchProg, fPost11]

/-- The uniform rewriting recipe for every seam: unfold both chains and let
`simp` reassociate.  Each statement below places the firing program in the
middle slot that `step_seam` / `step_embed` / `reaches_embed_phase` expect. -/
theorem fetch_at_enter {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ [fEnter b] ++ (fPost0 b M' ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2,
    fPost0, fPost2, fPost3, fPost5, fPost7, fPost9, fPost11]

theorem fetch_at_t1 {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ [fEnter b] ++ travelProg (b + 1) [stick, sep] ++
      (([fSplit b] ++ fPost2 b M') ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2,
    fPost2, fPost3, fPost5, fPost7, fPost9, fPost11]

theorem fetch_at_split {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ [fEnter b] ++ travelProg (b + 1) [stick, sep] ++ [fSplit b] ++
      (fPost2 b M' ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2,
    fPost2, fPost3, fPost5, fPost7, fPost9, fPost11]

theorem fetch_at_pick {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre2 b ++ fPickProg b ++ (([fDone b] ++ fPost3 b M') ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2,
    fPost3, fPost5, fPost7, fPost9, fPost11]

theorem fetch_at_done {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre2 b ++ fPickProg b ++ [fDone b] ++ (fPost3 b M' ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2,
    fPost3, fPost5, fPost7, fPost9, fPost11]

theorem fetch_at_carry3 {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre3 b ++ carryLeftProg (b + 3) [stick, sep] [stick, sep] ++
      ((fCrossProg b ++ fPost5 b M') ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3,
    fPost5, fPost7, fPost9, fPost11]

theorem fetch_at_cross {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre3 b ++ carryLeftProg (b + 3) [stick, sep] [stick, sep] ++
      fCrossProg b ++ (fPost5 b M' ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3,
    fPost5, fPost7, fPost9, fPost11]

theorem fetch_at_carry4 {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre5 b ++ carryLeftProg (b + 4) [stick, sep] [stick, sep] ++
      ((fDropProg b ++ fPost7 b M') ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5,
    fPost7, fPost9, fPost11]

theorem fetch_at_drop {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre5 b ++ carryLeftProg (b + 4) [stick, sep] [stick, sep] ++
      fDropProg b ++ (fPost7 b M' ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPre5,
    fPost7, fPost9, fPost11]

theorem fetch_at_t5 {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre7 b ++ travelProg (b + 5) [stick, sep] ++
      (([fBack b] ++ fPost9 b M') ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPost9, fPost11]

theorem fetch_at_back {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre7 b ++ travelProg (b + 5) [stick, sep] ++ [fBack b] ++
      (fPost9 b M' ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPre7, fPost9, fPost11]

theorem fetch_at_t6 {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre9 b ++ travelProg (b + 6) [stick, sep] ++
      (([fLoop b] ++ fPost11 b M') ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPost11]

theorem fetch_at_loop {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre9 b ++ travelProg (b + 6) [stick, sep] ++ [fLoop b] ++
      (fPost11 b M' ++ S) := by
  rw [hQ]; simp [fetchProg, fPre11, fPre9, fPost11]

theorem fetch_at_t7 {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre11 b ++ travelLeftProg (b + 7) [stick, sep, bnd] ++
      ([fExit b M'] ++ S) := by
  rw [hQ]; simp [fetchProg]

theorem fetch_at_exit {Q P S : Program ℕ} {b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) :
    Q = P ++ fPre11 b ++ travelLeftProg (b + 7) [stick, sep, bnd] ++
      [fExit b M'] ++ S := by
  rw [hQ]; simp [fetchProg]

/-! ## The fifteen moves

Each move is stated over an *arbitrary* inert left context `L` and inert right
context `R`, so the same lemma serves the entry, every round of the loop, and
the exit.  The hypothesis block is identical throughout — `hQ` places the
gadget inside the ambient program `Q`, `hd`/`hlo`/`hhi` place the control
window, and `hP` says the ambient prefix `P` keys on markers strictly below
`b`.  Nothing about the *loop invariant* appears here; that is assembled in
the next section.

Every proof is the same three steps: read the control letter of the current
word with `ctrlOf_marker`, discharge the dormancy of everything before the
firing program, and fire.  The dormancy argument is `pinnedAway_of_lhsMarkedIn`
against the prefix window of the previous section, extended — at the seven
seams that follow a multi-rule phase — by one bespoke `not_applies_*` for that
phase.  This is the seam-cost scaling law: the prefix grows, the per-seam
proof does not. -/

/-- Move 1 (entry).  Lay the scratch wall and arm the rightward traveller. -/
theorem fetch_step_enter {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (_hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R) :
    step Q (L ++ b :: R) = .next (L ++ bnd :: (b + 1) :: R) := by
  have hu : ctrlOf lo hi (L ++ b :: R) = [b] :=
    ctrlOf_marker hL hR (by omega) (by omega)
  refine step_seam (r := fEnter b) (fetch_at_enter hQ) rfl
    (not_applies_of_pinnedAway (pinnedAway_of_lhsMarkedIn hP (by omega)) hu) ?_
  show rewriteFirst? [b] [bnd, b + 1] (L ++ b :: R) = _
  rw [rewriteFirst?_single_hit _ (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega))]
  rfl

/-- Move 2 (entry).  Walk `b + 1` right across the accumulator. -/
theorem fetch_phase_t1 {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R w : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    (hw : DataWord w) :
    Reaches Q (L ++ (b + 1) :: (w ++ R)) (L ++ (w ++ (b + 1) :: R)) := by
  have hwI : Inert lo hi w := inert_of_dataWord hd hw
  have hu : ctrlOf lo hi (L ++ (b + 1) :: (w ++ R)) = [b + 1] :=
    ctrlOf_marker hL (inert_append hwI hR) (by omega) (by omega)
  refine reaches_embed_phase (fetch_at_t1 hQ)
    (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fEnter hd hlo hhi hP) (by omega))
    (ctrlOf_travelProg ⟨by omega, by omega⟩ (data_ctrl_free hd)) hu ?_
  exact travel_reaches_gen w L R
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega))
    (not_mem_of_inert hwI (by omega) (by omega)) hw

/-- Move 3 (entry).  Split the accumulator off with a second wall and hand the
tape to the copy loop. -/
theorem fetch_step_split {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R) :
    step Q (L ++ (b + 1) :: bnd :: R) = .next (L ++ bnd :: bnd :: (b + 2) :: R) := by
  obtain ⟨-, -, hbnL⟩ := data_below hd
  have hu : ctrlOf lo hi (L ++ (b + 1) :: bnd :: R) = [b + 1] :=
    ctrlOf_marker hL (inert_cons (Or.inl hbnL) hR) (by omega) (by omega)
  have hna : ¬ Applies (P ++ [fEnter b] ++ travelProg (b + 1) [stick, sep])
      (L ++ (b + 1) :: bnd :: R) := by
    refine not_applies_append (p := P ++ [fEnter b])
      (q := travelProg (b + 1) [stick, sep])
      (not_applies_of_pinnedAway
        (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fEnter hd hlo hhi hP)
          (by omega)) hu) ?_
    exact not_applies_travelProg (c := bnd) data_ne_bnd
      (not_mem_of_inert hL (by omega) (by omega))
      (not_mem_of_inert hR (by omega) (by omega)) (by omega)
  refine step_seam (r := fSplit b) (fetch_at_split hQ) rfl hna ?_
  show rewriteFirst? [b + 1, bnd] [bnd, bnd, b + 2] (L ++ (b + 1) :: bnd :: R) = _
  rw [rewriteFirst?_pair_hit [bnd, bnd, b + 2]
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega)) (by omega)]
  rfl

/-- Move 4 (loop).  Read the payload letter against the left wall, duplicate
it, and arm the leftward carry. -/
theorem fetch_step_pick {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    {a : ℕ} (ha : a ∈ ([stick, sep] : List ℕ)) :
    step Q (L ++ bnd :: (b + 2) :: a :: R)
      = .next (L ++ a :: (b + 3) :: a :: bnd :: R) := by
  obtain ⟨hstL, hspL, hbnL⟩ := data_below hd
  have haL : a < lo := by rcases mem_pair ha with rfl | rfl <;> omega
  have hsplit : L ++ bnd :: (b + 2) :: a :: R
      = (L ++ [bnd]) ++ (b + 2) :: (a :: R) := by simp
  have hu : ctrlOf lo hi (L ++ bnd :: (b + 2) :: a :: R) = [b + 2] := by
    rw [hsplit]
    exact ctrlOf_marker (inert_append hL (inert_bnd hbnL))
      (inert_cons (Or.inl haL) hR) (by omega) (by omega)
  refine step_embed_phase (fetch_at_pick hQ)
    (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre2 hd hlo hhi hP) (by omega))
    hu ?_
  exact wallKeyed_step (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega)) (by omega) (by omega) ha

/-- Move 5 (exit).  The letter past the last payload is the region wall, not a
payload, so the wall-keyed family is silent and the loop retires. -/
theorem fetch_step_done {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R) :
    step Q (L ++ bnd :: (b + 2) :: bnd :: R)
      = .next (L ++ bnd :: (b + 7) :: R) := by
  obtain ⟨-, -, hbnL⟩ := data_below hd
  have hLb : Inert lo hi (L ++ [bnd]) := inert_append hL (inert_bnd hbnL)
  have hsplit : L ++ bnd :: (b + 2) :: bnd :: R
      = (L ++ [bnd]) ++ (b + 2) :: (bnd :: R) := by simp
  have hu : ctrlOf lo hi (L ++ bnd :: (b + 2) :: bnd :: R) = [b + 2] := by
    rw [hsplit]
    exact ctrlOf_marker hLb (inert_cons (Or.inl hbnL) hR) (by omega) (by omega)
  have hna : ¬ Applies (P ++ fPre2 b ++ fPickProg b)
      (L ++ bnd :: (b + 2) :: bnd :: R) := by
    refine not_applies_append (p := P ++ fPre2 b) (q := fPickProg b)
      (not_applies_of_pinnedAway
        (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre2 hd hlo hhi hP)
          (by omega)) hu) ?_
    exact not_applies_wallKeyed_tail (c := bnd) data_ne_bnd
      (not_mem_of_inert hL (by omega) (by omega))
      (not_mem_of_inert hR (by omega) (by omega)) (by omega) (by omega)
  refine step_seam (r := fDone b) (fetch_at_done hQ) rfl hna ?_
  show rewriteFirst? [b + 2, bnd] [b + 7] (L ++ bnd :: (b + 2) :: bnd :: R) = _
  rw [hsplit, rewriteFirst?_pair_hit [b + 7]
    (not_mem_of_inert hLb (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega)) (by omega)]
  simp

/-- Move 6 (loop).  Carry the duplicate left across the restored prefix.

The carried letter `a` rides in the marker's right-hand slot, so the phase's
word shape is `w ++ (b+3) :: a :: R` rather than the plain `M :: w ++ R` of a
travel phase; `carryLeftProg`'s rules are the only three-letter rules in the
compiler for exactly this reason. -/
theorem fetch_phase_carry3 {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R w : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    (hw : DataWord w) {a : ℕ} (ha : a ∈ ([stick, sep] : List ℕ)) :
    Reaches Q (L ++ (w ++ (b + 3) :: a :: R)) (L ++ (b + 3) :: a :: (w ++ R)) := by
  obtain ⟨hstL, hspL, -⟩ := data_below hd
  have haL : a < lo := by rcases mem_pair ha with rfl | rfl <;> omega
  have hwI : Inert lo hi w := inert_of_dataWord hd hw
  have hsplit : L ++ (w ++ (b + 3) :: a :: R)
      = (L ++ w) ++ (b + 3) :: (a :: R) := by simp
  have hu : ctrlOf lo hi (L ++ (w ++ (b + 3) :: a :: R)) = [b + 3] := by
    rw [hsplit]
    exact ctrlOf_marker (inert_append hL hwI) (inert_cons (Or.inl haL) hR)
      (by omega) (by omega)
  refine reaches_embed_phase (fetch_at_carry3 hQ)
    (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre3 hd hlo hhi hP) (by omega))
    (ctrlOf_carryLeftProg ⟨by omega, by omega⟩ (data_ctrl_free hd)
      (data_ctrl_free hd)) hu ?_
  exact carryLeft_reaches_gen (M := b + 3)
    (ctrl_not_mem_data hd (by omega)) (ctrl_ne_data hd (by omega) a ha) ha
    w L R
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega))
    (not_mem_of_inert hwI (by omega) (by omega)) hw

/-- Move 7 (loop).  Cross the wall between the restored prefix and the
accumulator, re-arming the carry on the far side.

The preceding phase carries the *same* marker `b + 3`, so `PinnedAway` cannot
retire it and the bespoke `not_applies_carryLeftProg` does the work: the
marker's left neighbour is the wall, and the carry gadget only steps over data
letters. -/
theorem fetch_step_cross {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    {a : ℕ} (ha : a ∈ ([stick, sep] : List ℕ)) :
    step Q (L ++ bnd :: (b + 3) :: a :: R)
      = .next (L ++ (b + 4) :: a :: bnd :: R) := by
  obtain ⟨hstL, hspL, hbnL⟩ := data_below hd
  have haL : a < lo := by rcases mem_pair ha with rfl | rfl <;> omega
  have haR : Inert lo hi (a :: R) := inert_cons (Or.inl haL) hR
  have hLb : Inert lo hi (L ++ [bnd]) := inert_append hL (inert_bnd hbnL)
  have hsplit : L ++ bnd :: (b + 3) :: a :: R
      = (L ++ [bnd]) ++ (b + 3) :: (a :: R) := by simp
  have hu : ctrlOf lo hi (L ++ bnd :: (b + 3) :: a :: R) = [b + 3] := by
    rw [hsplit]
    exact ctrlOf_marker hLb haR (by omega) (by omega)
  have hna : ¬ Applies
      (P ++ fPre3 b ++ carryLeftProg (b + 3) [stick, sep] [stick, sep])
      (L ++ bnd :: (b + 3) :: a :: R) := by
    refine not_applies_append (p := P ++ fPre3 b)
      (q := carryLeftProg (b + 3) [stick, sep] [stick, sep])
      (not_applies_of_pinnedAway
        (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre3 hd hlo hhi hP)
          (by omega)) hu) ?_
    exact not_applies_carryLeftProg (c := bnd) data_ne_bnd
      (ctrl_ne_data hd (by omega))
      (not_mem_of_inert hL (by omega) (by omega))
      (not_mem_of_inert haR (by omega) (by omega)) (by omega)
  refine step_embed (fetch_at_cross hQ) hna ?_
  exact wallKeyed_step (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega)) (by omega) (by omega) ha

/-- Move 8 (loop).  Carry the duplicate left across the accumulator. -/
theorem fetch_phase_carry4 {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R w : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    (hw : DataWord w) {a : ℕ} (ha : a ∈ ([stick, sep] : List ℕ)) :
    Reaches Q (L ++ (w ++ (b + 4) :: a :: R)) (L ++ (b + 4) :: a :: (w ++ R)) := by
  obtain ⟨hstL, hspL, -⟩ := data_below hd
  have haL : a < lo := by rcases mem_pair ha with rfl | rfl <;> omega
  have hwI : Inert lo hi w := inert_of_dataWord hd hw
  have hsplit : L ++ (w ++ (b + 4) :: a :: R)
      = (L ++ w) ++ (b + 4) :: (a :: R) := by simp
  have hu : ctrlOf lo hi (L ++ (w ++ (b + 4) :: a :: R)) = [b + 4] := by
    rw [hsplit]
    exact ctrlOf_marker (inert_append hL hwI) (inert_cons (Or.inl haL) hR)
      (by omega) (by omega)
  refine reaches_embed_phase (fetch_at_carry4 hQ)
    (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre5 hd hlo hhi hP) (by omega))
    (ctrlOf_carryLeftProg ⟨by omega, by omega⟩ (data_ctrl_free hd)
      (data_ctrl_free hd)) hu ?_
  exact carryLeft_reaches_gen (M := b + 4)
    (ctrl_not_mem_data hd (by omega)) (ctrl_ne_data hd (by omega) a ha) ha
    w L R
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega))
    (not_mem_of_inert hwI (by omega) (by omega)) hw

/-- Move 9 (loop).  Deposit the carried letter at the end of the copy, restore
the wall, and arm the return walk. -/
theorem fetch_step_drop {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    {a : ℕ} (ha : a ∈ ([stick, sep] : List ℕ)) :
    step Q (L ++ bnd :: (b + 4) :: a :: R)
      = .next (L ++ a :: bnd :: (b + 5) :: R) := by
  obtain ⟨hstL, hspL, hbnL⟩ := data_below hd
  have haL : a < lo := by rcases mem_pair ha with rfl | rfl <;> omega
  have haR : Inert lo hi (a :: R) := inert_cons (Or.inl haL) hR
  have hLb : Inert lo hi (L ++ [bnd]) := inert_append hL (inert_bnd hbnL)
  have hsplit : L ++ bnd :: (b + 4) :: a :: R
      = (L ++ [bnd]) ++ (b + 4) :: (a :: R) := by simp
  have hu : ctrlOf lo hi (L ++ bnd :: (b + 4) :: a :: R) = [b + 4] := by
    rw [hsplit]
    exact ctrlOf_marker hLb haR (by omega) (by omega)
  have hna : ¬ Applies
      (P ++ fPre5 b ++ carryLeftProg (b + 4) [stick, sep] [stick, sep])
      (L ++ bnd :: (b + 4) :: a :: R) := by
    refine not_applies_append (p := P ++ fPre5 b)
      (q := carryLeftProg (b + 4) [stick, sep] [stick, sep])
      (not_applies_of_pinnedAway
        (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre5 hd hlo hhi hP)
          (by omega)) hu) ?_
    exact not_applies_carryLeftProg (c := bnd) data_ne_bnd
      (ctrl_ne_data hd (by omega))
      (not_mem_of_inert hL (by omega) (by omega))
      (not_mem_of_inert haR (by omega) (by omega)) (by omega)
  refine step_embed (fetch_at_drop hQ) hna ?_
  exact wallKeyed_step (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega)) (by omega) (by omega) ha

/-- Move 10 (loop).  Walk the marker back right across the accumulator. -/
theorem fetch_phase_t5 {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R w : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    (hw : DataWord w) :
    Reaches Q (L ++ (b + 5) :: (w ++ R)) (L ++ (w ++ (b + 5) :: R)) := by
  have hwI : Inert lo hi w := inert_of_dataWord hd hw
  have hu : ctrlOf lo hi (L ++ (b + 5) :: (w ++ R)) = [b + 5] :=
    ctrlOf_marker hL (inert_append hwI hR) (by omega) (by omega)
  refine reaches_embed_phase (fetch_at_t5 hQ)
    (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre7 hd hlo hhi hP) (by omega))
    (ctrlOf_travelProg ⟨by omega, by omega⟩ (data_ctrl_free hd)) hu ?_
  exact travel_reaches_gen w L R
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega))
    (not_mem_of_inert hwI (by omega) (by omega)) hw

/-- Move 11 (loop).  The accumulator's right wall stops the walk; step over it
and arm the second return walk. -/
theorem fetch_step_back {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R) :
    step Q (L ++ (b + 5) :: bnd :: R) = .next (L ++ bnd :: (b + 6) :: R) := by
  obtain ⟨-, -, hbnL⟩ := data_below hd
  have hu : ctrlOf lo hi (L ++ (b + 5) :: bnd :: R) = [b + 5] :=
    ctrlOf_marker hL (inert_cons (Or.inl hbnL) hR) (by omega) (by omega)
  have hna : ¬ Applies (P ++ fPre7 b ++ travelProg (b + 5) [stick, sep])
      (L ++ (b + 5) :: bnd :: R) := by
    refine not_applies_append (p := P ++ fPre7 b)
      (q := travelProg (b + 5) [stick, sep])
      (not_applies_of_pinnedAway
        (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre7 hd hlo hhi hP)
          (by omega)) hu) ?_
    exact not_applies_travelProg (c := bnd) data_ne_bnd
      (not_mem_of_inert hL (by omega) (by omega))
      (not_mem_of_inert hR (by omega) (by omega)) (by omega)
  refine step_seam (r := fBack b) (fetch_at_back hQ) rfl hna ?_
  show rewriteFirst? [b + 5, bnd] [bnd, b + 6] (L ++ (b + 5) :: bnd :: R) = _
  rw [rewriteFirst?_pair_hit [bnd, b + 6]
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega)) (by omega)]
  rfl

/-- Move 12 (loop).  Walk the marker right across the restored prefix, which
has just grown by the letter this round copied. -/
theorem fetch_phase_t6 {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R w : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    (hw : DataWord w) :
    Reaches Q (L ++ (b + 6) :: (w ++ R)) (L ++ (w ++ (b + 6) :: R)) := by
  have hwI : Inert lo hi w := inert_of_dataWord hd hw
  have hu : ctrlOf lo hi (L ++ (b + 6) :: (w ++ R)) = [b + 6] :=
    ctrlOf_marker hL (inert_append hwI hR) (by omega) (by omega)
  refine reaches_embed_phase (fetch_at_t6 hQ)
    (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre9 hd hlo hhi hP) (by omega))
    (ctrlOf_travelProg ⟨by omega, by omega⟩ (data_ctrl_free hd)) hu ?_
  exact travel_reaches_gen w L R
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega))
    (not_mem_of_inert hwI (by omega) (by omega)) hw

/-- Move 13 (loop).  Close the round: the wall stops the second return walk and
the marker drops back to `b + 2`, restoring the loop invariant one letter
further along.

This is the compiler's only *backward* jump — every other rule raises its
marker.  It is safe because `step_embed`/`step_seam` constrain only the word
*before* the step, so rules later in the program are irrelevant to the seam;
the fifteen dormancy arguments never mention what comes after. -/
theorem fetch_step_loop {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R) :
    step Q (L ++ (b + 6) :: bnd :: R) = .next (L ++ bnd :: (b + 2) :: R) := by
  obtain ⟨-, -, hbnL⟩ := data_below hd
  have hu : ctrlOf lo hi (L ++ (b + 6) :: bnd :: R) = [b + 6] :=
    ctrlOf_marker hL (inert_cons (Or.inl hbnL) hR) (by omega) (by omega)
  have hna : ¬ Applies (P ++ fPre9 b ++ travelProg (b + 6) [stick, sep])
      (L ++ (b + 6) :: bnd :: R) := by
    refine not_applies_append (p := P ++ fPre9 b)
      (q := travelProg (b + 6) [stick, sep])
      (not_applies_of_pinnedAway
        (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre9 hd hlo hhi hP)
          (by omega)) hu) ?_
    exact not_applies_travelProg (c := bnd) data_ne_bnd
      (not_mem_of_inert hL (by omega) (by omega))
      (not_mem_of_inert hR (by omega) (by omega)) (by omega)
  refine step_seam (r := fLoop b) (fetch_at_loop hQ) rfl hna ?_
  show rewriteFirst? [b + 6, bnd] [bnd, b + 2] (L ++ (b + 6) :: bnd :: R) = _
  rw [rewriteFirst?_pair_hit [bnd, b + 2]
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega)) (by omega)]
  rfl

/-- Move 14 (exit).  Sweep the marker all the way left, across all three
regions and both walls between them — the one phase whose alphabet includes
`bnd`. -/
theorem fetch_phase_t7 {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {L R w : Word ℕ} (hL : Inert lo hi L) (hR : Inert lo hi R)
    (hw : Data3Word w) :
    Reaches Q (L ++ (w ++ (b + 7) :: R)) (L ++ (b + 7) :: (w ++ R)) := by
  have hwI : Inert lo hi w := inert_of_data3Word hd hw
  have hsplit : L ++ (w ++ (b + 7) :: R) = (L ++ w) ++ (b + 7) :: R := by simp
  have hu : ctrlOf lo hi (L ++ (w ++ (b + 7) :: R)) = [b + 7] := by
    rw [hsplit]
    exact ctrlOf_marker (inert_append hL hwI) hR (by omega) (by omega)
  refine reaches_embed_phase (fetch_at_t7 hQ)
    (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre11 hd hlo hhi hP) (by omega))
    (ctrlOf_travelLeftProg ⟨by omega, by omega⟩ (data3_ctrl_free hd)) hu ?_
  exact travelLeft_reaches_gen (ctrl_not_mem_data3 hd (by omega)) w L R
    (not_mem_of_inert hL (by omega) (by omega))
    (not_mem_of_inert hR (by omega) (by omega))
    (not_mem_of_inert hwI (by omega) (by omega)) hw

/-- Move 15 (exit).  Rename the marker and hand the tape on.

The only move that fires at position `0`: the sweep of move 14 has left nothing
to the marker's left, so `L` is forced to be `[]` and the preceding phase is
retired by `not_applies_travelLeftProg_head` rather than by a letter-shape
guard. -/
theorem fetch_step_exit {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {R : Word ℕ} (hR : Inert lo hi R) :
    step Q ((b + 7) :: R) = .next (M' :: R) := by
  have hu : ctrlOf lo hi ((b + 7) :: R) = [b + 7] :=
    ctrlOf_marker (A := []) inert_nil hR (by omega) (by omega)
  have hna : ¬ Applies
      (P ++ fPre11 b ++ travelLeftProg (b + 7) [stick, sep, bnd])
      ((b + 7) :: R) := by
    refine not_applies_append (p := P ++ fPre11 b)
      (q := travelLeftProg (b + 7) [stick, sep, bnd])
      (not_applies_of_pinnedAway
        (pinnedAway_of_lhsMarkedIn (lhsMarkedIn_fPre11 hd hlo hhi hP)
          (by omega)) hu) ?_
    exact not_applies_travelLeftProg_head (ctrl_not_mem_data3 hd (by omega))
      (not_mem_of_inert hR (by omega) (by omega))
  refine step_seam (r := fExit b M') (fetch_at_exit hQ) rfl hna ?_
  show rewriteFirst? [b + 7] [M'] ([] ++ (b + 7) :: R) = _
  rw [rewriteFirst?_single_hit (L := []) [M'] (by simp)
    (not_mem_of_inert hR (by omega) (by omega))]
  rfl

/-! ## The loop invariant and one round

The four regions of the copy loop, in tape order: `C` is the copy built so far,
`A` the accumulator parked in the middle, `Rst` the part of the source already
restored behind the read head, and `V` the part not yet read.  The marker
`b + 2` sits exactly at the `Rst`/`V` boundary, so its position *is* the loop
counter — with no registers and no counters, the tape is the only place to keep
one.

The nine moves of a round were each proved above over *arbitrary* inert
contexts, so `fetch_round` never mentions a rule, a seam or a dormancy
argument.  All that is left is bookkeeping: at each of the nine steps the same
word is re-associated into the `L ++ … ++ R` shape that move expects, and the
`eK*` equations below are exactly those re-associations. -/

/-- The copy loop's invariant word. -/
def loopWord (b : ℕ) (C A Rst V U : Word ℕ) : Word ℕ :=
  C ++ bnd :: (A ++ bnd :: (Rst ++ bnd :: (b + 2) :: (V ++ bnd :: U)))

/-- **One round of the copy loop.**  The first letter of `V` is appended to
both `C` and `Rst`; nothing else changes.  Nine steps, two of which are the
unbounded phases `carryLeftProg (b + 3)` and `travelProg (b + 6)` — the source
prefix is re-walked once per copied letter, which is where the gadget's
quadratic term comes from. -/
theorem fetch_round {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {C A Rst V U : Word ℕ} (hC : DataWord C) (hA : DataWord A)
    (hRst : DataWord Rst) (hV : DataWord V) (hU : Inert lo hi U)
    {a : ℕ} (ha : a ∈ ([stick, sep] : List ℕ)) :
    Reaches Q (loopWord b C A Rst (a :: V) U)
      (loopWord b (C ++ [a]) A (Rst ++ [a]) V U) := by
  obtain ⟨hstL, hspL, hbnL⟩ := data_below hd
  have haL : a < lo := by rcases mem_pair ha with rfl | rfl <;> omega
  -- inertness of every context the nine moves are instantiated at
  have hCI : Inert lo hi C := inert_of_dataWord hd hC
  have hAI : Inert lo hi A := inert_of_dataWord hd hA
  have hRstI : Inert lo hi Rst := inert_of_dataWord hd hRst
  have hVI : Inert lo hi V := inert_of_dataWord hd hV
  have haI : Inert lo hi [a] := inert_cons (Or.inl haL) inert_nil
  have hbI : Inert lo hi [bnd] := inert_bnd hbnL
  have hVU : Inert lo hi (V ++ bnd :: U) :=
    inert_append hVI (inert_cons (Or.inl hbnL) hU)
  have hRa : Inert lo hi (Rst ++ [a]) := inert_append hRstI haI
  have hRaData : DataWord (Rst ++ [a]) :=
    dataWord_append hRst (dataWord_singleton ha)
  have hRaVU : Inert lo hi ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)) :=
    inert_append hRa (inert_cons (Or.inl hbnL) hVU)
  have hL1 : Inert lo hi (C ++ bnd :: (A ++ bnd :: Rst)) :=
    inert_append hCI (inert_cons (Or.inl hbnL)
      (inert_append hAI (inert_cons (Or.inl hbnL) hRstI)))
  have hL2 : Inert lo hi (C ++ bnd :: (A ++ [bnd])) :=
    inert_append hCI (inert_cons (Or.inl hbnL) (inert_append hAI hbI))
  have hL3 : Inert lo hi (C ++ bnd :: A) :=
    inert_append hCI (inert_cons (Or.inl hbnL) hAI)
  have hL4 : Inert lo hi (C ++ [bnd]) := inert_append hCI hbI
  have hL6 : Inert lo hi (C ++ [a, bnd]) :=
    inert_append hCI (inert_cons (Or.inl haL) hbI)
  have hL7 : Inert lo hi ((C ++ [a, bnd]) ++ A) := inert_append hL6 hAI
  have hL8 : Inert lo hi (((C ++ [a, bnd]) ++ A) ++ [bnd]) :=
    inert_append hL7 hbI
  have hL9 : Inert lo hi ((((C ++ [a, bnd]) ++ A) ++ [bnd]) ++ (Rst ++ [a])) :=
    inert_append hL8 hRa
  have hR2 : Inert lo hi (bnd :: (V ++ bnd :: U)) :=
    inert_cons (Or.inl hbnL) hVU
  have hR6 : Inert lo hi (bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))) :=
    inert_cons (Or.inl hbnL) hRaVU
  have hR5 : Inert lo hi (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))) :=
    inert_append hAI hR6
  -- move 1: read the payload letter off the source, duplicating it in place
  have e1a : C ++ bnd :: (A ++ bnd :: (Rst ++ bnd :: (b + 2) :: (a :: (V ++ bnd :: U))))
      = (C ++ bnd :: (A ++ bnd :: Rst)) ++ bnd :: (b + 2) :: a :: (V ++ bnd :: U) := by
    simp
  have e1b : C ++ bnd :: (A ++ bnd :: (Rst ++ a :: (b + 3) :: a :: bnd :: (V ++ bnd :: U)))
      = (C ++ bnd :: (A ++ bnd :: Rst)) ++ a :: (b + 3) :: a :: bnd :: (V ++ bnd :: U) := by
    simp
  have hs1 : step Q
      (C ++ bnd :: (A ++ bnd :: (Rst ++ bnd :: (b + 2) :: (a :: (V ++ bnd :: U)))))
      = .next (C ++ bnd ::
          (A ++ bnd :: (Rst ++ a :: (b + 3) :: a :: bnd :: (V ++ bnd :: U)))) := by
    rw [e1a, e1b]
    exact fetch_step_pick hQ hd hlo hhi hP hL1 hVU ha
  -- move 2: carry the duplicate left across the restored prefix
  have e2a : C ++ bnd :: (A ++ bnd :: (Rst ++ a :: (b + 3) :: a :: bnd :: (V ++ bnd :: U)))
      = (C ++ bnd :: (A ++ [bnd])) ++
        ((Rst ++ [a]) ++ (b + 3) :: a :: (bnd :: (V ++ bnd :: U))) := by simp
  have e2b : C ++ bnd :: (A ++ bnd :: (b + 3) :: a :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = (C ++ bnd :: (A ++ [bnd])) ++
        (b + 3) :: a :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)) := by simp
  have hp2 : Reaches Q
      (C ++ bnd :: (A ++ bnd :: (Rst ++ a :: (b + 3) :: a :: bnd :: (V ++ bnd :: U))))
      (C ++ bnd ::
        (A ++ bnd :: (b + 3) :: a :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) := by
    rw [e2a, e2b]
    exact fetch_phase_carry3 hQ hd hlo hhi hP hL2 hR2 hRaData ha
  -- move 3: cross the wall into the accumulator region
  have e3a : C ++ bnd :: (A ++ bnd :: (b + 3) :: a :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = (C ++ bnd :: A) ++
        bnd :: (b + 3) :: a :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)) := by simp
  have e3b : C ++ bnd :: (A ++ (b + 4) :: a :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = (C ++ bnd :: A) ++
        (b + 4) :: a :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)) := by simp
  have hs3 : step Q
      (C ++ bnd :: (A ++ bnd :: (b + 3) :: a :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))))
      = .next (C ++ bnd ::
          (A ++ (b + 4) :: a :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) := by
    rw [e3a, e3b]
    exact fetch_step_cross hQ hd hlo hhi hP hL3 hRaVU ha
  -- move 4: carry the duplicate left across the accumulator
  have e4a : C ++ bnd :: (A ++ (b + 4) :: a :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = (C ++ [bnd]) ++
        (A ++ (b + 4) :: a :: (bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) := by simp
  have e4b : C ++ bnd :: (b + 4) :: a :: (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = (C ++ [bnd]) ++
        (b + 4) :: a :: (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))) := by simp
  have hp4 : Reaches Q
      (C ++ bnd :: (A ++ (b + 4) :: a :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))))
      (C ++ bnd ::
        (b + 4) :: a :: (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) := by
    rw [e4a, e4b]
    exact fetch_phase_carry4 hQ hd hlo hhi hP hL4 hR6 hA ha
  -- move 5: deposit the letter at the end of the copy and restore the wall
  have hs5 : step Q
      (C ++ bnd :: (b + 4) :: a :: (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))))
      = .next (C ++ a :: bnd ::
          (b + 5) :: (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) :=
    fetch_step_drop hQ hd hlo hhi hP hCI hR5 ha
  -- move 6: walk the marker back right across the accumulator
  have e6a : C ++ a :: bnd :: (b + 5) :: (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = (C ++ [a, bnd]) ++
        (b + 5) :: (A ++ (bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) := by simp
  have e6b : C ++ a :: bnd :: (A ++ (b + 5) :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = (C ++ [a, bnd]) ++
        (A ++ (b + 5) :: (bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) := by simp
  have hp6 : Reaches Q
      (C ++ a :: bnd :: (b + 5) :: (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))))
      (C ++ a :: bnd ::
        (A ++ (b + 5) :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) := by
    rw [e6a, e6b]
    exact fetch_phase_t5 hQ hd hlo hhi hP hL6 hR6 hA
  -- move 7: step over the accumulator's right wall
  have e7a : C ++ a :: bnd :: (A ++ (b + 5) :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = ((C ++ [a, bnd]) ++ A) ++
        (b + 5) :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)) := by simp
  have e7b : C ++ a :: bnd :: (A ++ bnd :: (b + 6) :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = ((C ++ [a, bnd]) ++ A) ++
        bnd :: (b + 6) :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)) := by simp
  have hs7 : step Q
      (C ++ a :: bnd :: (A ++ (b + 5) :: bnd :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))))
      = .next (C ++ a :: bnd ::
          (A ++ bnd :: (b + 6) :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))) := by
    rw [e7a, e7b]
    exact fetch_step_back hQ hd hlo hhi hP hL7 hRaVU
  -- move 8: walk the marker right across the restored prefix, now one longer
  have e8a : C ++ a :: bnd :: (A ++ bnd :: (b + 6) :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U)))
      = (((C ++ [a, bnd]) ++ A) ++ [bnd]) ++
        (b + 6) :: ((Rst ++ [a]) ++ (bnd :: (V ++ bnd :: U))) := by simp
  have e8b : C ++ a :: bnd :: (A ++ bnd :: ((Rst ++ [a]) ++ (b + 6) :: bnd :: (V ++ bnd :: U)))
      = (((C ++ [a, bnd]) ++ A) ++ [bnd]) ++
        ((Rst ++ [a]) ++ (b + 6) :: (bnd :: (V ++ bnd :: U))) := by simp
  have hp8 : Reaches Q
      (C ++ a :: bnd :: (A ++ bnd :: (b + 6) :: ((Rst ++ [a]) ++ bnd :: (V ++ bnd :: U))))
      (C ++ a :: bnd ::
        (A ++ bnd :: ((Rst ++ [a]) ++ (b + 6) :: bnd :: (V ++ bnd :: U)))) := by
    rw [e8a, e8b]
    exact fetch_phase_t6 hQ hd hlo hhi hP hL8 hR2 hRaData
  -- move 9: the wall stops the walk, the marker drops back to `b + 2`
  have e9a : C ++ a :: bnd :: (A ++ bnd :: ((Rst ++ [a]) ++ (b + 6) :: bnd :: (V ++ bnd :: U)))
      = ((((C ++ [a, bnd]) ++ A) ++ [bnd]) ++ (Rst ++ [a])) ++
        (b + 6) :: bnd :: (V ++ bnd :: U) := by simp
  have e9b : C ++ a :: bnd :: (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (b + 2) :: (V ++ bnd :: U)))
      = ((((C ++ [a, bnd]) ++ A) ++ [bnd]) ++ (Rst ++ [a])) ++
        bnd :: (b + 2) :: (V ++ bnd :: U) := by simp
  have hs9 : step Q
      (C ++ a :: bnd :: (A ++ bnd :: ((Rst ++ [a]) ++ (b + 6) :: bnd :: (V ++ bnd :: U))))
      = .next (C ++ a :: bnd ::
          (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (b + 2) :: (V ++ bnd :: U)))) := by
    rw [e9a, e9b]
    exact fetch_step_loop hQ hd hlo hhi hP hL9 hVU
  have hgoal : loopWord b C A Rst (a :: V) U
      = C ++ bnd ::
        (A ++ bnd :: (Rst ++ bnd :: (b + 2) :: (a :: (V ++ bnd :: U)))) := by
    simp [loopWord]
  have hgoal' : loopWord b (C ++ [a]) A (Rst ++ [a]) V U
      = C ++ a :: bnd ::
        (A ++ bnd :: ((Rst ++ [a]) ++ bnd :: (b + 2) :: (V ++ bnd :: U))) := by
    simp [loopWord]
  rw [hgoal, hgoal']
  exact Reaches.head hs1 (hp2.trans (Reaches.head hs3 (hp4.trans
    (Reaches.head hs5 (hp6.trans (Reaches.head hs7
      (hp8.trans (Reaches.single hs9))))))))

/-- **The whole copy loop.**  Iterating `fetch_round` drains `V` into both `C`
and `Rst`, one letter per round.

The induction is on `V` with `C` and `Rst` generalised, because each round
*extends* them; the accumulator `A` and the tail `U` are untouched by every
round and so stay fixed.  Termination is structural — the loop is a `List.rec`,
not a search — which is the whole reason `comp` needs no `rfind`. -/
theorem fetch_loop {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {A U : Word ℕ} (hA : DataWord A) (hU : Inert lo hi U) :
    ∀ V : Word ℕ, DataWord V → ∀ C Rst : Word ℕ, DataWord C → DataWord Rst →
      Reaches Q (loopWord b C A Rst V U)
        (loopWord b (C ++ V) A (Rst ++ V) [] U) := by
  intro V
  induction V with
  | nil =>
      intro _ C Rst _ _
      simp only [List.append_nil]
      exact Reaches.refl _
  | cons a V ih =>
      intro hV C Rst hC hRst
      have ha : a ∈ ([stick, sep] : List ℕ) := hV a (by simp)
      have hV' : DataWord V := fun x hx => hV x (List.mem_cons_of_mem a hx)
      have hround := fetch_round hQ hd hlo hhi hP hC hA hRst hV' hU ha
      have hrest := ih hV' (C ++ [a]) (Rst ++ [a])
        (dataWord_append hC (dataWord_singleton ha))
        (dataWord_append hRst (dataWord_singleton ha))
      have e1 : (C ++ [a]) ++ V = C ++ a :: V := by simp
      have e2 : (Rst ++ [a]) ++ V = Rst ++ a :: V := by simp
      rw [e1, e2] at hrest
      exact hround.trans hrest

/-! ## The gadget, end to end

Entry (three moves) turns the caller's word into the loop invariant with both
`C` and `Rst` empty; `fetch_loop` drains the source; exit (three moves) closes
the last wall, sweeps the marker home across all three regions and renames it.

Everything is stated over an arbitrary inert tail `U` and an arbitrary
*embedding* `Q = P ++ fetchProg b M' ++ S`, so the caller never has to know
that the gadget exists — it sees a single `Reaches` between two words. -/

/-- **The fetch gadget.**  From `b :: A ++ bnd :: V ++ bnd :: U` the program
reaches `M' :: V ++ bnd :: A ++ bnd :: V ++ bnd :: U`: a fresh copy of the
second region is pushed onto the front, and everything that was already there
is left exactly as it was.

`V` is copied, not moved, which is what makes the gadget usable for the `comp`
case: the argument vector must survive to be handed to the next callee. -/
theorem fetch_reaches {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    {A V U : Word ℕ} (hA : DataWord A) (hV : DataWord V) (hU : Inert lo hi U) :
    Reaches Q (b :: (A ++ bnd :: (V ++ bnd :: U)))
      (M' :: (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: U)))) := by
  obtain ⟨-, -, hbnL⟩ := data_below hd
  have hAI : Inert lo hi A := inert_of_dataWord hd hA
  have hVI : Inert lo hi V := inert_of_dataWord hd hV
  have hVU : Inert lo hi (V ++ bnd :: U) :=
    inert_append hVI (inert_cons (Or.inl hbnL) hU)
  have hR0 : Inert lo hi (A ++ bnd :: (V ++ bnd :: U)) :=
    inert_append hAI (inert_cons (Or.inl hbnL) hVU)
  have hout : Inert lo hi (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: U))) :=
    inert_append hVI (inert_cons (Or.inl hbnL) hR0)
  have hLdone : Inert lo hi (V ++ bnd :: (A ++ bnd :: V)) :=
    inert_append hVI (inert_cons (Or.inl hbnL)
      (inert_append hAI (inert_cons (Or.inl hbnL) hVI)))
  -- entry move 1: plant the left wall and arm the walk
  have hs1 : step Q (b :: (A ++ bnd :: (V ++ bnd :: U)))
      = .next (bnd :: (b + 1) :: (A ++ bnd :: (V ++ bnd :: U))) :=
    fetch_step_enter (L := []) (R := A ++ bnd :: (V ++ bnd :: U))
      hQ hd hlo hhi hP inert_nil hR0
  -- entry move 2: walk right to the far end of the accumulator
  have hp2 : Reaches Q (bnd :: (b + 1) :: (A ++ bnd :: (V ++ bnd :: U)))
      (bnd :: (A ++ (b + 1) :: bnd :: (V ++ bnd :: U))) :=
    fetch_phase_t1 (L := [bnd]) (R := bnd :: (V ++ bnd :: U)) (w := A)
      hQ hd hlo hhi hP (inert_bnd hbnL) (inert_cons (Or.inl hbnL) hVU) hA
  -- entry move 3: split the wall in two, opening the empty `Rst` region
  have hs3 : step Q (bnd :: (A ++ (b + 1) :: bnd :: (V ++ bnd :: U)))
      = .next (bnd :: (A ++ bnd :: bnd :: (b + 2) :: (V ++ bnd :: U))) :=
    fetch_step_split (L := bnd :: A) (R := V ++ bnd :: U)
      hQ hd hlo hhi hP (inert_cons (Or.inl hbnL) hAI) hVU
  -- the loop: drain `V` into both `C` and `Rst`
  have hloop := fetch_loop hQ hd hlo hhi hP hA hU V hV [] [] dataWord_nil
    dataWord_nil
  have el1 : loopWord b [] A [] V U
      = bnd :: (A ++ bnd :: bnd :: (b + 2) :: (V ++ bnd :: U)) := by
    simp [loopWord]
  have el2 : loopWord b ([] ++ V) A ([] ++ V) [] U
      = V ++ bnd :: (A ++ bnd :: (V ++ bnd :: (b + 2) :: bnd :: U)) := by
    simp [loopWord]
  rw [el1, el2] at hloop
  -- exit move 1: the source is exhausted, so the marker meets the closing wall
  have e5a : V ++ bnd :: (A ++ bnd :: (V ++ bnd :: (b + 2) :: bnd :: U))
      = (V ++ bnd :: (A ++ bnd :: V)) ++ bnd :: (b + 2) :: bnd :: U := by simp
  have e5b : V ++ bnd :: (A ++ bnd :: (V ++ bnd :: (b + 7) :: U))
      = (V ++ bnd :: (A ++ bnd :: V)) ++ bnd :: (b + 7) :: U := by simp
  have hs5 : step Q (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: (b + 2) :: bnd :: U)))
      = .next (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: (b + 7) :: U))) := by
    rw [e5a, e5b]
    exact fetch_step_done hQ hd hlo hhi hP hLdone hU
  -- exit move 2: sweep the marker home across all three regions and both walls
  have hsweep : Data3Word (V ++ bnd :: (A ++ bnd :: (V ++ [bnd]))) :=
    data3Word_append (data3Word_of_dataWord hV)
      (data3Word_cons (by simp)
        (data3Word_append (data3Word_of_dataWord hA)
          (data3Word_cons (by simp)
            (data3Word_append (data3Word_of_dataWord hV) data3Word_bnd))))
  have e6a : V ++ bnd :: (A ++ bnd :: (V ++ bnd :: (b + 7) :: U))
      = (V ++ bnd :: (A ++ bnd :: (V ++ [bnd]))) ++ (b + 7) :: U := by simp
  have e6b : (b + 7) :: (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: U)))
      = (b + 7) :: ((V ++ bnd :: (A ++ bnd :: (V ++ [bnd]))) ++ U) := by simp
  have hp6 : Reaches Q (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: (b + 7) :: U)))
      ((b + 7) :: (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: U)))) := by
    rw [e6a, e6b]
    exact fetch_phase_t7 (L := []) (R := U)
      (w := V ++ bnd :: (A ++ bnd :: (V ++ [bnd])))
      hQ hd hlo hhi hP inert_nil hU hsweep
  -- exit move 3: rename the marker and hand the tape on
  have hs7 : step Q ((b + 7) :: (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: U))))
      = .next (M' :: (V ++ bnd :: (A ++ bnd :: (V ++ bnd :: U)))) :=
    fetch_step_exit hQ hd hlo hhi hP hout
  exact Reaches.head hs1 (hp2.trans (Reaches.head hs3
    (hloop.trans (Reaches.head hs5 (hp6.trans (Reaches.single hs7))))))

/-- `fetch_reaches` at the encodings the compiler actually uses. -/
theorem fetch_reaches_enc {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ fetchProg b M' ++ S) (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hP : LhsMarkedIn lo hi lo b P)
    (acc v : List ℕ) {U : Word ℕ} (hU : Inert lo hi U) :
    Reaches Q
      (b :: (encList stick sep acc ++ bnd :: (encList stick sep v ++ bnd :: U)))
      (M' :: (encList stick sep v ++ bnd :: (encList stick sep acc ++ bnd ::
        (encList stick sep v ++ bnd :: U)))) :=
  fetch_reaches hQ hd hlo hhi hP (dataWord_encList acc) (dataWord_encList v) hU

/-! ## The five disciplines

`fetch_reaches` says what the gadget *does*; the five predicates below say what
it *is*, and they are what a caller needs in order to embed it.  `NonTerminal`
keeps the block from halting the whole algorithm mid-stage, `LettersIn` bounds
its alphabet to the three data letters plus its own eight markers, `SoloProg`
says every rule reads and writes exactly one control letter, `DoneFree` says a
designated outside marker never appears on a left-hand side, and
`LhsMarkedIn lo hi b (b + 8)` pins every rule to the block's own window — which
is what makes the gadget dormant inside any *other* block's word.

Each is proved by mirroring `fetchProg`'s own left-nested shape: six `_append`
steps over the seven chunks of the prefix chain, bottoming out at the `::`-headed
`fPre2`.  Nothing here inspects a rule individually except the seven singleton
rules, which have no primitive combinator to hide behind. -/

/-- Control reading of three letters whose *last* is the marker: the shape of
`fSplit`'s right-hand side `[bnd, bnd, b + 2]` and of `fDropProg`'s
`[a, bnd, b + 5]`. -/
theorem ctrlOf_triple_last {lo hi M x y : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hx : ¬ (lo ≤ x ∧ x < hi)) (hy : ¬ (lo ≤ y ∧ y < hi)) :
    ctrlOf lo hi [x, y, M] = [M] := by
  rw [ctrlOf_cons, if_neg hx, ctrlOf_pair_right hM hy]

/-- Control reading of four letters whose *second* is the marker: the shape of
`fPickProg`'s right-hand side `[a, b + 3, a, bnd]`. -/
theorem ctrlOf_quad_second {lo hi M x y z : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hx : ¬ (lo ≤ x ∧ x < hi)) (hy : ¬ (lo ≤ y ∧ y < hi))
    (hz : ¬ (lo ≤ z ∧ z < hi)) :
    ctrlOf lo hi [x, M, y, z] = [M] := by
  rw [ctrlOf_cons, if_neg hx, ctrlOf_cons, if_pos hM, ctrlOf_cons, if_neg hy,
    ctrlOf_singleton_not hz]

/-- No rule of the fetch block is terminal: the block always hands control on,
either round the loop or out through `fExit`. -/
theorem nonTerminal_fetchProg (b M' : ℕ) : NonTerminal (fetchProg b M') := by
  rw [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2]
  exact nonTerminal_append
    (nonTerminal_append
      (nonTerminal_append
        (nonTerminal_append
          (nonTerminal_append
            (nonTerminal_append
              (nonTerminal_cons rfl
                (nonTerminal_append nonTerminal_travelProg
                  (nonTerminal_cons rfl nonTerminal_nil)))
              (nonTerminal_append nonTerminal_wallKeyed
                (nonTerminal_cons rfl nonTerminal_nil)))
            (nonTerminal_append nonTerminal_carryLeftProg
              nonTerminal_wallKeyed))
          (nonTerminal_append nonTerminal_carryLeftProg nonTerminal_wallKeyed))
        (nonTerminal_append nonTerminal_travelProg
          (nonTerminal_cons rfl nonTerminal_nil)))
      (nonTerminal_append nonTerminal_travelProg
        (nonTerminal_cons rfl nonTerminal_nil)))
    (nonTerminal_append nonTerminal_travelLeftProg
      (nonTerminal_cons rfl nonTerminal_nil))

/-- Every rule of the fetch block is keyed on a marker in `[b, b + 8)`.  This is
the tight form; the seven `lhsMarkedIn_fPreK` above are the partial sums that
the move lemmas need, stated over the wider window `[lo, b + k)` so they can
absorb an arbitrary pinned prefix `P`. -/
theorem lhsMarkedIn_fetchProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo)
    (hlo : lo ≤ b) (hhi : b + 8 ≤ hi) :
    LhsMarkedIn lo hi b (b + 8) (fetchProg b M') := by
  rw [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2]
  exact lhsMarkedIn_append
    (lhsMarkedIn_append
      (lhsMarkedIn_append
        (lhsMarkedIn_append
          (lhsMarkedIn_append
            (lhsMarkedIn_append
              (lhsMarkedIn_cons
                ⟨b, by simp [fEnter], ⟨by omega, by omega⟩, by omega⟩
                (lhsMarkedIn_append
                  (lhsMarkedIn_travel ⟨by omega, by omega⟩
                    ⟨by omega, by omega⟩ (data_ctrl_free hd))
                  (lhsMarkedIn_cons
                    ⟨b + 1, by simp [fSplit], ⟨by omega, by omega⟩, by omega⟩
                    lhsMarkedIn_nil)))
              (lhsMarkedIn_append
                (lhsMarkedIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩
                  ⟨by omega, by omega⟩)
                (lhsMarkedIn_cons
                  ⟨b + 2, by simp [fDone], ⟨by omega, by omega⟩, by omega⟩
                  lhsMarkedIn_nil)))
            (lhsMarkedIn_append
              (lhsMarkedIn_carryLeft ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
                (data_ctrl_free hd) (data_ctrl_free hd))
              (lhsMarkedIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩
                ⟨by omega, by omega⟩)))
          (lhsMarkedIn_append
            (lhsMarkedIn_carryLeft ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
              (data_ctrl_free hd) (data_ctrl_free hd))
            (lhsMarkedIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩
              ⟨by omega, by omega⟩)))
        (lhsMarkedIn_append
          (lhsMarkedIn_travel ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (data_ctrl_free hd))
          (lhsMarkedIn_cons
            ⟨b + 5, by simp [fBack], ⟨by omega, by omega⟩, by omega⟩
            lhsMarkedIn_nil)))
      (lhsMarkedIn_append
        (lhsMarkedIn_travel ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (data_ctrl_free hd))
        (lhsMarkedIn_cons
          ⟨b + 6, by simp [fLoop], ⟨by omega, by omega⟩, by omega⟩
          lhsMarkedIn_nil)))
    (lhsMarkedIn_append
      (lhsMarkedIn_travelLeft ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (data3_ctrl_free hd))
      (lhsMarkedIn_cons
        ⟨b + 7, by simp [fExit], ⟨by omega, by omega⟩, by omega⟩
        lhsMarkedIn_nil))

/-- The fetch block writes only the three data letters and its own eight
markers — except for the single exit letter `M'`, which is whatever the caller
asked the block to hand control to and so is constrained by hypothesis. -/
theorem lettersIn_fetchProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) (hM' : M' < dataBound ∨ (lo ≤ M' ∧ M' < hi)) :
    LettersIn lo hi (fetchProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hTd : ∀ x ∈ ([stick, sep] : List ℕ), x < dataBound := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hT3d : ∀ x ∈ ([stick, sep, bnd] : List ℕ), x < dataBound := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hbd : bnd < dataBound := by omega
  -- the six singleton rules, both sides at once
  have eEnter : (∀ x ∈ (fEnter b).lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
      (∀ x ∈ (fEnter b).rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) := by
    constructor <;> intro x hx <;> simp [fEnter] at hx <;> omega
  have eSplit : (∀ x ∈ (fSplit b).lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
      (∀ x ∈ (fSplit b).rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) := by
    constructor <;> intro x hx <;> simp [fSplit] at hx <;> omega
  have eDone : (∀ x ∈ (fDone b).lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
      (∀ x ∈ (fDone b).rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) := by
    constructor <;> intro x hx <;> simp [fDone] at hx <;> omega
  have eBack : (∀ x ∈ (fBack b).lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
      (∀ x ∈ (fBack b).rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) := by
    constructor <;> intro x hx <;> simp [fBack] at hx <;> omega
  have eLoop : (∀ x ∈ (fLoop b).lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
      (∀ x ∈ (fLoop b).rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) := by
    constructor <;> intro x hx <;> simp [fLoop] at hx <;> omega
  have eExit : (∀ x ∈ (fExit b M').lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
      (∀ x ∈ (fExit b M').rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) := by
    refine ⟨?_, ?_⟩ <;> intro x hx <;> simp [fExit] at hx
    · omega
    · rw [hx]; exact hM'
  -- the three wall-keyed families' right-hand sides
  have hfPick : ∀ x ∈ ([stick, sep] : List ℕ),
      ∀ z ∈ [x, b + 3, x, bnd], z < dataBound ∨ (lo ≤ z ∧ z < hi) := by
    intro x hx z hz
    have hxd := hTd x hx
    simp at hz
    omega
  have hfCross : ∀ x ∈ ([stick, sep] : List ℕ),
      ∀ z ∈ [b + 4, x, bnd], z < dataBound ∨ (lo ≤ z ∧ z < hi) := by
    intro x hx z hz
    have hxd := hTd x hx
    simp at hz
    omega
  have hfDrop : ∀ x ∈ ([stick, sep] : List ℕ),
      ∀ z ∈ [x, bnd, b + 5], z < dataBound ∨ (lo ≤ z ∧ z < hi) := by
    intro x hx z hz
    have hxd := hTd x hx
    simp at hz
    omega
  rw [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2]
  exact lettersIn_append
    (lettersIn_append
      (lettersIn_append
        (lettersIn_append
          (lettersIn_append
            (lettersIn_append
              (lettersIn_cons eEnter
                (lettersIn_append
                  (lettersIn_travelProg ⟨by omega, by omega⟩ hTd)
                  (lettersIn_cons eSplit lettersIn_nil)))
              (lettersIn_append
                (lettersIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩ hbd hTd
                  hfPick)
                (lettersIn_cons eDone lettersIn_nil)))
            (lettersIn_append
              (lettersIn_carryLeftProg ⟨by omega, by omega⟩ hTd hTd)
              (lettersIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩ hbd hTd
                hfCross)))
          (lettersIn_append
            (lettersIn_carryLeftProg ⟨by omega, by omega⟩ hTd hTd)
            (lettersIn_wallKeyed (W := bnd) ⟨by omega, by omega⟩ hbd hTd
              hfDrop)))
        (lettersIn_append (lettersIn_travelProg ⟨by omega, by omega⟩ hTd)
          (lettersIn_cons eBack lettersIn_nil)))
      (lettersIn_append (lettersIn_travelProg ⟨by omega, by omega⟩ hTd)
        (lettersIn_cons eLoop lettersIn_nil)))
    (lettersIn_append (lettersIn_travelLeftProg ⟨by omega, by omega⟩ hT3d)
      (lettersIn_cons eExit lettersIn_nil))

/-- A marker `d` that lies outside the block's window never appears on a
left-hand side of the block, so the block stays dormant while `d` is the live
marker.  This is the discipline that lets a *caller's* `done` marker survive a
pass over the fetch block. -/
theorem doneFree_fetchProg {d b M' : ℕ} (hdd : dataBound ≤ d)
    (hdb : d < b ∨ b + 8 ≤ d) : DoneFree d (fetchProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hdd3 : (3 : ℕ) ≤ d := hdd
  have hdD : ∀ x ∈ ([stick, sep] : List ℕ), d ≠ x := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hdD3 : ∀ x ∈ ([stick, sep, bnd] : List ℕ), d ≠ x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hdbnd : d ≠ bnd := by omega
  have eEnter : d ∉ (fEnter b).lhs := by
    intro hx; simp [fEnter] at hx; omega
  have eSplit : d ∉ (fSplit b).lhs := by
    intro hx; simp [fSplit] at hx; omega
  have eDone : d ∉ (fDone b).lhs := by
    intro hx; simp [fDone] at hx; omega
  have eBack : d ∉ (fBack b).lhs := by
    intro hx; simp [fBack] at hx; omega
  have eLoop : d ∉ (fLoop b).lhs := by
    intro hx; simp [fLoop] at hx; omega
  have eExit : d ∉ (fExit b M').lhs := by
    intro hx; simp [fExit] at hx; omega
  rw [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2]
  exact doneFree_append
    (doneFree_append
      (doneFree_append
        (doneFree_append
          (doneFree_append
            (doneFree_append
              (doneFree_cons eEnter
                (doneFree_append (doneFree_travelProg (by omega) hdD)
                  (doneFree_cons eSplit doneFree_nil)))
              (doneFree_append
                (doneFree_wallKeyed (W := bnd) hdbnd (by omega) hdD)
                (doneFree_cons eDone doneFree_nil)))
            (doneFree_append (doneFree_carryLeftProg (by omega) hdD hdD)
              (doneFree_wallKeyed (W := bnd) hdbnd (by omega) hdD)))
          (doneFree_append (doneFree_carryLeftProg (by omega) hdD hdD)
            (doneFree_wallKeyed (W := bnd) hdbnd (by omega) hdD)))
        (doneFree_append (doneFree_travelProg (by omega) hdD)
          (doneFree_cons eBack doneFree_nil)))
      (doneFree_append (doneFree_travelProg (by omega) hdD)
        (doneFree_cons eLoop doneFree_nil)))
    (doneFree_append (doneFree_travelLeftProg (by omega) hdD3)
      (doneFree_cons eExit doneFree_nil))

/-- Exactly one control letter is read and at most one is written by every rule
of the fetch block: the marker is a single token that moves, never a pair that
could race.  This is the invariant that `solo_reaches` needs in order to say
the block has a well-defined "current marker" at every step. -/
theorem soloProg_fetchProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 8 ≤ hi) : SoloProg lo hi (fetchProg b M') := by
  obtain ⟨-, -, hbnL⟩ := data_below hd
  have hbndc : ¬ (lo ≤ bnd ∧ bnd < hi) := by omega
  have hDc : ∀ x ∈ ([stick, sep] : List ℕ), ¬ (lo ≤ x ∧ x < hi) :=
    data_ctrl_free hd
  have hD3c : ∀ x ∈ ([stick, sep, bnd] : List ℕ), ¬ (lo ≤ x ∧ x < hi) :=
    data3_ctrl_free hd
  have hb : lo ≤ b ∧ b < hi := ⟨by omega, by omega⟩
  have hb1 : lo ≤ b + 1 ∧ b + 1 < hi := ⟨by omega, by omega⟩
  have hb2 : lo ≤ b + 2 ∧ b + 2 < hi := ⟨by omega, by omega⟩
  have hb3 : lo ≤ b + 3 ∧ b + 3 < hi := ⟨by omega, by omega⟩
  have hb4 : lo ≤ b + 4 ∧ b + 4 < hi := ⟨by omega, by omega⟩
  have hb5 : lo ≤ b + 5 ∧ b + 5 < hi := ⟨by omega, by omega⟩
  have hb6 : lo ≤ b + 6 ∧ b + 6 < hi := ⟨by omega, by omega⟩
  have hb7 : lo ≤ b + 7 ∧ b + 7 < hi := ⟨by omega, by omega⟩
  -- the six singleton rules
  have eEnter : (ctrlOf lo hi (fEnter b).lhs).length = 1 ∧
      (ctrlOf lo hi (fEnter b).rhs).length ≤ 1 := by
    constructor
    · show (ctrlOf lo hi [b]).length = 1
      rw [ctrlOf_singleton_mem hb]; rfl
    · show (ctrlOf lo hi [bnd, b + 1]).length ≤ 1
      rw [ctrlOf_pair_right hb1 hbndc]; simp
  have eSplit : (ctrlOf lo hi (fSplit b).lhs).length = 1 ∧
      (ctrlOf lo hi (fSplit b).rhs).length ≤ 1 := by
    constructor
    · show (ctrlOf lo hi [b + 1, bnd]).length = 1
      rw [ctrlOf_pair_left hb1 hbndc]; rfl
    · show (ctrlOf lo hi [bnd, bnd, b + 2]).length ≤ 1
      rw [ctrlOf_triple_last hb2 hbndc hbndc]; simp
  have eDone : (ctrlOf lo hi (fDone b).lhs).length = 1 ∧
      (ctrlOf lo hi (fDone b).rhs).length ≤ 1 := by
    constructor
    · show (ctrlOf lo hi [b + 2, bnd]).length = 1
      rw [ctrlOf_pair_left hb2 hbndc]; rfl
    · show (ctrlOf lo hi [b + 7]).length ≤ 1
      rw [ctrlOf_singleton_mem hb7]; simp
  have eBack : (ctrlOf lo hi (fBack b).lhs).length = 1 ∧
      (ctrlOf lo hi (fBack b).rhs).length ≤ 1 := by
    constructor
    · show (ctrlOf lo hi [b + 5, bnd]).length = 1
      rw [ctrlOf_pair_left hb5 hbndc]; rfl
    · show (ctrlOf lo hi [bnd, b + 6]).length ≤ 1
      rw [ctrlOf_pair_right hb6 hbndc]; simp
  have eLoop : (ctrlOf lo hi (fLoop b).lhs).length = 1 ∧
      (ctrlOf lo hi (fLoop b).rhs).length ≤ 1 := by
    constructor
    · show (ctrlOf lo hi [b + 6, bnd]).length = 1
      rw [ctrlOf_pair_left hb6 hbndc]; rfl
    · show (ctrlOf lo hi [bnd, b + 2]).length ≤ 1
      rw [ctrlOf_pair_right hb2 hbndc]; simp
  have eExit : (ctrlOf lo hi (fExit b M').lhs).length = 1 ∧
      (ctrlOf lo hi (fExit b M').rhs).length ≤ 1 := by
    constructor
    · show (ctrlOf lo hi [b + 7]).length = 1
      rw [ctrlOf_singleton_mem hb7]; rfl
    · show (ctrlOf lo hi [M']).length ≤ 1
      by_cases h : lo ≤ M' ∧ M' < hi
      · rw [ctrlOf_singleton_mem h]; simp
      · rw [ctrlOf_singleton_not h]; simp
  -- the three wall-keyed families' right-hand sides
  have hfPick : ∀ x ∈ ([stick, sep] : List ℕ),
      (ctrlOf lo hi [x, b + 3, x, bnd]).length ≤ 1 := by
    intro x hx
    rw [ctrlOf_quad_second hb3 (hDc x hx) (hDc x hx) hbndc]; simp
  have hfCross : ∀ x ∈ ([stick, sep] : List ℕ),
      (ctrlOf lo hi [b + 4, x, bnd]).length ≤ 1 := by
    intro x hx
    rw [ctrlOf_triple_head hb4 (hDc x hx) hbndc]; simp
  have hfDrop : ∀ x ∈ ([stick, sep] : List ℕ),
      (ctrlOf lo hi [x, bnd, b + 5]).length ≤ 1 := by
    intro x hx
    rw [ctrlOf_triple_last hb5 (hDc x hx) hbndc]; simp
  rw [fetchProg, fPre11, fPre9, fPre7, fPre5, fPre3, fPre2]
  exact soloProg_append
    (soloProg_append
      (soloProg_append
        (soloProg_append
          (soloProg_append
            (soloProg_append
              (soloProg_cons eEnter
                (soloProg_append
                  (soloProg_of_ctrl (ctrlOf_travelProg hb1 hDc))
                  (soloProg_cons eSplit soloProg_nil)))
              (soloProg_append
                (soloProg_wallKeyed (W := bnd) hb2 hbndc hDc hfPick)
                (soloProg_cons eDone soloProg_nil)))
            (soloProg_append
              (soloProg_of_ctrl (ctrlOf_carryLeftProg hb3 hDc hDc))
              (soloProg_wallKeyed (W := bnd) hb3 hbndc hDc hfCross)))
          (soloProg_append
            (soloProg_of_ctrl (ctrlOf_carryLeftProg hb4 hDc hDc))
            (soloProg_wallKeyed (W := bnd) hb4 hbndc hDc hfDrop)))
        (soloProg_append (soloProg_of_ctrl (ctrlOf_travelProg hb5 hDc))
          (soloProg_cons eBack soloProg_nil)))
      (soloProg_append (soloProg_of_ctrl (ctrlOf_travelProg hb6 hDc))
        (soloProg_cons eLoop soloProg_nil)))
    (soloProg_append (soloProg_of_ctrl (ctrlOf_travelLeftProg hb7 hD3c))
      (soloProg_cons eExit soloProg_nil))

/-! ## Audit: the fetch gadget on the real machine

`fetch_reaches` is a statement about `Reaches`.  The examples below instead
*execute* the literal twenty-nine-rule list with `run`, so they check the hand
trace against `step`'s actual discipline — first applicable rule in program
order, leftmost occurrence — without going through the theorem.  `fetchProg` is
`NonTerminal`, so `run` returns the word at which nothing applies; when the exit
marker lies outside the gadget's own control window `[b, b + 8)` that word is
exactly the claimed target.

`scripts/fetch_smoke.py` re-runs these checks against an independent
implementation of the semantics: 648 round configurations with exact step
counts, 27216 full-run configurations over 1364904 rewriting steps, and 24192
embeddings in an adversarial dormant prefix and suffix.

### `fetch` at base 4, exit marker 3 -/

example :
    run 52 (fetchProg 4 3)
        (4 :: (encList stick sep [2, 0] ++
          bnd :: (encList stick sep [1] ++ bnd :: [2, 9])))
      = some (3 :: (encList stick sep [1] ++
          bnd :: (encList stick sep [2, 0] ++
            bnd :: (encList stick sep [1] ++ bnd :: [2, 9])))) := rfl

/-- Fifty-one rewrites and one halting step, so fifty-two units of fuel suffice
and fifty-one do not.  This pins the trace length, not just its endpoint. -/
example : run 52 (fetchProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 2, 9]
    = some [3, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 2, 9] := rfl

example : run 51 (fetchProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 2, 9] = none := rfl

/-- The source region really is *restored*, not consumed… -/
example : run 52 (fetchProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 2, 9]
    ≠ some [3, 0, 1, 2, 0, 0, 1, 1, 2, 2, 9] := by decide

/-- …something really did change… -/
example : run 52 (fetchProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 2, 9]
    ≠ some [3, 0, 0, 1, 1, 2, 0, 1, 2, 2, 9] := by decide

/-- …and the fresh copy is delivered at the *front*, behind the exit marker,
not appended at the far end. -/
example : run 52 (fetchProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 2, 9]
    ≠ some [3, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 2, 9] := by decide

/-! ### The published cost, at the same numerals

With `k = (encList stick sep acc).length` and `m = (encList stick sep v).length`
the gadget takes `2k + 7 + 8m + m² + 2mk` rewrites: two sweeps of the
accumulator on the way in and out, seven fixed moves, and per copied letter one
round costing `8 + 2k` plus the `Rst`/`V` re-walk that grows with the round
index — which is where the `m²` comes from.  Each pair below reads off `k` and
`m` from the encoding and then checks the formula against the fuel figure
measured above, remembering that `run` spends one extra unit on the halting
step. -/

example : (encList stick sep [2, 0]).length = 4 := rfl
example : (encList stick sep [1]).length = 2 := rfl
example : 2 * 4 + 7 + 8 * 2 + 2 * 2 + 2 * 2 * 4 = 51 := rfl

/-! ### Degenerate regions

Both regions empty, then an empty source with a nonempty accumulator, then an
empty accumulator with a nonempty source.  The last is the interesting one: it
is the only case in which the copy loop runs with `A = []`, so the two
accumulator crossings degenerate and the `2mk` term vanishes. -/

example : run 8 (fetchProg 4 3) [4, 2, 2] = some [3, 2, 2, 2] := rfl
example : run 7 (fetchProg 4 3) [4, 2, 2] = none := rfl
example : 2 * 0 + 7 + 8 * 0 + 0 * 0 + 2 * 0 * 0 = 7 := rfl

example : run 12 (fetchProg 4 3) [4, 0, 1, 2, 2, 9] = some [3, 2, 0, 1, 2, 2, 9] := rfl
example : run 11 (fetchProg 4 3) [4, 0, 1, 2, 2, 9] = none := rfl
example : 2 * 2 + 7 + 8 * 0 + 0 * 0 + 2 * 0 * 2 = 11 := rfl

example : run 28 (fetchProg 4 3) [4, 2, 0, 1, 2] = some [3, 0, 1, 2, 2, 0, 1, 2] := rfl
example : run 27 (fetchProg 4 3) [4, 2, 0, 1, 2] = none := rfl
example : 2 * 0 + 7 + 8 * 2 + 2 * 2 + 2 * 2 * 0 = 27 := rfl

/-! ### A different base, and a source of length three -/

example :
    run 49 (fetchProg 6 3)
        (6 :: (encList stick sep [0] ++
          bnd :: (encList stick sep [2] ++ bnd :: [2, 0, 11])))
      = some (3 :: (encList stick sep [2] ++
          bnd :: (encList stick sep [0] ++
            bnd :: (encList stick sep [2] ++ bnd :: [2, 0, 11])))) := rfl

example : run 48 (fetchProg 6 3) [6, 1, 2, 0, 0, 1, 2, 2, 0, 11] = none := rfl
example : 2 * 1 + 7 + 8 * 3 + 3 * 3 + 2 * 3 * 1 = 48 := rfl

/-! ### `fetch` embedded as `Q = P ++ fetchProg b M' ++ S`

`lo = 3`, `hi = 13`, `b = 5`.  `P` is pinned on the control letter `4`, which
lies in `[lo, b)` exactly as `fetch_reaches` demands and never appears on the
tape; `S` is pinned on `14`, which never appears either.  The suffix ends in
`13`, which is outside `[lo, hi)` and so is `Inert` — the hypothesis the
dormancy argument actually consumes. -/

example : LhsMarkedIn 3 13 3 5 [(⟨[4, 0], [4], false⟩ : Rule ℕ)] := by decide

example :
    run 52
        ([(⟨[4, 0], [4], false⟩ : Rule ℕ)] ++ fetchProg 5 3 ++
          [(⟨[14], [0], false⟩ : Rule ℕ)])
        (5 :: (encList stick sep [2, 0] ++
          bnd :: (encList stick sep [1] ++ bnd :: [2, 13])))
      = some (3 :: (encList stick sep [1] ++
          bnd :: (encList stick sep [2, 0] ++
            bnd :: (encList stick sep [1] ++ bnd :: [2, 13])))) := rfl

/-! ### The exit marker has to leave the gadget's own window

`fetch_reaches` puts no condition on `M'`, and none is needed: it is a
`Reaches` statement, and reaching a word says nothing about what happens after.
The `run`-based audits above are stronger — they demand the target be *quiescent*
— and for that `M'` must avoid `[b, b + 8)`, because the target word begins with
`M'` followed by a data letter, which is precisely the shape `fEnter`,
`travelProg (b + 1)`, `fSplit`, `travelProg (b + 6)`, `fLoop` and
`travelLeftProg (b + 7)` are keyed on.  `scripts/fetch_smoke.py` finds the
re-arming offsets to be exactly `M' - b ∈ {0, 1, 2, 5, 6, 7}`.

The pair below is the offset-`0` case at numerals: with `M' = 3` the target is
quiescent, and with `M' = b = 4` the very same word re-enters through `fEnter`. -/

example : step (fetchProg 4 3) [3, 0, 1, 2, 2, 0, 1, 2]
    = .halt [3, 0, 1, 2, 2, 0, 1, 2] := rfl

example : step (fetchProg 4 4) [4, 0, 1, 2, 2, 0, 1, 2]
    = .next [2, 5, 0, 1, 2, 2, 0, 1, 2] := rfl

/-- So the run that settles in twenty-eight units of fuel at `M' = 3` has still
not settled at `M' = 4` after sixty — it is copying the copy. -/
example : run 60 (fetchProg 4 3) [4, 2, 0, 1, 2]
    = some [3, 0, 1, 2, 2, 0, 1, 2] := rfl

example : run 60 (fetchProg 4 4) [4, 2, 0, 1, 2] = none := rfl

/-! ### The theorems themselves, at numerals

`lo = 3`, `hi = 12`, `b = 4`, `M' = 3`, and a prefix keyed on `3` — so the exit
marker lands inside `[lo, b)`, the window `hP` lets the prefix be keyed on.  As
with `join` and `drop` this is deliberate: the prefix really does fire at the
target, so a one-shot lift of a bare-gadget `Reaches` through
`reaches_append_right_of_inert` is unavailable, and the phase-wise dormancy
argument is doing necessary work. -/

example : LhsMarkedIn 3 12 3 4 [(⟨[3, 0], [3], false⟩ : Rule ℕ)] := by decide

example :
    Reaches ([(⟨[3, 0], [3], false⟩ : Rule ℕ)] ++ fetchProg 4 3 ++ [])
      (4 :: (encList stick sep [2, 0] ++
        bnd :: (encList stick sep [1] ++ bnd :: [])))
      (3 :: (encList stick sep [1] ++
        bnd :: (encList stick sep [2, 0] ++
          bnd :: (encList stick sep [1] ++ bnd :: [])))) :=
  fetch_reaches_enc (lo := 3) (hi := 12) rfl (by decide) (by decide) (by decide)
    (by decide) [2, 0] [1] (by intro x hx; cases hx)

/-- The prefix fires at the target, so the one-shot append lift really is
unavailable. -/
example : Applies [(⟨[3, 0], [3], false⟩ : Rule ℕ)]
    (3 :: (encList stick sep [1] ++
      bnd :: (encList stick sep [2, 0] ++
        bnd :: (encList stick sep [1] ++ bnd :: ([] : Word ℕ))))) :=
  ⟨⟨[3, 0], [3], false⟩, by simp, [3, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2], rfl⟩

/-- The word the closing seam step fires from carries `b + 7 = 11`, the gadget's
own last marker, which is what `PinnedAway` is available for. -/
example : ctrlOf 3 12 [11, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 2, 12] = [11] := by decide

/-! ### One round of the copy loop

`fetch_round` is the only lemma in the file whose statement mentions the
four-region invariant, so it is worth pinning at numerals.  With a two-letter
accumulator the nine *moves* of a round cost eleven *rewrites*:
`carryLeftProg (b + 4)` and `travelProg (b + 5)` each cross the accumulator one
letter at a time. -/

example :
    Reaches ([] ++ fetchProg 4 3 ++ [])
      (loopWord 4 [] (encList stick sep [1]) [] [stick] [])
      (loopWord 4 [stick] (encList stick sep [1]) [stick] [] []) :=
  fetch_round (lo := 3) (hi := 12) rfl (by decide) (by decide) (by decide)
    lhsMarkedIn_nil dataWord_nil (dataWord_encList [1]) dataWord_nil
    dataWord_nil (by intro x hx; cases hx) (by decide)

/-- Both endpoints of that round, spelled out. -/
example : loopWord 4 [] (encList stick sep [1]) [] [stick] []
    = [2, 0, 1, 2, 2, 6, 0, 2] := rfl

example : loopWord 4 [stick] (encList stick sep [1]) [stick] [] []
    = [0, 2, 0, 1, 2, 0, 2, 6, 2] := rfl

/-- …and the kernel's first move of the round is `fPickProg`'s `stick` rule,
which duplicates the letter in place rather than moving it. -/
example : step (fetchProg 4 3) [2, 0, 1, 2, 2, 6, 0, 2]
    = .next [2, 0, 1, 2, 0, 7, 0, 2, 2] := rfl

/-! ### `carryLeftProg`, the one primitive `fetch` introduces

`joinProg` and `dropProg` need only `travelProg`, `travelLeftProg` and
`eraseProg`; the copy loop is the first consumer of `carryLeftProg`, so its
literal rule list and its behaviour are audited here rather than in
`DetlovsRegions`.  `carryLeftProg M T A` is a `flatMap` of rows — one row per
*carried* letter `y ∈ T`, one rule per *crossed* letter `c ∈ A` — so the rule
order is `T`-major, and each rule swaps `y` past `M` while `M` itself moves one
cell left. -/

example : carryLeftProg 4 [0, 1] [0, 1] =
    [⟨[0, 4, 0], [4, 0, 0], false⟩, ⟨[0, 4, 1], [4, 1, 0], false⟩,
     ⟨[1, 4, 0], [4, 0, 1], false⟩, ⟨[1, 4, 1], [4, 1, 1], false⟩] := rfl

/-- Three rewrites carry the `1` sitting right of `4` all the way to the left
end of `[0, 1, 0]`, and the marker ends up in front of it.  Three rewrites and
one halting step, so four units of fuel suffice and three do not. -/
example : run 4 (carryLeftProg 4 [0, 1] [0, 1]) [0, 1, 0, 4, 1, 2]
    = some [4, 1, 0, 1, 0, 2] := rfl

example : run 3 (carryLeftProg 4 [0, 1] [0, 1]) [0, 1, 0, 4, 1, 2] = none := rfl

example : run 10 (carryLeftProg 4 [0, 1] [0, 1]) [0, 1, 0, 4, 1, 2]
    = some [4, 1, 0, 1, 0, 2] := rfl

/-- `T` is the set of letters the marker may *cross*: with `T = [0]` the walk
stops as soon as it meets a `1`, which is how a wall halts the carry. -/
example : run 10 (carryLeftProg 4 [0] [0, 1]) [1, 0, 4, 1, 2]
    = some [1, 4, 1, 0, 2] := rfl

/-- `A` is the set of letters the marker may *drag*: with `A = [0]` the `1` to
the marker's right is not draggable and nothing happens at all. -/
example : run 10 (carryLeftProg 4 [0, 1] [0]) [0, 1, 4, 1, 2]
    = some [0, 1, 4, 1, 2] := rfl

/-! ### The five disciplines agree with the kernel at numerals

Each pair instantiates the symbolic lemma and then decides the same statement
outright, so the general proofs are not proving something weaker than the
concrete reading.  `scripts/fetch_smoke.py` checks 60 further instances. -/

example : NonTerminal (fetchProg 4 3) := nonTerminal_fetchProg 4 3
example : NonTerminal (fetchProg 4 3) := by decide

example : LhsMarkedIn 3 12 4 12 (fetchProg 4 3) :=
  lhsMarkedIn_fetchProg (by decide) (by decide) (by decide)
example : LhsMarkedIn 3 12 4 12 (fetchProg 4 3) := by decide

example : LettersIn 3 12 (fetchProg 4 3) :=
  lettersIn_fetchProg (by decide) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide⟩)
example : LettersIn 3 12 (fetchProg 4 3) := by decide

example : SoloProg 3 12 (fetchProg 4 3) :=
  soloProg_fetchProg (by decide) (by decide) (by decide)
example : SoloProg 3 12 (fetchProg 4 3) := by decide

/-- `DoneFree` in both directions: a caller's marker above the block… -/
example : DoneFree 12 (fetchProg 4 3) := doneFree_fetchProg (by decide) (Or.inr (by decide))
example : DoneFree 12 (fetchProg 4 3) := by decide

/-- …and one below it, which is the case the `comp` chain will actually use. -/
example : DoneFree 3 (fetchProg 4 3) := doneFree_fetchProg (by decide) (Or.inl (by decide))
example : DoneFree 3 (fetchProg 4 3) := by decide

/-! ### …and every discipline hypothesis is load-bearing

Were any of these provable, the corresponding hypothesis would be dead weight
and the lemma above it suspiciously strong. -/

/-- `soloProg_fetchProg` needs `b + 8 ≤ hi`: at `hi = 11` the marker `b + 7` is
outside the control window, so `fExit`'s left side reads *no* control letter and
the `length = 1` clause fails. -/
example : ¬ SoloProg 3 11 (fetchProg 4 3) := by decide

/-- …and `lo ≤ b`: at `lo = 6` the markers `b` and `b + 1` are below the
window, and `fEnter`'s left side reads nothing. -/
example : ¬ SoloProg 6 14 (fetchProg 4 3) := by decide

/-- `lettersIn_fetchProg` needs `hM'`: an exit marker that is neither a data
letter nor a control letter of `[lo, hi)` violates `LettersIn`. -/
example : ¬ LettersIn 3 12 (fetchProg 4 20) := by decide

/-- `doneFree_fetchProg` needs `d ∉ [b, b + 8)`: `d = 5` is the entry
traveller, and `d = 11` is the closing left-sweep marker — the whole eight-wide
window really is occupied. -/
example : ¬ DoneFree 5 (fetchProg 4 3) := by decide
example : ¬ DoneFree 11 (fetchProg 4 3) := by decide

/-- …and it needs `dataBound ≤ d`, since every data letter occurs on some left
side: `fPickProg` reads them, and `bnd` walls three of the singleton rules. -/
example : ¬ DoneFree 0 (fetchProg 4 3) := by decide
example : ¬ DoneFree 2 (fetchProg 4 3) := by decide

/-- `lhsMarkedIn_fetchProg`'s window is `[b, b + 8)`, and it is tight at both
ends: `[b, b + 7)` is too narrow for `fExit`, and `[b + 1, b + 8)` too narrow
for `fEnter`. -/
example : ¬ LhsMarkedIn 3 12 4 11 (fetchProg 4 3) := by decide
example : ¬ LhsMarkedIn 3 12 5 12 (fetchProg 4 3) := by decide

end Detlovs

end ComputabilityEquivalence
