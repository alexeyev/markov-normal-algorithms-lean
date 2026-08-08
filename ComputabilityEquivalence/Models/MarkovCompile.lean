import ComputabilityEquivalence.Models.MarkovEvalB
import ComputabilityEquivalence.Models.MarkovEncoding
import ComputabilityEquivalence.Models.MarkovCopy

/-!
# A fuel-bounded structural compiler study, and the shared control-letter scheme

A self-contained, fuel-bounded compiler study over `Turing.ToPartrec.Code`;
the rest of the development uses its control-letter allocation scheme
(shared data letters, per-node control intervals) through
`Models/MarkovBounds.lean`.  Partiality is absent here:
`evalb k c v` is total, and the generated normal algorithm has an explicit
success marker and failure marker.

The alphabet is homogeneous `Nat`.  Letters `0` and `1` are shared data;
`Copy.copyProg` owns the fixed control range `2..14`; `fuelSep = 15`; every
syntax node owns a fresh interval of `localSpan = 48` control letters starting
at `firstBase = 16`.

A unit configuration has the framed shape

```
M · I^k · fuelSep · encList(v) · boundary · suffix
```

where the suffix is inert framing data.  Every successful unit preserves its
input fuel cell.  On positive fuel a unit replaces one `I` by its private
`debt` marker, invokes all recursive children on the predecessor fuel, and
restores the removed `I` on return.
-/

namespace ComputabilityEquivalence.MarkovCompiler.TotalUnit

open Turing.ToPartrec
open ComputabilityEquivalence.Markov

/-! ## Shared letters and finite control allocation -/

def stick : Nat := 0
def sep : Nat := 1
/-- `3`, deliberately shared with the proved copy primitive. -/
def boundary : Nat := Copy.boundary
/-- The copy primitive's local right sentinel. -/
def copyRight : Nat := Copy.right
/-- Separator between the unary fuel cell and the encoded value list. -/
def fuelSep : Nat := 15

def firstBase : Nat := 16
def localSpan : Nat := 48

def ctl (base off : Nat) : Nat := base + off

def startAt (base : Nat) : Nat := ctl base 0
def doneAt (base : Nat) : Nat := ctl base 1
def failAt (base : Nat) : Nat := ctl base 2
def debtAt (base : Nat) : Nat := ctl base 3
def enterAt (base : Nat) : Nat := ctl base 4
def seekAt (base : Nat) : Nat := ctl base 5
def backAt (base : Nat) : Nat := ctl base 6
def eraseAt (base : Nat) : Nat := ctl base 7
def callLAt (base : Nat) : Nat := ctl base 8
def callRAt (base : Nat) : Nat := ctl base 9
def branchAt (base : Nat) : Nat := ctl base 10
def dropAt (base : Nat) : Nat := ctl base 11
def retAt (base : Nat) : Nat := ctl base 12

def auxAt (base i : Nat) : Nat := ctl base (13 + i)

/-- Size of the recursively allocated control interval.  Equal subterms at
separate syntax positions intentionally receive separate intervals. -/
def span : Code → Nat
  | .zero' | .succ | .tail => localSpan
  | .cons f fs | .comp f fs | .case f fs => localSpan + span f + span fs
  | .fix f => localSpan + span f

def leftBase (base : Nat) : Nat := base + localSpan
def rightBase (base : Nat) (left : Code) : Nat := leftBase base + span left

/-! ## Framed words and common rules -/

/-- Canonical framed word for a unit marker, fuel, value list, and inert suffix. -/
def unitWord (M k : Nat) (v : List Nat) (suffix : Word Nat := []) : Word Nat :=
  M :: (List.replicate k stick ++ fuelSep ::
    (encList stick sep v ++ boundary :: suffix))

@[simp] theorem unitWord_zeroFuel (M : Nat) (v : List Nat) (suffix : Word Nat) :
    unitWord M 0 v suffix = M :: fuelSep :: encList stick sep v ++ boundary :: suffix := by
  simp [unitWord]

@[simp] theorem unitWord_succFuel (M k : Nat) (v : List Nat) (suffix : Word Nat) :
    unitWord M (k + 1) v suffix =
      M :: stick :: List.replicate k stick ++ fuelSep ::
        (encList stick sep v ++ boundary :: suffix) := by
  simp [unitWord, List.replicate_succ, List.append_assoc]

def R (lhs rhs : Word Nat) : Rule Nat := ⟨lhs, rhs, false⟩

@[simp] theorem R_lhs (l r : Word Nat) : (R l r).lhs = l := rfl
@[simp] theorem R_rhs (l r : Word Nat) : (R l r).rhs = r := rfl
@[simp] theorem R_terminal (l r : Word Nat) : (R l r).terminal = false := rfl

/-- Data letters occurring in framed words and inert suffixes. -/
def IsDataLetter (a : Nat) : Prop := a < firstBase

instance : DecidablePred IsDataLetter := fun a => Nat.decLt a firstBase

/-- Common entry discipline: zero fuel fails; positive fuel is represented by
one private dormant debt marker plus a child-visible predecessor fuel cell. -/
def commonProg (base : Nat) : Program Nat :=
  [ R [startAt base, fuelSep] [failAt base, fuelSep]
  , R [startAt base, stick] [debtAt base, enterAt base] ]

/-- Failure is a return marker, not a cleanup phase.  Parent units must see it
immediately so they can restore their parked fuel stick before propagating the
failure. -/
def cleanupProg (_base : Nat) : Program Nat := []

/-! ## Constructor-local programs -/

def zeroProg (base : Nat) : Program Nat :=
  commonProg base ++
  travelProg (enterAt base) [stick] ++
  [R [enterAt base, fuelSep] [backAt base, fuelSep, sep]] ++
  travelLeftProg (backAt base) [stick] ++
  [R [debtAt base, backAt base] [doneAt base, stick]] ++
  cleanupProg base


def tailProg (base : Nat) : Program Nat :=
  commonProg base ++
  travelProg (enterAt base) [stick] ++
  [R [enterAt base, fuelSep] [fuelSep, seekAt base]
  ,R [seekAt base, stick] [seekAt base]
  ,R [seekAt base, sep] [backAt base]
  ,R [seekAt base, boundary] [backAt base, boundary]] ++
  travelLeftProg (backAt base) [fuelSep, stick] ++
  [R [debtAt base, backAt base] [doneAt base, stick]] ++
  cleanupProg base


def succProg (base : Nat) : Program Nat :=
  commonProg base ++
  travelProg (enterAt base) [stick] ++
  [R [enterAt base, fuelSep] [fuelSep, seekAt base]] ++
  travelProg (seekAt base) [stick] ++
  [ R [seekAt base, sep] [stick, sep, eraseAt base]
  , R [seekAt base, boundary] [stick, sep, backAt base, boundary]
  , R [eraseAt base, stick] [eraseAt base]
  , R [eraseAt base, sep] [eraseAt base]
  , R [eraseAt base, boundary] [backAt base, boundary] ] ++
  travelLeftProg (backAt base) [sep, stick, fuelSep] ++
  [R [debtAt base, backAt base] [doneAt base, stick]] ++
  cleanupProg base


def compPre (base gbase : Nat) : Program Nat :=
  commonProg base ++
  [R [debtAt base, enterAt base] [debtAt base, startAt gbase]]


def compPost (base fbase gbase : Nat) : Program Nat :=
  [ R [debtAt base, doneAt gbase] [debtAt base, startAt fbase]
  , R [debtAt base, failAt gbase] [failAt base, stick]
  , R [debtAt base, doneAt fbase] [doneAt base, stick]
  , R [debtAt base, failAt fbase] [failAt base, stick] ] ++ cleanupProg base


def casePre (base fbase gbase : Nat) : Program Nat :=
  commonProg base ++
  travelProg (enterAt base) [stick] ++
  [ R [enterAt base, fuelSep] [fuelSep, branchAt base]
  , R [branchAt base, sep] [callLAt base]
  , R [branchAt base, stick] [callRAt base]
  , R [branchAt base, boundary] [callLAt base, boundary] ] ++
  travelLeftProg (callLAt base) [fuelSep, stick] ++
  travelLeftProg (callRAt base) [fuelSep, stick] ++
  [ R [debtAt base, callLAt base] [debtAt base, startAt fbase]
  , R [debtAt base, callRAt base] [debtAt base, startAt gbase] ]


def casePost (base fbase gbase : Nat) : Program Nat :=
  [ R [debtAt base, doneAt fbase] [doneAt base, stick]
  , R [debtAt base, failAt fbase] [failAt base, stick]
  , R [debtAt base, doneAt gbase] [doneAt base, stick]
  , R [debtAt base, failAt gbase] [failAt base, stick] ] ++ cleanupProg base


def fixPre (base fbase : Nat) : Program Nat :=
  commonProg base ++
  [R [debtAt base, enterAt base] [debtAt base, startAt fbase]]


def fixPost (base fbase : Nat) : Program Nat :=
  [ R [debtAt base, doneAt fbase] [debtAt base, seekAt base]
  , R [debtAt base, failAt fbase] [failAt base, stick] ] ++
  travelProg (seekAt base) [stick] ++
  [ R [seekAt base, fuelSep] [fuelSep, branchAt base]
  , R [branchAt base, sep] [backAt base]
  , R [branchAt base, boundary] [backAt base, boundary]
  , R [branchAt base, stick] [dropAt base]
  , R [dropAt base, stick] [dropAt base]
  , R [dropAt base, sep] [callLAt base] ] ++
  travelLeftProg (backAt base) [fuelSep, stick] ++
  travelLeftProg (callLAt base) [fuelSep, stick] ++
  [ R [debtAt base, backAt base] [doneAt base, stick]
  , R [debtAt base, callLAt base] [debtAt base, startAt base]
  , R [debtAt base, doneAt base] [doneAt base, stick]
  , R [debtAt base, failAt base] [failAt base, stick] ] ++ cleanupProg base

/-! ### `cons`: copy, save `headI`, restore, second child, prepend -/

/-- Per-node copy alphabet: the shared copy controls `{2,4,…,14}` are moved
into the tail of the node's interval, `[b+35, b+47]`, by a block swap.  This
makes every copy rule interval-anchored and eliminates the cross-node
interference of the shared `[Copy.left, Copy.done]` completion rule (a
genuine bug found by proof-architecture analysis and confirmed by
execution: `comp (cons s t) (cons s t)` wedged under the shared alphabet).
`stick`, `sep`, `boundary` are fixed, so encoded data is preserved. -/
def copyShift (b : Nat) : Nat := b + 33

def cmap (b : Nat) (x : Nat) : Nat :=
  if 2 ≤ x ∧ x ≤ 14 ∧ x ≠ 3 then x + copyShift b
  else if b + 35 ≤ x ∧ x ≤ b + 47 then x - copyShift b
  else x

def copyProgAt (b : Nat) : Program Nat :=
  Copy.copyProg.map fun r => ⟨r.lhs.map (cmap b), r.rhs.map (cmap b), r.terminal⟩

def cLeftAt (b : Nat) : Nat := Copy.left + copyShift b
def cRightAt (b : Nat) : Nat := Copy.right + copyShift b
def cScanAt (b : Nat) : Nat := Copy.scan + copyShift b
def cDoneAt (b : Nat) : Nat := Copy.done + copyShift b
def cShadowStickAt (b : Nat) : Nat := Copy.shadowStick + copyShift b
def cShadowSepAt (b : Nat) : Nat := Copy.shadowSep + copyShift b

/-- The 20 private phases/passive stash symbols used by the `cons` unit. -/
def consToEnd (b : Nat) := auxAt b 0
def consBack (b : Nat) := auxAt b 1
def consSave (b : Nat) := auxAt b 2
def consSaveSlot (b : Nat) := auxAt b 3
def consRemN (b : Nat) := auxAt b 4
def consBackN (b : Nat) := auxAt b 5
def consStashStop (b : Nat) := auxAt b 6
def consEraseF (b : Nat) := auxAt b 7
def consRestore (b : Nat) := auxAt b 8
def consUnshadow (b : Nat) := auxAt b 9
def consMoveBoundary (b : Nat) := auxAt b 10
def consSlideBoundary (b : Nat) := auxAt b 11
def consCallFs (b : Nat) := auxAt b 12
def consPlaceSeek (b : Nat) := auxAt b 13
def consHeadSlot (b : Nat) := auxAt b 14
def consFetch (b : Nat) := auxAt b 15
def consCarryN (b : Nat) := auxAt b 16
def consFinishN (b : Nat) := auxAt b 17
def consDonePrep (b : Nat) := auxAt b 18
def consSavedN (b : Nat) := auxAt b 19


def consPre (base fbase : Nat) : Program Nat :=
  commonProg base ++
  travelProg (enterAt base) [stick] ++
  [R [enterAt base, fuelSep] [fuelSep, consToEnd base]] ++
  travelProg (consToEnd base) [stick, sep] ++
  [R [consToEnd base, boundary]
      [consBack base, boundary, cRightAt base, consStashStop base]] ++
  travelLeftProg (consBack base) [stick, sep] ++
  [ R [fuelSep, consBack base] [fuelSep, cLeftAt base, cScanAt base]
  , R [cLeftAt base, cDoneAt base] [callLAt base] ] ++
  travelLeftProg (callLAt base) [fuelSep, stick] ++
  [R [debtAt base, callLAt base] [debtAt base, startAt fbase]]


def consMid (base fbase fsbase : Nat) : Program Nat :=
  [ R [debtAt base, doneAt fbase] [debtAt base, seekAt base]
  , R [debtAt base, failAt fbase] [failAt base, stick] ] ++
  travelProg (seekAt base) [stick] ++
  [ R [seekAt base, fuelSep] [fuelSep, consSave base]
  , R [consSave base, stick] [consSaveSlot base, consRemN base] ] ++
  travelProg (consRemN base)
    [stick, sep, boundary, cShadowStickAt base, cShadowSepAt base,
      cRightAt base, consSavedN base] ++
  [R [consRemN base, consStashStop base]
      [consSavedN base, consStashStop base, consBackN base]] ++
  travelLeftProg (consBackN base)
    [consStashStop base, consSavedN base, cRightAt base, cShadowStickAt base,
      cShadowSepAt base, boundary, stick, sep] ++
  [ R [consSaveSlot base, consBackN base] [consSave base]
  , R [consSave base, sep] [consEraseF base]
  , R [consSave base, boundary] [consRestore base, boundary]
  , R [consEraseF base, stick] [consEraseF base]
  , R [consEraseF base, sep] [consEraseF base]
  , R [consEraseF base, boundary] [consRestore base, boundary]
  , R [consRestore base, boundary] [boundary, consUnshadow base]
  , R [consUnshadow base, cShadowStickAt base] [stick, consUnshadow base]
  , R [consUnshadow base, cShadowSepAt base] [sep, consUnshadow base]
  , R [consUnshadow base, cRightAt base]
      [consMoveBoundary base, cRightAt base] ] ++
  travelLeftProg (consMoveBoundary base) [stick, sep] ++
  [R [boundary, consMoveBoundary base] [consSlideBoundary base]] ++
  travelProg (consSlideBoundary base) [stick, sep] ++
  [R [consSlideBoundary base, cRightAt base]
      [boundary, consCallFs base, cRightAt base]] ++
  travelLeftProg (consCallFs base) [boundary, sep, stick, fuelSep] ++
  [R [debtAt base, consCallFs base] [debtAt base, startAt fsbase]]


def consPost (base fsbase : Nat) : Program Nat :=
  [ R [debtAt base, doneAt fsbase] [debtAt base, consPlaceSeek base]
  , R [debtAt base, failAt fsbase] [failAt base, stick] ] ++
  travelProg (consPlaceSeek base) [stick] ++
  [R [consPlaceSeek base, fuelSep]
      [fuelSep, consHeadSlot base, consFetch base, sep]] ++
  travelProg (consFetch base) [stick, sep, boundary, cRightAt base] ++
  [R [consFetch base, consSavedN base] [consCarryN base]] ++
  travelLeftProg (consCarryN base) [cRightAt base, boundary, stick, sep] ++
  [ R [consHeadSlot base, consCarryN base]
      [consHeadSlot base, stick, consFetch base]
  , R [consFetch base, consStashStop base] [consFinishN base]
  , R [cRightAt base, consFinishN base] [consFinishN base] ] ++
  travelLeftProg (consFinishN base) [boundary, stick, sep] ++
  [R [consHeadSlot base, consFinishN base] [consDonePrep base]] ++
  travelLeftProg (consDonePrep base) [fuelSep, stick] ++
  [R [debtAt base, consDonePrep base] [doneAt base, stick]] ++ cleanupProg base

/-! ## Recursive code compiler -/

def compileAt (base : Nat) : Code → Program Nat
  | .zero' => zeroProg base
  | .succ => succProg base
  | .tail => tailProg base
  | .cons f fs =>
      let fb := leftBase base
      let fsb := rightBase base f
      consPre base fb ++ copyProgAt base ++ compileAt fb f ++ consMid base fb fsb ++
        compileAt fsb fs ++ consPost base fsb
  | .comp f g =>
      let fb := leftBase base
      let gb := rightBase base f
      compPre base gb ++ compileAt fb f ++ compileAt gb g ++ compPost base fb gb
  | .case f g =>
      let fb := leftBase base
      let gb := rightBase base f
      casePre base fb gb ++ compileAt fb f ++ compileAt gb g ++ casePost base fb gb
  | .fix f =>
      let fb := leftBase base
      fixPre base fb ++ compileAt fb f ++ fixPost base fb

abbrev compile (c : Code) : Program Nat := compileAt firstBase c

/-! ## Compiler specification -/

/-- Successful bounded evaluations have the canonical fuel-preserving target. -/
def SuccessAt (base k : Nat) (w : List Nat) (suffix : Word Nat := []) : Word Nat :=
  unitWord (doneAt base) k w suffix

/-- A failure configuration is recognized solely by its private fail marker;
the cleanup rules may leave an arbitrary inert suffix frame. -/
def IsFailureAt (base : Nat) (w : Word Nat) : Prop := w.head? = some (failAt base)

/-- The total-unit correctness statement used by the structural proof.

The suffix must be *inert relative to this unit*: every letter of it must lie
strictly below `base`, so it cannot contain any of this unit's own control
markers (which are all `≥ base`).  Note this is weaker than `IsDataLetter`
(`· < firstBase = 16`) whenever `base > firstBase`: for a compositional call
the suffix may legitimately carry the *caller's* control letters, which live
in `[firstBase, base)`.

Without this hypothesis the statement is false — a suffix containing this
unit's own `startAt base` marker would let the entry rule of `commonProg` fire
inside the suffix rather than at the head of the word, because `Markov.step`
selects the leftmost match of the first applicable rule. -/
def UnitCorrectAt (base : Nat) (c : Code) : Prop :=
  (∀ k v w suffix, (∀ a ∈ suffix, a < base) → evalb k c v = some w →
    Reaches (compileAt base c) (unitWord (startAt base) k v suffix)
      (SuccessAt base k w suffix)) ∧
  (∀ k v suffix, (∀ a ∈ suffix, a < base) → evalb k c v = none →
    ∃ out, Reaches (compileAt base c) (unitWord (startAt base) k v suffix) out ∧
      IsFailureAt base out)

/-! ## Suffix framing

Every compiled rule has a left side of length one or two, and its *second*
letter, when present, is either a control letter (`≥ firstBase`) or the rule
is anchored by a control letter in first position with a control letter also
second.  Inert suffix frames contain only data letters (all `< firstBase`).

Note the seam subtlety: `Markov.RuleFramedLR`'s first disjunct requires
`R.head? ≠ some y`, which a *data* `y` cannot guarantee against a data-only
suffix.  So a rule of the form `[control, data]` — e.g. `[enterAt base,
fuelSep]` — must instead be framed by observing that a match ending exactly
at the seam is impossible because the run's middle word always ends in
`boundary`.  We therefore state the framing hypothesis in the form actually
available: the suffix `R` is data-only *and* the rule's second letter, if a
data letter, differs from `R`'s head.  For the canonical framed words used
by the compiler the suffix is preceded by `boundary` inside `mid`, so this
is discharged by `boundary`-freshness of every rule's second letter. -/

theorem dataLetter_stick : IsDataLetter stick := by decide
theorem dataLetter_sep : IsDataLetter sep := by decide
theorem dataLetter_boundary : IsDataLetter boundary := by decide
theorem dataLetter_fuelSep : IsDataLetter fuelSep := by decide

theorem not_dataLetter_of_control {x : Nat} (h : firstBase ≤ x) :
    ¬ IsDataLetter x := by
  simp only [IsDataLetter, Nat.not_lt]; exact h

/-- A control letter is absent from any word of data letters. -/
theorem control_not_mem_data {x : Nat} (hx : firstBase ≤ x)
    {w : Word Nat} (hw : ∀ a ∈ w, IsDataLetter a) : x ∉ w := by
  intro hmem
  exact not_dataLetter_of_control hx (hw x hmem)

/-- The framing property we can actually establish for a *given* suffix:
each rule is width ≤ 2, and it owns a control letter positioned so that the
corresponding disjunct of `Markov.RuleFramedLR` holds.  A rule
`[control, control]` or `[·, control]` frames unconditionally; a rule
`[control, data]` frames provided the suffix does not begin with that data
letter. -/
def FramedBySuffix (R : Word Nat) (r : Rule Nat) : Prop :=
  (∃ x, r.lhs = [x] ∧ firstBase ≤ x) ∨
  (∃ x y, r.lhs = [x, y] ∧ firstBase ≤ y) ∨
  (∃ x y, r.lhs = [x, y] ∧ firstBase ≤ x ∧ R.head? ≠ some y)

theorem ruleFramedLR_of_framedBySuffix {r : Rule Nat} {R : Word Nat}
    (hR : ∀ a ∈ R, IsDataLetter a) (hr : FramedBySuffix R r) :
    Markov.RuleFramedLR [] R r := by
  unfold Markov.RuleFramedLR
  rcases hr with ⟨x, hlhs, hx⟩ | ⟨x, y, hlhs, hy⟩ | ⟨x, y, hlhs, hx, hseam⟩
  · rw [hlhs]
    exact ⟨List.not_mem_nil, control_not_mem_data hx hR⟩
  · rw [hlhs]
    exact Or.inr ⟨List.not_mem_nil, control_not_mem_data hy hR, by simp⟩
  · rw [hlhs]
    exact Or.inl ⟨List.not_mem_nil, control_not_mem_data hx hR, hseam⟩

/-- **Suffix lifting.**  A unit run on the empty suffix lifts to any
data-only suffix whose head is excluded by each rule's seam condition. -/
theorem reaches_lift_suffix {p : Program Nat} {R : Word Nat}
    (hR : ∀ a ∈ R, IsDataLetter a)
    (hp : ∀ r ∈ p, FramedBySuffix R r)
    {u v : Word Nat} (h : Markov.Reaches p u v) :
    Markov.Reaches p (u ++ R) (v ++ R) := by
  have hframe : ∀ r ∈ p, Markov.RuleFramedLR [] R r :=
    fun r hr => ruleFramedLR_of_framedBySuffix hR (hp r hr)
  simpa using Markov.reaches_frame_lr (L := []) (R := R) hframe h

/-- Computable version of `FramedBySuffix`, suitable for `decide`. -/
def framedCheck (R : Word Nat) (r : Rule Nat) : Bool :=
  match r.lhs with
  | [x] => firstBase ≤ x
  | [x, y] => (firstBase ≤ y) || ((firstBase ≤ x) && (R.head? != some y))
  | _ => false

theorem framedBySuffix_of_check {R : Word Nat} {r : Rule Nat}
    (h : framedCheck R r = true) : FramedBySuffix R r := by
  unfold framedCheck at h
  cases hl : r.lhs with
  | nil => rw [hl] at h; exact absurd h (by simp)
  | cons x l' =>
      cases l' with
      | nil =>
          rw [hl] at h
          exact Or.inl ⟨x, hl, by simpa using h⟩
      | cons y l'' =>
          cases l'' with
          | nil =>
              rw [hl] at h
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                bne_iff_ne, ne_eq] at h
              rcases h with hy | ⟨hx, hseam⟩
              · exact Or.inr (Or.inl ⟨x, y, hl, hy⟩)
              · exact Or.inr (Or.inr ⟨x, y, hl, hx, hseam⟩)
          | cons z l''' => rw [hl] at h; exact absurd h (by simp)

/-- Suffix lifting driven by the computable check. -/
theorem reaches_lift_suffix' {p : Program Nat} {R : Word Nat}
    (hR : ∀ a ∈ R, IsDataLetter a)
    (hp : ∀ r ∈ p, framedCheck R r = true)
    {u v : Word Nat} (h : Markov.Reaches p u v) :
    Markov.Reaches p (u ++ R) (v ++ R) :=
  reaches_lift_suffix hR (fun r hr => framedBySuffix_of_check (hp r hr)) h

/-! ## Leaf correctness: `zero'`

The trajectory on fuel `k+1`, input `v`, suffix `S` (writing `D` for the
encoded value list `encList stick sep v`):

```
startAt · I·Iᵏ · fuelSep · D · boundary · S
  → debtAt · enterAt · Iᵏ · fuelSep · D · boundary · S     (commonProg)
  →* debtAt · Iᵏ · enterAt · fuelSep · D · boundary · S    (travelProg)
  → debtAt · Iᵏ · backAt · fuelSep · sep · D · boundary·S  (emit rule)
  →* debtAt · backAt · Iᵏ · fuelSep · sep · D · boundary·S (travelLeftProg)
  → doneAt · I·Iᵏ · fuelSep · sep · D · boundary · S       (restore rule)
```

and `sep :: encList stick sep v = encList stick sep (0 :: v)`, so the final
word is exactly `SuccessAt base (k+1) (0 :: v) S`. -/

theorem encList_cons_zero (v : List Nat) :
    encList stick sep (0 :: v) = sep :: encList stick sep v := by
  simp [encList]

private theorem zero_fuel_fail (base : Nat) (v : List Nat) (S : Word Nat) :
    Markov.step (zeroProg base) (unitWord (startAt base) 0 v S)
      = .next (failAt base :: fuelSep :: (encList stick sep v ++
          boundary :: S)) := by
  have hrw : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep]
      (startAt base :: fuelSep :: (encList stick sep v ++ boundary :: S))
      = some (failAt base :: fuelSep :: (encList stick sep v ++
          boundary :: S)) := by
    rw [Markov.rewriteFirst?_cons_pos (by simp [Markov.startsWith])]
    simp
  simp only [unitWord, List.replicate_zero, List.nil_append, zeroProg,
    commonProg, List.cons_append, Markov.step, R_lhs, R_rhs, R_terminal, hrw,
    Bool.false_eq_true, if_false]

/-- Zero fuel always fails, for every constructor sharing `commonProg`. -/
theorem zeroProg_zeroFuel (base : Nat) (v : List Nat) (S : Word Nat) :
    ∃ out, Markov.Reaches (zeroProg base) (unitWord (startAt base) 0 v S) out
      ∧ IsFailureAt base out :=
  ⟨_, Markov.Reaches.single (zero_fuel_fail base v S), rfl⟩

/-! ### `zero'` success trajectory

Proved on the *empty* suffix; arbitrary inert suffixes are obtained by
`reaches_lift_suffix'`.  This is the pattern for every unit: the local proof
never mentions the parent's context. -/

theorem ctl_ge (base off : Nat) (h : firstBase ≤ base) : firstBase ≤ ctl base off := by
  simp only [ctl]; omega

theorem startAt_ge {base : Nat} (h : firstBase ≤ base) : firstBase ≤ startAt base :=
  ctl_ge base 0 h
theorem doneAt_ge {base : Nat} (h : firstBase ≤ base) : firstBase ≤ doneAt base :=
  ctl_ge base 1 h
theorem debtAt_ge {base : Nat} (h : firstBase ≤ base) : firstBase ≤ debtAt base :=
  ctl_ge base 3 h
theorem enterAt_ge {base : Nat} (h : firstBase ≤ base) : firstBase ≤ enterAt base :=
  ctl_ge base 4 h
theorem backAt_ge {base : Nat} (h : firstBase ≤ base) : firstBase ≤ backAt base :=
  ctl_ge base 6 h

/-- A control letter differs from every data letter. -/
theorem control_ne_data {x a : Nat} (hx : firstBase ≤ x) (ha : IsDataLetter a) :
    x ≠ a := by
  intro he; subst he
  exact absurd ha (not_dataLetter_of_control hx)

theorem control_not_mem_encList {x : Nat} (hx : firstBase ≤ x) (v : List Nat) :
    x ∉ encList stick sep v := by
  intro hmem
  rcases Markov.mem_encList hmem with h | h
  · exact control_ne_data hx dataLetter_stick h
  · exact control_ne_data hx dataLetter_sep h

theorem control_not_mem_replicate {x : Nat} (hx : firstBase ≤ x) (k : Nat) :
    x ∉ List.replicate k stick := fun h =>
  control_ne_data hx dataLetter_stick (List.eq_of_mem_replicate h)

/-- Distinct control offsets give distinct letters. -/
theorem ctl_ne_ctl {base o₁ o₂ : Nat} (h : o₁ ≠ o₂) : ctl base o₁ ≠ ctl base o₂ := by
  simp only [ctl]; omega

theorem ctl_base_le (base o : Nat) : base ≤ ctl base o := Nat.le_add_right _ _

/-- Absence from a word of letters strictly below the interval. -/
theorem below_not_mem {base x : Nat} (hx : base ≤ x) {w : Word Nat}
    (hw : ∀ a ∈ w, a < base) : x ∉ w :=
  fun h => absurd (hw x h) (Nat.not_lt.mpr hx)

theorem data_lt_base {base a : Nat} (hb : firstBase ≤ base)
    (ha : IsDataLetter a) : a < base := lt_of_lt_of_le ha hb

/-- The compositional key: everything a `cons` parent stashes right of a
child's boundary lies strictly below the child's interval. -/
theorem consStash_lt_leftBase (base : Nat) :
    consStashStop base < leftBase base := by
  simp only [consStashStop, auxAt, ctl, leftBase, localSpan]; omega

/-! ### `zero'` success on the empty suffix -/

/-- `commonProg` is pinned by `startAt`, so it cannot fire once the start
marker is consumed. -/
theorem commonProg_pinned (base : Nat) :
    Markov.PinnedBy [startAt base] (commonProg base) := by
  intro r hr
  refine ⟨startAt base, by simp, ?_⟩
  simp only [commonProg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp

/-- The canonical `zeroProg` working word contains no `startAt` marker. -/
theorem startAt_not_mem_work (base k : Nat) (hb : firstBase ≤ base)
    (v : List Nat) {suffix : Word Nat} (hs : ∀ a ∈ suffix, a < base) :
    startAt base ∉ (debtAt base :: enterAt base :: (List.replicate k stick ++
      fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
  intro hmem
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · exact ctl_ne_ctl (by decide) h
  · exact ctl_ne_ctl (by decide) h
  · exact control_not_mem_replicate (startAt_ge hb) k h
  · exact control_ne_data (startAt_ge hb) dataLetter_fuelSep h
  · exact control_not_mem_encList (startAt_ge hb) v h
  · exact control_ne_data (startAt_ge hb) dataLetter_boundary h
  · exact below_not_mem (ctl_base_le base 0) hs h

/-- The rules of `zeroProg`'s tail never reintroduce the `startAt` marker. -/
theorem zeroTail_rhsAvoids_startAt (base : Nat) (hb : firstBase ≤ base) :
    ∀ r ∈ (Markov.travelProg (enterAt base) [stick] ++
        [R [enterAt base, fuelSep] [backAt base, fuelSep, sep]] ++
        Markov.travelLeftProg (backAt base) [stick] ++
        [R [debtAt base, backAt base] [doneAt base, stick]] ++
        cleanupProg base),
      ∀ M ∈ [startAt base], M ∉ r.rhs := by
  have key : ∀ y ∈ [stick, sep, fuelSep, enterAt base, backAt base,
      doneAt base, debtAt base], startAt base ≠ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact control_ne_data (startAt_ge hb) dataLetter_stick
    · exact control_ne_data (startAt_ge hb) dataLetter_sep
    · exact control_ne_data (startAt_ge hb) dataLetter_fuelSep
    · exact ctl_ne_ctl (by decide)
    · exact ctl_ne_ctl (by decide)
    · exact ctl_ne_ctl (by decide)
    · exact ctl_ne_ctl (by decide)
  intro r hr M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rw [hM]
  simp only [cleanupProg, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Markov.travelProg, Markov.travelLeftProg,
    List.map_cons, List.map_nil] at hr
  have atom : ∀ y : Nat, startAt base = y →
      y ∈ [stick, sep, fuelSep, enterAt base, backAt base,
        doneAt base, debtAt base] → False :=
    fun y he hy => key y hy he
  rcases hr with ((rfl | rfl) | rfl) | rfl <;>
    simp only [R_rhs, List.mem_cons, List.not_mem_nil, or_false] <;>
    intro h <;>
    first
      | (rcases h with h | h | h <;> exact atom _ h (by simp))
      | (rcases h with h | h <;> exact atom _ h (by simp))
      | exact atom _ h (by simp)

/-- Phase 1 of `zeroProg` on positive fuel. -/
theorem zero_phase1 (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (zeroProg base) (unitWord (startAt base) (k + 1) v suffix)
      = .next (debtAt base :: enterAt base :: (List.replicate k stick ++
          fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
  set W := List.replicate k stick ++ fuelSep ::
    (encList stick sep v ++ boundary :: suffix) with hW
  have hstart_fuelSep : startAt base ≠ fuelSep :=
    control_ne_data (startAt_ge hb) dataLetter_fuelSep
  have hstart_stick : startAt base ≠ stick :=
    control_ne_data (startAt_ge hb) dataLetter_stick
  have hnotmem : startAt base ∉ W := by
    rw [hW]
    intro hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with h | h | h | h | h
    · exact control_not_mem_replicate (startAt_ge hb) k h
    · exact hstart_fuelSep h
    · exact control_not_mem_encList (startAt_ge hb) v h
    · exact control_ne_data (startAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 0) hs h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (startAt base :: stick :: W) = none := by
    have hfs : ¬ (fuelSep = stick) := by decide
    rw [Markov.rewriteFirst?_cons_neg (by simp [Markov.startsWith, hfs])]
    rw [Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp)
      (stick :: W) (by simp [hstart_stick, hnotmem])]
    rfl
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (startAt base :: stick :: W)
      = some (debtAt base :: enterAt base :: W) := by
    rw [Markov.rewriteFirst?_cons_pos (by simp [Markov.startsWith])]
    simp
  have hgoal : unitWord (startAt base) (k + 1) v suffix
      = startAt base :: stick :: W := by
    simp [unitWord, hW, List.replicate_succ]
  rw [hgoal]
  simp only [zeroProg, commonProg, List.cons_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, Bool.false_eq_true, if_false]

/-- `zeroProg` after `commonProg` is pinned by the three working markers. -/
theorem zeroTail_pinned (base : Nat) :
    Markov.PinnedBy [enterAt base, backAt base, debtAt base]
      (Markov.travelProg (enterAt base) [stick] ++
        [R [enterAt base, fuelSep] [backAt base, fuelSep, sep]] ++
        Markov.travelLeftProg (backAt base) [stick] ++
        [R [debtAt base, backAt base] [doneAt base, stick]] ++
        cleanupProg base) := by
  intro r hr
  simp only [cleanupProg, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Markov.travelProg, Markov.travelLeftProg,
    List.map_cons, List.map_nil] at hr
  rcases hr with ((rfl | rfl) | rfl) | rfl
  · exact ⟨enterAt base, by simp, by simp⟩
  · exact ⟨enterAt base, by simp, by simp⟩
  · exact ⟨backAt base, by simp, by simp⟩
  · exact ⟨debtAt base, by simp, by simp⟩

/-- Phase 2: the `enter` cursor travels right across the remaining fuel. -/
theorem zero_phase2 (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (zeroProg base)
      (debtAt base :: enterAt base :: (List.replicate k stick ++
        fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      (debtAt base :: (List.replicate k stick ++ enterAt base ::
        fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
  have hloc := Markov.travel_reaches_gen (M := enterAt base) (T := [stick])
    (List.replicate k stick) [debtAt base]
    (fuelSep :: (encList stick sep v ++ boundary :: suffix))
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => ctl_ne_ctl (by decide) h)
    (by
      simp only [List.mem_cons]
      intro h
      rcases h with h | h
      · exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep h
      · rcases List.mem_append.mp h with h | h
        · exact control_not_mem_encList (enterAt_ge hb) v h
        · simp only [List.mem_cons] at h
          rcases h with h | h
          · exact control_ne_data (enterAt_ge hb) dataLetter_boundary h
          · exact below_not_mem (ctl_base_le base 4) hs h)
    (control_not_mem_replicate (enterAt_ge hb) k)
    (fun a ha => by
      rw [List.eq_of_mem_replicate ha]; simp)
  have hlift := Markov.reaches_append_right_of_pinnedBy
    (S := [startAt base]) (commonProg_pinned base)
    (by
      intro M hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rw [hM]
      exact startAt_not_mem_work base k hb v hs)
    (zeroTail_rhsAvoids_startAt base hb)
    (Markov.reaches_append_left
      (q := [R [enterAt base, fuelSep] [backAt base, fuelSep, sep]] ++
        Markov.travelLeftProg (backAt base) [stick] ++
        [R [debtAt base, backAt base] [doneAt base, stick]] ++
        cleanupProg base)
      hloc)
  simpa [zeroProg, List.append_assoc, List.cons_append] using hlift

/-- Every letter of the working tail is fresh for a given control letter. -/
theorem control_not_mem_workTail {base x : Nat} (hb : firstBase ≤ base)
    (hx : base ≤ x) (k : Nat) (v : List Nat) {suffix : Word Nat}
    (hs : ∀ a ∈ suffix, a < base) :
    x ∉ (List.replicate k stick ++
      fuelSep :: (encList stick sep v ++ boundary :: suffix)) := by
  intro hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exact control_not_mem_replicate (le_trans hb hx) k h
  · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
  · exact control_not_mem_encList (le_trans hb hx) v h
  · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
  · exact below_not_mem hx hs h

/-- Phase 3: at `fuelSep` the cursor emits a fresh empty entry (`sep`) and
turns around. -/
theorem zero_phase3 (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (zeroProg base)
      (debtAt base :: (List.replicate k stick ++ enterAt base ::
        fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      = .next (debtAt base :: (List.replicate k stick ++ backAt base ::
          fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix))) := by
  set T := encList stick sep v ++ boundary :: suffix with hT
  set L := debtAt base :: List.replicate k stick with hL
  have henter_L : enterAt base ∉ L := by
    rw [hL]
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (enterAt_ge hb) k h
  have henter_rest : enterAt base ∉ fuelSep :: T := by
    rw [hT]
    intro h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h | h
    · exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep h
    · exact control_not_mem_encList (enterAt_ge hb) v h
    · exact control_ne_data (enterAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 4) hs h
  have hword : (debtAt base :: (List.replicate k stick ++ enterAt base ::
      fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      = L ++ enterAt base :: fuelSep :: T := by
    rw [hL, hT]; simp
  have hnot : enterAt base ∉ L ++ enterAt base :: fuelSep :: T → False := by
    intro h; exact h (by simp)
  -- rules of `commonProg` are inert: `startAt` is absent
  have hstart : startAt base ∉ L ++ enterAt base :: fuelSep :: T := by
    intro h
    rcases List.mem_append.mp h with h | h
    · rw [hL] at h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact ctl_ne_ctl (by decide) h
      · exact control_not_mem_replicate (startAt_ge hb) k h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact ctl_ne_ctl (by decide) h
      · rw [hT] at h
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at h
        rcases h with h | h | h | h
        · exact control_ne_data (startAt_ge hb) dataLetter_fuelSep h
        · exact control_not_mem_encList (startAt_ge hb) v h
        · exact control_ne_data (startAt_ge hb) dataLetter_boundary h
        · exact below_not_mem (ctl_base_le base 0) hs h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (L ++ enterAt base :: fuelSep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (L ++ enterAt base :: fuelSep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (L ++ enterAt base :: fuelSep :: T) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L henter_L,
      Markov.rewriteFirst?_anchor _ _ henter_rest]
    have : ¬ (stick = fuelSep) := by decide
    simp [Markov.startsWith, this]
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [backAt base, fuelSep, sep] (L ++ enterAt base :: fuelSep :: T)
      = some (L ++ backAt base :: fuelSep :: sep :: T) := by
    rw [Markov.rewriteFirst?_skip _ _ L henter_L,
      Markov.rewriteFirst?_anchor _ _ henter_rest]
    simp [Markov.startsWith]
  have hgoal2 : (debtAt base :: (List.replicate k stick ++ backAt base ::
      fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix)))
      = L ++ backAt base :: fuelSep :: sep :: T := by
    rw [hL, hT]; simp
  rw [hword, hgoal2]
  simp only [zeroProg, commonProg, Markov.travelProg, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, Bool.false_eq_true, if_false]

/-- `RhsAvoids` for the exit segment against the phase-1–3 markers. -/
theorem zeroExit_rhsAvoids (base : Nat) (hb : firstBase ≤ base) :
    Markov.RhsAvoids [startAt base, enterAt base]
      (Markov.travelLeftProg (backAt base) [stick]) := by
  intro r hr M hM
  simp only [Markov.travelLeftProg, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  subst hr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro h
  rcases hM with hM | hM <;> rw [hM] at h <;> rcases h with h | h
  · exact ctl_ne_ctl (by decide) h
  · exact control_ne_data (startAt_ge hb) dataLetter_stick h
  · exact ctl_ne_ctl (by decide) h
  · exact control_ne_data (enterAt_ge hb) dataLetter_stick h

/-- Phase 4: `back` travels left across the remaining fuel. -/
theorem zero_phase4 (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (zeroProg base)
      (debtAt base :: (List.replicate k stick ++ backAt base ::
        fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix)))
      (debtAt base :: backAt base :: (List.replicate k stick ++
        fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix))) := by
  set T := fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix)
    with hT
  have hback_T : backAt base ∉ T := by
    rw [hT]
    intro h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h | h | h
    · exact control_ne_data (backAt_ge hb) dataLetter_fuelSep h
    · exact control_ne_data (backAt_ge hb) dataLetter_sep h
    · exact control_not_mem_encList (backAt_ge hb) v h
    · exact control_ne_data (backAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 6) hs h
  have hloc := Markov.travelLeft_reaches_gen (M := backAt base) (T := [stick])
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => control_ne_data (backAt_ge hb) dataLetter_stick h)
    (List.replicate k stick) [debtAt base] T
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => ctl_ne_ctl (by decide) h)
    hback_T
    (control_not_mem_replicate (backAt_ge hb) k)
    (fun a ha => by rw [List.eq_of_mem_replicate ha]; simp)
  have hword : ∀ M ∈ [startAt base, enterAt base],
      M ∉ ([debtAt base] ++ (List.replicate k stick ++ backAt base :: T)) := by
    intro M hM h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    simp only [List.singleton_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at h
    rcases hM with hM | hM <;> rw [hM] at h <;> rcases h with h | h | h | h
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (startAt_ge hb) k h
    · exact ctl_ne_ctl (by decide) h
    · rw [hT] at h
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at h
      rcases h with h | h | h | h | h
      · exact control_ne_data (startAt_ge hb) dataLetter_fuelSep h
      · exact control_ne_data (startAt_ge hb) dataLetter_sep h
      · exact control_not_mem_encList (startAt_ge hb) v h
      · exact control_ne_data (startAt_ge hb) dataLetter_boundary h
      · exact below_not_mem (ctl_base_le base 0) hs h
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (enterAt_ge hb) k h
    · exact ctl_ne_ctl (by decide) h
    · rw [hT] at h
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at h
      rcases h with h | h | h | h | h
      · exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep h
      · exact control_ne_data (enterAt_ge hb) dataLetter_sep h
      · exact control_not_mem_encList (enterAt_ge hb) v h
      · exact control_ne_data (enterAt_ge hb) dataLetter_boundary h
      · exact below_not_mem (ctl_base_le base 4) hs h
  have hpin : Markov.PinnedBy [startAt base, enterAt base]
      (commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
        [R [enterAt base, fuelSep] [backAt base, fuelSep, sep]]) := by
    intro r hr
    simp only [commonProg, Markov.travelProg, List.map_cons, List.map_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl) | rfl) | rfl
    · exact ⟨startAt base, by simp, by simp⟩
    · exact ⟨startAt base, by simp, by simp⟩
    · exact ⟨enterAt base, by simp, by simp⟩
    · exact ⟨enterAt base, by simp, by simp⟩
  have hmid := Markov.reaches_middle_of_pinnedBy
    (s := [R [debtAt base, backAt base] [doneAt base, stick]])
    hpin hword (zeroExit_rhsAvoids base hb) hloc
  have hshape : zeroProg base
      = (commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
          [R [enterAt base, fuelSep] [backAt base, fuelSep, sep]]) ++
        Markov.travelLeftProg (backAt base) [stick] ++
        [R [debtAt base, backAt base] [doneAt base, stick]] := by
    simp only [zeroProg, cleanupProg, List.append_nil, List.append_assoc]
  rw [hshape]
  simpa using hmid

/-- Phase 5: the exit rule converts the dormant debt back into `doneAt` and
restores the parked fuel stick. -/
theorem zero_phase5 (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (zeroProg base)
      (debtAt base :: backAt base :: (List.replicate k stick ++
        fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix)))
      = .next (doneAt base :: stick :: (List.replicate k stick ++
          fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix))) := by
  set T := List.replicate k stick ++
    fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix) with hT
  have hT_data : ∀ x : Nat, base ≤ x → x ∉ T := by
    intro x hx h
    rw [hT] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h | h | h | h
    · exact control_not_mem_replicate (le_trans hb hx) k h
    · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
    · exact control_ne_data (le_trans hb hx) dataLetter_sep h
    · exact control_not_mem_encList (le_trans hb hx) v h
    · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
    · exact below_not_mem hx hs h
  have hstart : startAt base ∉
      (debtAt base :: backAt base :: T) := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact ctl_ne_ctl (by decide) h
    · exact ctl_ne_ctl (by decide) h
    · exact hT_data _ (ctl_base_le base 0) h
  have henter : enterAt base ∉ (debtAt base :: backAt base :: T) := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact ctl_ne_ctl (by decide) h
    · exact ctl_ne_ctl (by decide) h
    · exact hT_data _ (ctl_base_le base 4) h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (debtAt base :: backAt base :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (debtAt base :: backAt base :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (debtAt base :: backAt base :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [backAt base, fuelSep, sep] (debtAt base :: backAt base :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h5 : Markov.rewriteFirst? [stick, backAt base]
      [backAt base, stick] (debtAt base :: backAt base :: T) = none := by
    have hkey := Markov.rewriteFirst?_pre1 (M := backAt base) (a := stick)
      (b := debtAt base) [] [backAt base, stick]
      (fun h => control_ne_data (backAt_ge hb) dataLetter_stick h)
      (fun h => ctl_ne_ctl (by decide) h)
      [] T (by simp) (hT_data _ (ctl_base_le base 6))
    have hcond : ¬ (stick = debtAt base ∧
        Markov.startsWith [] T = true) := by
      rintro ⟨h, -⟩
      exact control_ne_data (debtAt_ge hb) dataLetter_stick h.symm
    simpa [hcond] using hkey
  have h6 : Markov.rewriteFirst? [debtAt base, backAt base]
      [doneAt base, stick] (debtAt base :: backAt base :: T)
      = some (doneAt base :: stick :: T) := by
    have hrest : debtAt base ∉ backAt base :: T := by
      intro h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact ctl_ne_ctl (by decide) h
      · exact hT_data _ (ctl_base_le base 3) h
    rw [Markov.rewriteFirst?_anchor _ _ hrest]
    simp [Markov.startsWith]
  simp only [zeroProg, commonProg, Markov.travelProg, Markov.travelLeftProg,
    List.map_cons, List.map_nil, cleanupProg, List.append_nil,
    List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, h5, h6,
    Bool.false_eq_true, if_false]

/-- Success trajectory of `zeroProg` on positive fuel. -/
theorem zero_success (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (zeroProg base)
      (unitWord (startAt base) (k + 1) v suffix)
      (unitWord (doneAt base) (k + 1) (0 :: v) suffix) := by
  refine Markov.Reaches.head (zero_phase1 base k hb v suffix hs) ?_
  refine (zero_phase2 base k hb v suffix hs).trans ?_
  refine Markov.Reaches.head (zero_phase3 base k hb v suffix hs) ?_
  refine (zero_phase4 base k hb v suffix hs).trans ?_
  refine Markov.Reaches.head (zero_phase5 base k hb v suffix hs) ?_
  have : unitWord (doneAt base) (k + 1) (0 :: v) suffix
      = doneAt base :: stick :: (List.replicate k stick ++
          fuelSep :: sep :: (encList stick sep v ++ boundary :: suffix)) := by
    simp [unitWord, List.replicate_succ, encList]
  rw [this]
  exact .refl _

/-- Failure step of `zeroProg` on zero fuel. -/
theorem zero_fail (base : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (zeroProg base) (unitWord (startAt base) 0 v suffix)
      = .next (failAt base :: fuelSep ::
          (encList stick sep v ++ boundary :: suffix)) := by
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep]
      (startAt base :: fuelSep :: (encList stick sep v ++ boundary :: suffix))
      = some (failAt base :: fuelSep ::
          (encList stick sep v ++ boundary :: suffix)) := by
    rw [Markov.rewriteFirst?_cons_pos (by simp [Markov.startsWith])]
    simp
  have hgoal : unitWord (startAt base) 0 v suffix
      = startAt base :: fuelSep ::
        (encList stick sep v ++ boundary :: suffix) := by
    simp [unitWord]
  rw [hgoal]
  simp only [zeroProg, commonProg, List.cons_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, Bool.false_eq_true, if_false]

/-- **`UnitCorrectAt` for `zero'`.** -/
theorem zero_correct (base : Nat) (hb : firstBase ≤ base) :
    UnitCorrectAt base .zero' := by
  constructor
  · intro k v w suffix hs he
    cases k with
    | zero => simp [evalb] at he
    | succ k =>
        have hw : w = 0 :: v := by
          simpa [evalb] using he.symm
        subst hw
        exact zero_success base k hb v suffix hs
  · intro k v suffix hs he
    cases k with
    | succ k => simp [evalb] at he
    | zero =>
        refine ⟨failAt base :: fuelSep ::
          (encList stick sep v ++ boundary :: suffix),
          Markov.Reaches.single (zero_fail base hb v suffix hs), rfl⟩

/-! ## Generic phase lemmas shared by the leaf units

`commonProg` and the enter-travel are identical across `zeroProg`,
`succProg`, and `tailProg`; these lemmas state their behaviour for an
arbitrary continuation `rest`. -/

theorem seekAt_ge {base : Nat} (h : firstBase ≤ base) :
    firstBase ≤ seekAt base := ctl_ge base 5 h
theorem eraseAt_ge {base : Nat} (h : firstBase ≤ base) :
    firstBase ≤ eraseAt base := ctl_ge base 7 h

/-- Entry on positive fuel, for any unit built on `commonProg`. -/
theorem common_entry_step (base k : Nat) (hb : firstBase ≤ base)
    (v : List Nat) (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base)
    (rest : Program Nat) :
    Markov.step (commonProg base ++ rest)
      (unitWord (startAt base) (k + 1) v suffix)
      = .next (debtAt base :: enterAt base :: (List.replicate k stick ++
          fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
  set W := List.replicate k stick ++ fuelSep ::
    (encList stick sep v ++ boundary :: suffix) with hW
  have hnotmem : startAt base ∉ W := by
    rw [hW]
    exact control_not_mem_workTail hb (ctl_base_le base 0) k v hs
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (startAt base :: stick :: W) = none := by
    have hfs : ¬ (fuelSep = stick) := by decide
    rw [Markov.rewriteFirst?_cons_neg (by simp [Markov.startsWith, hfs])]
    rw [Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp)
      (stick :: W) (by
        simp only [List.mem_cons, not_or]
        exact ⟨control_ne_data (startAt_ge hb) dataLetter_stick, hnotmem⟩)]
    rfl
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (startAt base :: stick :: W)
      = some (debtAt base :: enterAt base :: W) := by
    rw [Markov.rewriteFirst?_cons_pos (by simp [Markov.startsWith])]
    simp
  have hgoal : unitWord (startAt base) (k + 1) v suffix
      = startAt base :: stick :: W := by
    simp [unitWord, hW, List.replicate_succ]
  rw [hgoal]
  have happ : Markov.Applies (commonProg base)
      (startAt base :: stick :: W) :=
    ⟨R [startAt base, stick] [debtAt base, enterAt base],
      by simp [commonProg], _, h2⟩
  rw [Markov.step_append_left happ]
  simp only [commonProg, Markov.step, R_lhs, R_rhs, R_terminal, h1, h2,
    Bool.false_eq_true, if_false]

/-- Entry on zero fuel: immediate failure, for any unit on `commonProg`. -/
theorem common_fail_step (base : Nat) (hb : firstBase ≤ base)
    (v : List Nat) (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base)
    (rest : Program Nat) :
    Markov.step (commonProg base ++ rest)
      (unitWord (startAt base) 0 v suffix)
      = .next (failAt base :: fuelSep ::
          (encList stick sep v ++ boundary :: suffix)) := by
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep]
      (startAt base :: fuelSep :: (encList stick sep v ++ boundary :: suffix))
      = some (failAt base :: fuelSep ::
          (encList stick sep v ++ boundary :: suffix)) := by
    rw [Markov.rewriteFirst?_cons_pos (by simp [Markov.startsWith])]
    simp
  have hgoal : unitWord (startAt base) 0 v suffix
      = startAt base :: fuelSep ::
        (encList stick sep v ++ boundary :: suffix) := by
    simp [unitWord]
  rw [hgoal]
  have happ : Markov.Applies (commonProg base)
      (startAt base :: fuelSep ::
        (encList stick sep v ++ boundary :: suffix)) :=
    ⟨R [startAt base, fuelSep] [failAt base, fuelSep],
      by simp [commonProg], _, h1⟩
  rw [Markov.step_append_left happ]
  simp only [commonProg, Markov.step, R_lhs, R_rhs, R_terminal, h1,
    Bool.false_eq_true, if_false]

/-- The enter cursor travels right across the fuel, for any continuation
whose rules never produce `startAt`. -/
theorem enter_travel_reaches (base k : Nat) (hb : firstBase ≤ base)
    (v : List Nat) (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base)
    (tail : Program Nat)
    (htail : Markov.RhsAvoids [startAt base] tail) :
    Markov.Reaches (commonProg base ++
        Markov.travelProg (enterAt base) [stick] ++ tail)
      (debtAt base :: enterAt base :: (List.replicate k stick ++
        fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      (debtAt base :: (List.replicate k stick ++ enterAt base ::
        fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
  have hloc := Markov.travel_reaches_gen (M := enterAt base) (T := [stick])
    (List.replicate k stick) [debtAt base]
    (fuelSep :: (encList stick sep v ++ boundary :: suffix))
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => ctl_ne_ctl (by decide) h)
    (by
      simp only [List.mem_cons]
      intro h
      rcases h with h | h
      · exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep h
      · rcases List.mem_append.mp h with h | h
        · exact control_not_mem_encList (enterAt_ge hb) v h
        · simp only [List.mem_cons] at h
          rcases h with h | h
          · exact control_ne_data (enterAt_ge hb) dataLetter_boundary h
          · exact below_not_mem (ctl_base_le base 4) hs h)
    (control_not_mem_replicate (enterAt_ge hb) k)
    (fun a ha => by rw [List.eq_of_mem_replicate ha]; simp)
  have htrav : Markov.RhsAvoids [startAt base]
      (Markov.travelProg (enterAt base) [stick]) := by
    intro r hr M hM
    simp only [Markov.travelProg, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    subst hr
    rw [hM]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro h
    rcases h with h | h
    · exact control_ne_data (startAt_ge hb) dataLetter_stick h
    · exact ctl_ne_ctl (by decide) h
  have h1 := Markov.reaches_append_right_of_pinnedBy
    (S := [startAt base]) (commonProg_pinned base)
    (by
      intro M hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rw [hM]
      exact startAt_not_mem_work base k hb v hs)
    htrav hloc
  have h2 := Markov.reaches_append_left (q := tail) h1
  simpa [List.append_assoc, List.cons_append] using h2

/-! ## `UnitCorrectAt` for `succ`

Phases: entry → enter-travel → cross (`[enter,⊢]→[⊢,seek]`) → seek-travel
over the head entry → `[seek,sep]` adds the stick and spawns `erase` (or
`[seek,⊣]` for `v = []`) → erase eats the tail → `[erase,⊣]` turns around →
back-travel over `sep`/`I`/`⊢` → exit. -/

theorem succTail_rhsAvoids_startAt (base : Nat) (hb : firstBase ≤ base) :
    Markov.RhsAvoids [startAt base]
      ([R [enterAt base, fuelSep] [fuelSep, seekAt base]] ++
        Markov.travelProg (seekAt base) [stick] ++
        [ R [seekAt base, sep] [stick, sep, eraseAt base]
        , R [seekAt base, boundary] [stick, sep, backAt base, boundary]
        , R [eraseAt base, stick] [eraseAt base]
        , R [eraseAt base, sep] [eraseAt base]
        , R [eraseAt base, boundary] [backAt base, boundary] ] ++
        Markov.travelLeftProg (backAt base) [sep, stick, fuelSep] ++
        [R [debtAt base, backAt base] [doneAt base, stick]] ++
        cleanupProg base) := by
  have key : ∀ y ∈ [stick, sep, fuelSep, boundary, seekAt base,
      eraseAt base, backAt base, doneAt base], startAt base ≠ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact control_ne_data (startAt_ge hb) dataLetter_stick
    · exact control_ne_data (startAt_ge hb) dataLetter_sep
    · exact control_ne_data (startAt_ge hb) dataLetter_fuelSep
    · exact control_ne_data (startAt_ge hb) dataLetter_boundary
    · exact ctl_ne_ctl (by decide)
    · exact ctl_ne_ctl (by decide)
    · exact ctl_ne_ctl (by decide)
    · exact ctl_ne_ctl (by decide)
  intro r hr M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rw [hM]
  simp only [cleanupProg, List.append_nil, Markov.travelProg,
    Markov.travelLeftProg, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) |
    (rfl | rfl | rfl)) | rfl) <;>
    simp only [R_rhs, List.mem_cons, List.not_mem_nil, or_false] <;>
    intro h <;>
    first
      | (rcases h with h | h | h | h <;> exact key _ (by simp) h)
      | (rcases h with h | h | h <;> exact key _ (by simp) h)
      | (rcases h with h | h <;> exact key _ (by simp) h)
      | exact key _ (by simp) h

/-- Phase 3a for `succ`: the cursor crosses `fuelSep` and becomes `seek`. -/
theorem succ_cross (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (succProg base)
      (debtAt base :: (List.replicate k stick ++ enterAt base ::
        fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      = .next (debtAt base :: (List.replicate k stick ++ fuelSep ::
          seekAt base :: (encList stick sep v ++ boundary :: suffix))) := by
  set L := debtAt base :: List.replicate k stick with hL
  set T := encList stick sep v ++ boundary :: suffix with hT
  have hT_data : ∀ x : Nat, base ≤ x → x ∉ T := by
    intro x hx h
    rw [hT] at h
    rcases List.mem_append.mp h with h | h
    · exact control_not_mem_encList (le_trans hb hx) v h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
      · exact below_not_mem hx hs h
  have hword_abs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ enterAt base → x ∉ L ++ enterAt base :: fuelSep :: T := by
    intro x hx hxd hxe h
    rcases List.mem_append.mp h with h | h
    · rw [hL] at h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact hxd h
      · exact control_not_mem_replicate (le_trans hb hx) k h
    · simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact hxe h
      · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
      · exact hT_data _ hx h
  have hstart : startAt base ∉ L ++ enterAt base :: fuelSep :: T :=
    hword_abs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide))
      (ctl_ne_ctl (by decide))
  have henter_L : enterAt base ∉ L := by
    rw [hL]
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (enterAt_ge hb) k h
  have henter_rest : enterAt base ∉ fuelSep :: T := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep h
    · exact hT_data _ (ctl_base_le base 4) h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (L ++ enterAt base :: fuelSep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (L ++ enterAt base :: fuelSep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (L ++ enterAt base :: fuelSep :: T) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L henter_L,
      Markov.rewriteFirst?_anchor _ _ henter_rest]
    have : ¬ (stick = fuelSep) := by decide
    simp [Markov.startsWith, this]
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base] (L ++ enterAt base :: fuelSep :: T)
      = some (L ++ fuelSep :: seekAt base :: T) := by
    rw [Markov.rewriteFirst?_skip _ _ L henter_L,
      Markov.rewriteFirst?_anchor _ _ henter_rest]
    simp [Markov.startsWith]
  have hw1 : (debtAt base :: (List.replicate k stick ++ enterAt base ::
      fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      = L ++ enterAt base :: fuelSep :: T := by
    rw [hL, hT]; simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      seekAt base :: (encList stick sep v ++ boundary :: suffix)))
      = L ++ fuelSep :: seekAt base :: T := by
    rw [hL, hT]; simp
  rw [hw1, hw2]
  simp only [succProg, commonProg, Markov.travelProg, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, Bool.false_eq_true, if_false]

/-- Freshness bundle for the seek/erase phase words of `succ`. -/
theorem succ_work_absent {base : Nat} (hb : firstBase ≤ base)
    (k m : Nat) (mid : Word Nat) (hmid : ∀ a ∈ mid, IsDataLetter a)
    {suffix : Word Nat} (hs : ∀ a ∈ suffix, a < base) :
    ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ∉ debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate m stick ++ mid ++ boundary :: suffix)) := by
  intro x hx hxd h
  simp only [List.mem_cons, List.mem_append] at h
  rcases h with h | h | h | (h | h) | h | h
  · exact hxd h
  · exact control_not_mem_replicate (le_trans hb hx) k h
  · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
  · exact control_not_mem_replicate (le_trans hb hx) m h
  · exact control_not_mem_data (le_trans hb hx) hmid h
  · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
  · exact below_not_mem hx hs h

/-- Data-letter content of an encoded list plus separators. -/
theorem encList_data (v : List Nat) : ∀ a ∈ encList stick sep v,
    IsDataLetter a := by
  intro a ha
  rcases mem_encList ha with rfl | rfl
  · exact dataLetter_stick
  · exact dataLetter_sep

/-- The prefix of `succProg` up to and including the cross rule. -/
theorem succPrefix_pinned (base : Nat) :
    Markov.PinnedBy [startAt base, enterAt base]
      (commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
        [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) := by
  intro r hr
  simp only [commonProg, Markov.travelProg, List.map_cons, List.map_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl) | rfl) | rfl
  · exact ⟨startAt base, by simp, by simp⟩
  · exact ⟨startAt base, by simp, by simp⟩
  · exact ⟨enterAt base, by simp, by simp⟩
  · exact ⟨enterAt base, by simp, by simp⟩

/-- Phase 3b: `seek` travels right over the head entry's sticks. -/
theorem succ_seek_travel (base k n : Nat) (hb : firstBase ≤ base)
    (rest : List Nat) (suffix : Word Nat)
    (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (succProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        seekAt base :: (List.replicate n stick ++ sep ::
          (encList stick sep rest ++ boundary :: suffix))))
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate n stick ++ seekAt base :: sep ::
          (encList stick sep rest ++ boundary :: suffix)))) := by
  have hloc := Markov.travel_reaches_gen (M := seekAt base) (T := [stick])
    (List.replicate n stick)
    (debtAt base :: (List.replicate k stick ++ [fuelSep]))
    (sep :: (encList stick sep rest ++ boundary :: suffix))
    (by
      intro h
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at h
      rcases h with h | h | h
      · exact ctl_ne_ctl (by decide) h
      · exact control_not_mem_replicate (seekAt_ge hb) k h
      · exact control_ne_data (seekAt_ge hb) dataLetter_fuelSep h)
    (by
      intro h
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with h | h | h | h
      · exact control_ne_data (seekAt_ge hb) dataLetter_sep h
      · exact control_not_mem_encList (seekAt_ge hb) rest h
      · exact control_ne_data (seekAt_ge hb) dataLetter_boundary h
      · exact below_not_mem (ctl_base_le base 5) hs h)
    (control_not_mem_replicate (seekAt_ge hb) n)
    (fun a ha => by rw [List.eq_of_mem_replicate ha]; simp)
  have hword : ∀ M ∈ [startAt base, enterAt base],
      M ∉ (debtAt base :: (List.replicate k stick ++ [fuelSep])) ++
        (seekAt base :: (List.replicate n stick ++
          sep :: (encList stick sep rest ++ boundary :: suffix))) := by
    intro M hM h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    simp only [List.cons_append, List.append_assoc, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at h
    rcases hM with hM | hM <;> rw [hM] at h <;>
      rcases h with h | h | h | h | h | h | h | h | h | h
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (startAt_ge hb) k h
    · exact control_ne_data (startAt_ge hb) dataLetter_fuelSep h
    · exact h.elim
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (startAt_ge hb) n h
    · exact control_ne_data (startAt_ge hb) dataLetter_sep h
    · exact control_not_mem_encList (startAt_ge hb) rest h
    · exact control_ne_data (startAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 0) hs h
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (enterAt_ge hb) k h
    · exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep h
    · exact h.elim
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (enterAt_ge hb) n h
    · exact control_ne_data (enterAt_ge hb) dataLetter_sep h
    · exact control_not_mem_encList (enterAt_ge hb) rest h
    · exact control_ne_data (enterAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 4) hs h
  have hq : Markov.RhsAvoids [startAt base, enterAt base]
      (Markov.travelProg (seekAt base) [stick]) := by
    intro r hr M hM
    simp only [Markov.travelProg, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    subst hr
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro h
    rcases hM with hM | hM <;> rw [hM] at h <;> rcases h with h | h
    · exact control_ne_data (startAt_ge hb) dataLetter_stick h
    · exact ctl_ne_ctl (by decide) h
    · exact control_ne_data (enterAt_ge hb) dataLetter_stick h
    · exact ctl_ne_ctl (by decide) h
  have hmid := Markov.reaches_middle_of_pinnedBy
    (s := [ R [seekAt base, sep] [stick, sep, eraseAt base]
          , R [seekAt base, boundary] [stick, sep, backAt base, boundary]
          , R [eraseAt base, stick] [eraseAt base]
          , R [eraseAt base, sep] [eraseAt base]
          , R [eraseAt base, boundary] [backAt base, boundary] ] ++
        Markov.travelLeftProg (backAt base) [sep, stick, fuelSep] ++
        [R [debtAt base, backAt base] [doneAt base, stick]])
    (succPrefix_pinned base) hword hq hloc
  have hshape : succProg base
      = (commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
          [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) ++
        Markov.travelProg (seekAt base) [stick] ++
        ([ R [seekAt base, sep] [stick, sep, eraseAt base]
         , R [seekAt base, boundary] [stick, sep, backAt base, boundary]
         , R [eraseAt base, stick] [eraseAt base]
         , R [eraseAt base, sep] [eraseAt base]
         , R [eraseAt base, boundary] [backAt base, boundary] ] ++
          Markov.travelLeftProg (backAt base) [sep, stick, fuelSep] ++
          [R [debtAt base, backAt base] [doneAt base, stick]]) := by
    simp only [succProg, cleanupProg, List.append_nil, List.append_assoc]
  rw [hshape]
  simpa [List.append_assoc, List.cons_append] using hmid

/-- Phase 3c: at the entry separator, add one stick and spawn `erase`. -/
theorem succ_addStick (base k n : Nat) (hb : firstBase ≤ base)
    (rest : List Nat) (suffix : Word Nat)
    (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (succProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate n stick ++ seekAt base :: sep ::
          (encList stick sep rest ++ boundary :: suffix))))
      = .next (debtAt base :: (List.replicate k stick ++ fuelSep ::
          (List.replicate n stick ++ stick :: sep :: eraseAt base ::
            (encList stick sep rest ++ boundary :: suffix)))) := by
  set L := debtAt base :: (List.replicate k stick ++ fuelSep ::
    List.replicate n stick) with hL
  set T := encList stick sep rest ++ boundary :: suffix with hT
  have hpost_data : ∀ a ∈ sep :: T, a < base := by
    intro a ha
    rw [hT] at ha
    simp only [List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | rfl | ha
    · exact data_lt_base hb dataLetter_sep
    · exact data_lt_base hb (encList_data rest a ha)
    · exact data_lt_base hb dataLetter_boundary
    · exact hs a ha
  have habs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ seekAt base → x ∉ L ++ seekAt base :: sep :: T := by
    intro x hx hxd hxs h
    rcases List.mem_append.mp h with h | h
    · rw [hL] at h
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with h | h | h | h
      · exact hxd h
      · exact control_not_mem_replicate (le_trans hb hx) k h
      · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
      · exact control_not_mem_replicate (le_trans hb hx) n h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact hxs h
      · exact below_not_mem hx hpost_data (List.mem_cons.mpr h)
  have hseek_L : seekAt base ∉ L := by
    rw [hL]
    intro h
    simp only [List.mem_cons, List.mem_append] at h
    rcases h with h | h | h | h
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (seekAt_ge hb) k h
    · exact control_ne_data (seekAt_ge hb) dataLetter_fuelSep h
    · exact control_not_mem_replicate (seekAt_ge hb) n h
  have hseek_rest : seekAt base ∉ sep :: T :=
    below_not_mem (ctl_base_le base 5) hpost_data
  have hstart : startAt base ∉ L ++ seekAt base :: sep :: T :=
    habs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
  have henter : enterAt base ∉ L ++ seekAt base :: sep :: T :=
    habs _ (ctl_base_le base 4) (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (L ++ seekAt base :: sep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (L ++ seekAt base :: sep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (L ++ seekAt base :: sep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base] (L ++ seekAt base :: sep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h5 : Markov.rewriteFirst? [seekAt base, stick]
      [stick, seekAt base] (L ++ seekAt base :: sep :: T) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    have : ¬ (stick = sep) := by decide
    simp [Markov.startsWith, this]
  have h6 : Markov.rewriteFirst? [seekAt base, sep]
      [stick, sep, eraseAt base] (L ++ seekAt base :: sep :: T)
      = some (L ++ stick :: sep :: eraseAt base :: T) := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    simp [Markov.startsWith]
  have hw1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      (List.replicate n stick ++ seekAt base :: sep ::
        (encList stick sep rest ++ boundary :: suffix))))
      = L ++ seekAt base :: sep :: T := by
    rw [hL, hT]; simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      (List.replicate n stick ++ stick :: sep :: eraseAt base ::
        (encList stick sep rest ++ boundary :: suffix))))
      = L ++ stick :: sep :: eraseAt base :: T := by
    rw [hL, hT]; simp
  rw [hw1, hw2]
  simp only [succProg, commonProg, Markov.travelProg, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, h5, h6,
    Bool.false_eq_true, if_false]

/-- Phase 3d: erase eats the rest of `enc(rest)`; the turn at `boundary` is
`succ_turn` below. -/
theorem succ_erase (base k n : Nat) (hb : firstBase ≤ base)
    (rest : List Nat) (suffix : Word Nat)
    (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (succProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate n stick ++ stick :: sep :: eraseAt base ::
          (encList stick sep rest ++ boundary :: suffix))))
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate n stick ++ stick :: sep :: eraseAt base ::
          boundary :: suffix))) := by
  have hloc := Markov.erase_reaches_gen (M := eraseAt base)
    (T := [stick, sep])
    (encList stick sep rest)
    (debtAt base :: (List.replicate k stick ++ fuelSep ::
      (List.replicate n stick ++ [stick, sep])))
    (boundary :: suffix)
    (by
      intro h
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with h | h | h | h | h | h | h
      · exact ctl_ne_ctl (by decide) h
      · exact control_not_mem_replicate (eraseAt_ge hb) k h
      · exact control_ne_data (eraseAt_ge hb) dataLetter_fuelSep h
      · exact control_not_mem_replicate (eraseAt_ge hb) n h
      · exact control_ne_data (eraseAt_ge hb) dataLetter_stick h
      · exact control_ne_data (eraseAt_ge hb) dataLetter_sep h
      · simp at h)
    (by
      intro h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact control_ne_data (eraseAt_ge hb) dataLetter_boundary h
      · exact below_not_mem (ctl_base_le base 7) hs h)
    (control_not_mem_encList (eraseAt_ge hb) rest)
    (fun a ha => by rcases Markov.mem_encList ha with rfl | rfl <;> simp)
  have hword : ∀ M ∈ [startAt base, enterAt base, seekAt base],
      M ∉ (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate n stick ++ [stick, sep]))) ++
        (eraseAt base :: (encList stick sep rest ++ boundary :: suffix)) := by
    intro M hM h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    simp only [List.append_assoc, List.singleton_append, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at h
    have block : ∀ x : Nat, base ≤ x →
        x ∉ List.replicate k stick ++ fuelSep :: List.replicate n stick ++
          [stick, sep] ++ (encList stick sep rest ++ boundary :: suffix) := by
      intro x hx hh
      rcases List.mem_append.mp hh with hh | hh
      · rcases List.mem_append.mp hh with hh | hh
        · rcases List.mem_append.mp hh with hh | hh
          · exact control_not_mem_replicate (le_trans hb hx) k hh
          · rcases List.mem_cons.mp hh with hh | hh
            · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep hh
            · exact control_not_mem_replicate (le_trans hb hx) n hh
        · rcases List.mem_cons.mp hh with hh | hh
          · exact control_ne_data (le_trans hb hx) dataLetter_stick hh
          · rcases List.mem_cons.mp hh with hh | hh
            · exact control_ne_data (le_trans hb hx) dataLetter_sep hh
            · simp at hh
      · rcases List.mem_append.mp hh with hh | hh
        · exact control_not_mem_encList (le_trans hb hx) rest hh
        · rcases List.mem_cons.mp hh with hh | hh
          · exact control_ne_data (le_trans hb hx) dataLetter_boundary hh
          · exact below_not_mem hx hs hh
    have disp : ∀ x : Nat, x ≠ debtAt base → x ≠ eraseAt base →
        base ≤ x →
        (x = debtAt base ∨ x ∈ List.replicate k stick ∨ x = fuelSep ∨
          x ∈ List.replicate n stick ∨ x = stick ∨ x = sep) ∨
        (x = eraseAt base ∨ x ∈ encList stick sep rest ∨ x = boundary ∨
          x ∈ suffix) → False := by
      intro x hxd hxe hx hh
      rcases hh with (hh | hh | hh | hh | hh | hh) | (hh | hh | hh | hh)
      · exact hxd hh
      · exact control_not_mem_replicate (le_trans hb hx) k hh
      · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep hh
      · exact control_not_mem_replicate (le_trans hb hx) n hh
      · exact control_ne_data (le_trans hb hx) dataLetter_stick hh
      · exact control_ne_data (le_trans hb hx) dataLetter_sep hh
      · exact hxe hh
      · exact control_not_mem_encList (le_trans hb hx) rest hh
      · exact control_ne_data (le_trans hb hx) dataLetter_boundary hh
      · exact below_not_mem hx hs hh
    rcases hM with hM | hM | hM <;> rw [hM] at h
    · exact disp _ (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
        (ctl_base_le base 0) h
    · exact disp _ (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
        (ctl_base_le base 4) h
    · exact disp _ (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
        (ctl_base_le base 5) h
  have hq : Markov.RhsAvoids [startAt base, enterAt base, seekAt base]
      ([R [eraseAt base, stick] [eraseAt base],
        R [eraseAt base, sep] [eraseAt base]]) := by
    intro r hr M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hr with rfl | rfl <;> rcases hM with hM | hM | hM <;> rw [hM] <;>
      simp only [R_rhs, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro h
    · exact ctl_ne_ctl (by decide) h
    · exact ctl_ne_ctl (by decide) h
    · exact ctl_ne_ctl (by decide) h
    · exact ctl_ne_ctl (by decide) h
    · exact ctl_ne_ctl (by decide) h
    · exact ctl_ne_ctl (by decide) h
  have hpin : Markov.PinnedBy [startAt base, enterAt base, seekAt base]
      ((commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
          [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) ++
        Markov.travelProg (seekAt base) [stick] ++
        [ R [seekAt base, sep] [stick, sep, eraseAt base]
        , R [seekAt base, boundary] [stick, sep, backAt base, boundary] ]) := by
    intro r hr
    have hmem : r = R [startAt base, fuelSep] [failAt base, fuelSep] ∨
        r = R [startAt base, stick] [debtAt base, enterAt base] ∨
        r = R [enterAt base, stick] [stick, enterAt base] ∨
        r = R [enterAt base, fuelSep] [fuelSep, seekAt base] ∨
        r = R [seekAt base, stick] [stick, seekAt base] ∨
        r = R [seekAt base, sep] [stick, sep, eraseAt base] ∨
        r = R [seekAt base, boundary]
          [stick, sep, backAt base, boundary] := by
      simpa [commonProg, Markov.travelProg, R, List.append_assoc, or_assoc]
        using hr
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨startAt base, by simp, by simp⟩
    · exact ⟨startAt base, by simp, by simp⟩
    · exact ⟨enterAt base, by simp, by simp⟩
    · exact ⟨enterAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
  have hloc' : Markov.Reaches
      (Markov.eraseProg (eraseAt base) [stick, sep])
      ((debtAt base :: (List.replicate k stick ++ fuelSep ::
          (List.replicate n stick ++ [stick, sep]))) ++
        (eraseAt base :: (encList stick sep rest ++ boundary :: suffix)))
      ((debtAt base :: (List.replicate k stick ++ fuelSep ::
          (List.replicate n stick ++ [stick, sep]))) ++
        (eraseAt base :: (boundary :: suffix))) := by
    simpa using hloc
  have hmid := Markov.reaches_middle_of_pinnedBy
    (s := [R [eraseAt base, boundary] [backAt base, boundary]] ++
      (Markov.travelLeftProg (backAt base) [sep, stick, fuelSep] ++
        [R [debtAt base, backAt base] [doneAt base, stick]]))
    hpin hword hq hloc'
  have hshape : succProg base
      = ((commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
            [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) ++
          Markov.travelProg (seekAt base) [stick] ++
          [ R [seekAt base, sep] [stick, sep, eraseAt base]
          , R [seekAt base, boundary] [stick, sep, backAt base, boundary] ]) ++
        Markov.eraseProg (eraseAt base) [stick, sep] ++
        (R [eraseAt base, boundary] [backAt base, boundary] ::
          (Markov.travelLeftProg (backAt base) [sep, stick, fuelSep] ++
            [R [debtAt base, backAt base] [doneAt base, stick]])) := by
    simp only [succProg, cleanupProg, Markov.eraseProg, List.map_cons,
      List.map_nil, R, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [hshape]
  have hw1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      (List.replicate n stick ++ stick :: sep :: eraseAt base ::
        (encList stick sep rest ++ boundary :: suffix))))
      = (debtAt base :: (List.replicate k stick ++ fuelSep ::
          (List.replicate n stick ++ [stick, sep]))) ++
        (eraseAt base :: (encList stick sep rest ++ boundary :: suffix)) := by
    simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      (List.replicate n stick ++ stick :: sep :: eraseAt base ::
        boundary :: suffix)))
      = (debtAt base :: (List.replicate k stick ++ fuelSep ::
          (List.replicate n stick ++ [stick, sep]))) ++
        (eraseAt base :: boundary :: suffix) := by
    simp
  rw [hw1, hw2]
  exact hmid

/-- Phase 3e: the turn — `[erase,⊣] → [back,⊣]`. -/
theorem succ_turn (base k n : Nat) (hb : firstBase ≤ base)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (succProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate n stick ++ stick :: sep :: eraseAt base ::
          boundary :: suffix)))
      = .next (debtAt base :: (List.replicate k stick ++ fuelSep ::
          (List.replicate n stick ++ stick :: sep :: backAt base ::
            boundary :: suffix))) := by
  set L := debtAt base :: (List.replicate k stick ++ fuelSep ::
    (List.replicate n stick ++ [stick, sep])) with hL
  have hL_no : ∀ x : Nat, base ≤ x → x ≠ debtAt base → x ∉ L := by
    intro x hx hxd h
    rw [hL] at h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h | h | h | h
    · exact hxd h
    · exact control_not_mem_replicate (le_trans hb hx) k h
    · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
    · exact control_not_mem_replicate (le_trans hb hx) n h
    · exact control_ne_data (le_trans hb hx) dataLetter_stick h
    · exact control_ne_data (le_trans hb hx) dataLetter_sep h
  have hrest_no : ∀ x : Nat, base ≤ x → x ≠ eraseAt base →
      x ∉ eraseAt base :: boundary :: suffix := by
    intro x hx hxe h
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact hxe h
    · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
    · exact below_not_mem hx hs h
  have habs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ eraseAt base → x ∉ L ++ eraseAt base :: boundary :: suffix := by
    intro x hx hxd hxe h
    rcases List.mem_append.mp h with h | h
    · exact hL_no x hx hxd h
    · exact hrest_no x hx hxe h
  have hstart : startAt base ∉ L ++ eraseAt base :: boundary :: suffix :=
    habs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
  have henter : enterAt base ∉ L ++ eraseAt base :: boundary :: suffix :=
    habs _ (ctl_base_le base 4) (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
  have hseek : seekAt base ∉ L ++ eraseAt base :: boundary :: suffix :=
    habs _ (ctl_base_le base 5) (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
  have herase_L : eraseAt base ∉ L :=
    hL_no _ (ctl_base_le base 7) (ctl_ne_ctl (by decide))
  have herase_rest : eraseAt base ∉ boundary :: suffix := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact control_ne_data (eraseAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 7) hs h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (L ++ eraseAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (L ++ eraseAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (L ++ eraseAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base] (L ++ eraseAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h5 : Markov.rewriteFirst? [seekAt base, stick]
      [stick, seekAt base] (L ++ eraseAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have h6 : Markov.rewriteFirst? [seekAt base, sep]
      [stick, sep, eraseAt base] (L ++ eraseAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have h7 : Markov.rewriteFirst? [seekAt base, boundary]
      [stick, sep, backAt base, boundary]
      (L ++ eraseAt base :: boundary :: suffix) = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have h8 : Markov.rewriteFirst? [eraseAt base, stick]
      [eraseAt base] (L ++ eraseAt base :: boundary :: suffix) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L herase_L,
      Markov.rewriteFirst?_anchor _ _ herase_rest]
    have : ¬ (stick = boundary) := by decide
    simp [Markov.startsWith, this]
  have h9 : Markov.rewriteFirst? [eraseAt base, sep]
      [eraseAt base] (L ++ eraseAt base :: boundary :: suffix) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L herase_L,
      Markov.rewriteFirst?_anchor _ _ herase_rest]
    have : ¬ (sep = boundary) := by decide
    simp [Markov.startsWith, this]
  have h10 : Markov.rewriteFirst? [eraseAt base, boundary]
      [backAt base, boundary] (L ++ eraseAt base :: boundary :: suffix)
      = some (L ++ backAt base :: boundary :: suffix) := by
    rw [Markov.rewriteFirst?_skip _ _ L herase_L,
      Markov.rewriteFirst?_anchor _ _ herase_rest]
    simp [Markov.startsWith]
  have hw1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      (List.replicate n stick ++ stick :: sep :: eraseAt base ::
        boundary :: suffix)))
      = L ++ eraseAt base :: boundary :: suffix := by
    rw [hL]; simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      (List.replicate n stick ++ stick :: sep :: backAt base ::
        boundary :: suffix)))
      = L ++ backAt base :: boundary :: suffix := by
    rw [hL]; simp
  rw [hw1, hw2]
  simp only [succProg, commonProg, Markov.travelProg, Markov.travelLeftProg,
    List.map_cons, List.map_nil, cleanupProg, List.append_nil,
    List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    Bool.false_eq_true, if_false]

/-- The `v = []` shortcut: `[seek,⊣]` produces the encoded `[1]` directly. -/
theorem succ_nilCase (base k : Nat) (hb : firstBase ≤ base)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (succProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        seekAt base :: boundary :: suffix))
      = .next (debtAt base :: (List.replicate k stick ++ fuelSep ::
          stick :: sep :: backAt base :: boundary :: suffix)) := by
  set L := debtAt base :: (List.replicate k stick ++ [fuelSep]) with hL
  have hL_no : ∀ x : Nat, base ≤ x → x ≠ debtAt base → x ∉ L := by
    intro x hx hxd h
    rw [hL] at h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h
    · exact hxd h
    · exact control_not_mem_replicate (le_trans hb hx) k h
    · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
  have hrest_no : ∀ x : Nat, base ≤ x → x ≠ seekAt base →
      x ∉ seekAt base :: boundary :: suffix := by
    intro x hx hxs h
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact hxs h
    · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
    · exact below_not_mem hx hs h
  have habs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ seekAt base → x ∉ L ++ seekAt base :: boundary :: suffix := by
    intro x hx hxd hxs h
    rcases List.mem_append.mp h with h | h
    · exact hL_no x hx hxd h
    · exact hrest_no x hx hxs h
  have hstart : startAt base ∉ L ++ seekAt base :: boundary :: suffix :=
    habs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
  have henter : enterAt base ∉ L ++ seekAt base :: boundary :: suffix :=
    habs _ (ctl_base_le base 4) (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
  have hseek_L : seekAt base ∉ L :=
    hL_no _ (ctl_base_le base 5) (ctl_ne_ctl (by decide))
  have hseek_rest : seekAt base ∉ boundary :: suffix := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact control_ne_data (seekAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 5) hs h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (L ++ seekAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (L ++ seekAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (L ++ seekAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base] (L ++ seekAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h5 : Markov.rewriteFirst? [seekAt base, stick]
      [stick, seekAt base] (L ++ seekAt base :: boundary :: suffix)
      = none := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    have : ¬ (stick = boundary) := by decide
    simp [Markov.startsWith, this]
  have h6 : Markov.rewriteFirst? [seekAt base, sep]
      [stick, sep, eraseAt base] (L ++ seekAt base :: boundary :: suffix)
      = none := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    have : ¬ (sep = boundary) := by decide
    simp [Markov.startsWith, this]
  have h7 : Markov.rewriteFirst? [seekAt base, boundary]
      [stick, sep, backAt base, boundary]
      (L ++ seekAt base :: boundary :: suffix)
      = some (L ++ stick :: sep :: backAt base :: boundary :: suffix) := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    simp [Markov.startsWith]
  have hw1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      seekAt base :: boundary :: suffix))
      = L ++ seekAt base :: boundary :: suffix := by
    rw [hL]; simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      stick :: sep :: backAt base :: boundary :: suffix))
      = L ++ stick :: sep :: backAt base :: boundary :: suffix := by
    rw [hL]; simp
  rw [hw1, hw2]
  simp only [succProg, commonProg, Markov.travelProg, Markov.travelLeftProg,
    List.map_cons, List.map_nil, cleanupProg, List.append_nil,
    List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, h5, h6, h7,
    Bool.false_eq_true, if_false]

/-- Phases 4–5: `back` travels left across `I^m·sep`, the fuel field and the
remaining fuel, then the exit rule restores the parked stick as `doneAt`.
Both value paths (empty and non-empty input) merge into this lemma. -/
theorem succ_back_and_exit (base k m : Nat) (hb : firstBase ≤ base)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (succProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate m stick ++ sep :: backAt base ::
          boundary :: suffix)))
      (unitWord (doneAt base) (k + 1) [m] suffix) := by
  set w : Word Nat := List.replicate k stick ++ fuelSep ::
    (List.replicate m stick ++ [sep]) with hwdef
  have hw_data : ∀ a ∈ w, IsDataLetter a := by
    intro a ha
    rw [hwdef] at ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with ha | ha | ha | ha
    · rw [List.eq_of_mem_replicate ha]; exact dataLetter_stick
    · rw [ha]; exact dataLetter_fuelSep
    · rw [List.eq_of_mem_replicate ha]; exact dataLetter_stick
    · rw [ha]; exact dataLetter_sep
  have hw_T : ∀ a ∈ w, a ∈ [sep, stick, fuelSep] := by
    intro a ha
    rw [hwdef] at ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with ha | ha | ha | ha
    · rw [List.eq_of_mem_replicate ha]; simp
    · rw [ha]; simp
    · rw [List.eq_of_mem_replicate ha]; simp
    · rw [ha]; simp
  have hback_w : backAt base ∉ w :=
    control_not_mem_data (backAt_ge hb) hw_data
  have hback_R : backAt base ∉ boundary :: suffix := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact control_ne_data (backAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 6) hs h
  have hloc := Markov.travelLeft_reaches_gen (M := backAt base)
    (T := [sep, stick, fuelSep])
    (by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact control_ne_data (backAt_ge hb) dataLetter_sep h
      · exact control_ne_data (backAt_ge hb) dataLetter_stick h
      · exact control_ne_data (backAt_ge hb) dataLetter_fuelSep h)
    w [debtAt base] (boundary :: suffix)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => ctl_ne_ctl (by decide) h)
    hback_R hback_w hw_T
  have hword : ∀ M ∈ [startAt base, enterAt base, seekAt base,
      eraseAt base],
      M ∉ [debtAt base] ++ (w ++ backAt base :: (boundary :: suffix)) := by
    intro M hM h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    have hM4 : M ≠ debtAt base ∧ M ≠ backAt base ∧ base ≤ M := by
      rcases hM with hM | hM | hM | hM <;> rw [hM] <;>
        exact ⟨ctl_ne_ctl (by decide), ctl_ne_ctl (by decide), by
          first
            | exact ctl_base_le base 0
            | exact ctl_base_le base 4
            | exact ctl_base_le base 5
            | exact ctl_base_le base 7⟩
    obtain ⟨hMd, hMb, hMge⟩ := hM4
    have hMgf : firstBase ≤ M := le_trans hb hMge
    rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact hMd h
    · rcases List.mem_append.mp h with h | h
      · exact control_not_mem_data hMgf hw_data h
      · simp only [List.mem_cons] at h
        rcases h with h | h | h
        · exact hMb h
        · exact control_ne_data hMgf dataLetter_boundary h
        · exact below_not_mem hMge hs h
  have hq : Markov.RhsAvoids [startAt base, enterAt base, seekAt base,
      eraseAt base]
      (Markov.travelLeftProg (backAt base) [sep, stick, fuelSep]) := by
    intro r hr M hM
    simp only [Markov.travelLeftProg, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    have key : ∀ y ∈ [backAt base, sep, stick, fuelSep], M ≠ y := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hM with hM | hM | hM | hM <;> rw [hM] <;>
        rcases hy with rfl | rfl | rfl | rfl <;>
        first
          | exact ctl_ne_ctl (by decide)
          | exact control_ne_data (startAt_ge hb) dataLetter_sep
          | exact control_ne_data (startAt_ge hb) dataLetter_stick
          | exact control_ne_data (startAt_ge hb) dataLetter_fuelSep
          | exact control_ne_data (enterAt_ge hb) dataLetter_sep
          | exact control_ne_data (enterAt_ge hb) dataLetter_stick
          | exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep
          | exact control_ne_data (seekAt_ge hb) dataLetter_sep
          | exact control_ne_data (seekAt_ge hb) dataLetter_stick
          | exact control_ne_data (seekAt_ge hb) dataLetter_fuelSep
          | exact control_ne_data (eraseAt_ge hb) dataLetter_sep
          | exact control_ne_data (eraseAt_ge hb) dataLetter_stick
          | exact control_ne_data (eraseAt_ge hb) dataLetter_fuelSep
    rcases hr with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
      intro h <;> rcases h with h | h <;>
      exact key _ (by simp) h
  have hpin : Markov.PinnedBy [startAt base, enterAt base, seekAt base,
      eraseAt base]
      ((commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
          [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) ++
        Markov.travelProg (seekAt base) [stick] ++
        [ R [seekAt base, sep] [stick, sep, eraseAt base]
        , R [seekAt base, boundary]
            [stick, sep, backAt base, boundary] ] ++
        Markov.eraseProg (eraseAt base) [stick, sep] ++
        [R [eraseAt base, boundary] [backAt base, boundary]]) := by
    intro r hr
    have hmem : r = R [startAt base, fuelSep] [failAt base, fuelSep] ∨
        r = R [startAt base, stick] [debtAt base, enterAt base] ∨
        r = R [enterAt base, stick] [stick, enterAt base] ∨
        r = R [enterAt base, fuelSep] [fuelSep, seekAt base] ∨
        r = R [seekAt base, stick] [stick, seekAt base] ∨
        r = R [seekAt base, sep] [stick, sep, eraseAt base] ∨
        r = R [seekAt base, boundary]
          [stick, sep, backAt base, boundary] ∨
        r = R [eraseAt base, stick] [eraseAt base] ∨
        r = R [eraseAt base, sep] [eraseAt base] ∨
        r = R [eraseAt base, boundary] [backAt base, boundary] := by
      simpa [commonProg, Markov.travelProg, Markov.eraseProg, R,
        List.append_assoc, or_assoc] using hr
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨startAt base, by simp, by simp⟩
    · exact ⟨startAt base, by simp, by simp⟩
    · exact ⟨enterAt base, by simp, by simp⟩
    · exact ⟨enterAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
    · exact ⟨eraseAt base, by simp, by simp⟩
    · exact ⟨eraseAt base, by simp, by simp⟩
    · exact ⟨eraseAt base, by simp, by simp⟩
  have hmid := Markov.reaches_middle_of_pinnedBy
    (s := [R [debtAt base, backAt base] [doneAt base, stick]])
    hpin hword hq hloc
  have hshape : succProg base
      = ((commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
            [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) ++
          Markov.travelProg (seekAt base) [stick] ++
          [ R [seekAt base, sep] [stick, sep, eraseAt base]
          , R [seekAt base, boundary]
              [stick, sep, backAt base, boundary] ] ++
          Markov.eraseProg (eraseAt base) [stick, sep] ++
          [R [eraseAt base, boundary] [backAt base, boundary]]) ++
        Markov.travelLeftProg (backAt base) [sep, stick, fuelSep] ++
        [R [debtAt base, backAt base] [doneAt base, stick]] := by
    simp only [succProg, cleanupProg, Markov.eraseProg, List.map_cons,
      List.map_nil, R, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]
  have hstep1 : Markov.Reaches (succProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate m stick ++ sep :: backAt base ::
          boundary :: suffix)))
      ([debtAt base] ++ backAt base :: (w ++ boundary :: suffix)) := by
    rw [hshape]
    have hsrc : (debtAt base :: (List.replicate k stick ++ fuelSep ::
        (List.replicate m stick ++ sep :: backAt base ::
          boundary :: suffix)))
        = [debtAt base] ++ (w ++ backAt base :: (boundary :: suffix)) := by
      rw [hwdef]; simp
    rw [hsrc]
    exact hmid
  refine hstep1.trans ?_
  -- exit step
  set T2 : Word Nat := w ++ boundary :: suffix with hT2
  have hT2_no : ∀ x : Nat, base ≤ x → x ∉ T2 := by
    intro x hx h
    rw [hT2] at h
    rcases List.mem_append.mp h with h | h
    · exact control_not_mem_data (le_trans hb hx) hw_data h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
      · exact below_not_mem hx hs h
  have habs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ backAt base → x ∉ debtAt base :: backAt base :: T2 := by
    intro x hx hxd hxb h
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact hxd h
    · exact hxb h
    · exact hT2_no x hx h
  have hstart := habs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide))
    (ctl_ne_ctl (by decide))
  have henter := habs _ (ctl_base_le base 4) (ctl_ne_ctl (by decide))
    (ctl_ne_ctl (by decide))
  have hseek := habs _ (ctl_base_le base 5) (ctl_ne_ctl (by decide))
    (ctl_ne_ctl (by decide))
  have herase := habs _ (ctl_base_le base 7) (ctl_ne_ctl (by decide))
    (ctl_ne_ctl (by decide))
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (debtAt base :: backAt base :: T2) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (debtAt base :: backAt base :: T2)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (debtAt base :: backAt base :: T2) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base] (debtAt base :: backAt base :: T2) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h5 : Markov.rewriteFirst? [seekAt base, stick]
      [stick, seekAt base] (debtAt base :: backAt base :: T2) = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have h6 : Markov.rewriteFirst? [seekAt base, sep]
      [stick, sep, eraseAt base] (debtAt base :: backAt base :: T2)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have h7 : Markov.rewriteFirst? [seekAt base, boundary]
      [stick, sep, backAt base, boundary]
      (debtAt base :: backAt base :: T2) = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have h8 : Markov.rewriteFirst? [eraseAt base, stick]
      [eraseAt base] (debtAt base :: backAt base :: T2) = none :=
    Markov.rewriteFirst?_not_mem _ (x := eraseAt base) (by simp) _ herase
  have h9 : Markov.rewriteFirst? [eraseAt base, sep]
      [eraseAt base] (debtAt base :: backAt base :: T2) = none :=
    Markov.rewriteFirst?_not_mem _ (x := eraseAt base) (by simp) _ herase
  have h10 : Markov.rewriteFirst? [eraseAt base, boundary]
      [backAt base, boundary] (debtAt base :: backAt base :: T2) = none :=
    Markov.rewriteFirst?_not_mem _ (x := eraseAt base) (by simp) _ herase
  have hpre1 : ∀ a : Nat, IsDataLetter a →
      Markov.rewriteFirst? [a, backAt base] [backAt base, a]
        (debtAt base :: backAt base :: T2) = none := by
    intro a ha
    have hkey := Markov.rewriteFirst?_pre1 (M := backAt base) (a := a)
      (b := debtAt base) [] [backAt base, a]
      (fun h => control_ne_data (backAt_ge hb) ha h)
      (fun h => ctl_ne_ctl (by decide) h)
      [] T2 (by simp) (hT2_no _ (ctl_base_le base 6))
    have hcond : ¬ (a = debtAt base ∧
        Markov.startsWith ([] : Word Nat) T2 = true) := by
      rintro ⟨h, -⟩
      exact control_ne_data (debtAt_ge hb) ha h.symm
    simpa [hcond] using hkey
  have h11 := hpre1 sep dataLetter_sep
  have h12 := hpre1 stick dataLetter_stick
  have h13 := hpre1 fuelSep dataLetter_fuelSep
  have h14 : Markov.rewriteFirst? [debtAt base, backAt base]
      [doneAt base, stick] (debtAt base :: backAt base :: T2)
      = some (doneAt base :: stick :: T2) := by
    have hrest : debtAt base ∉ backAt base :: T2 := by
      intro h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact ctl_ne_ctl (by decide) h
      · exact hT2_no _ (ctl_base_le base 3) h
    rw [Markov.rewriteFirst?_anchor _ _ hrest]
    simp [Markov.startsWith]
  have hexit : Markov.step (succProg base)
      ([debtAt base] ++ backAt base :: (w ++ boundary :: suffix))
      = .next (doneAt base :: stick :: T2) := by
    have hw3 : ([debtAt base] ++ backAt base :: (w ++ boundary :: suffix))
        = debtAt base :: backAt base :: T2 := by
      rw [hT2]; simp
    rw [hw3]
    simp only [succProg, commonProg, Markov.travelProg,
      Markov.travelLeftProg, List.map_cons, List.map_nil, cleanupProg,
      List.append_nil, List.cons_append, List.nil_append, Markov.step,
      R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, Bool.false_eq_true, if_false]
  refine Markov.Reaches.head hexit ?_
  have hfin : unitWord (doneAt base) (k + 1) [m] suffix
      = doneAt base :: stick :: T2 := by
    rw [hT2, hwdef]
    simp [unitWord, List.replicate_succ, encList, List.append_assoc]
  rw [hfin]
  exact .refl _

/-- Success trajectory of `succProg` on positive fuel: output `[v.headI + 1]`
with fuel preserved. -/
theorem succ_success (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (succProg base)
      (unitWord (startAt base) (k + 1) v suffix)
      (unitWord (doneAt base) (k + 1) [v.headI + 1] suffix) := by
  have hSTAIL : succProg base
      = commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
        ([R [enterAt base, fuelSep] [fuelSep, seekAt base]] ++
          Markov.travelProg (seekAt base) [stick] ++
          [ R [seekAt base, sep] [stick, sep, eraseAt base]
          , R [seekAt base, boundary] [stick, sep, backAt base, boundary]
          , R [eraseAt base, stick] [eraseAt base]
          , R [eraseAt base, sep] [eraseAt base]
          , R [eraseAt base, boundary] [backAt base, boundary] ] ++
          Markov.travelLeftProg (backAt base) [sep, stick, fuelSep] ++
          [R [debtAt base, backAt base] [doneAt base, stick]] ++
          cleanupProg base) := by
    simp only [succProg, List.append_assoc]
  have hentry : Markov.step (succProg base)
      (unitWord (startAt base) (k + 1) v suffix)
      = .next (debtAt base :: enterAt base :: (List.replicate k stick ++
          fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
    rw [hSTAIL, List.append_assoc]
    exact common_entry_step base k hb v suffix hs _
  refine Markov.Reaches.head hentry ?_
  have htravel : Markov.Reaches (succProg base)
      (debtAt base :: enterAt base :: (List.replicate k stick ++
        fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      (debtAt base :: (List.replicate k stick ++ enterAt base ::
        fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
    rw [hSTAIL]
    exact enter_travel_reaches base k hb v suffix hs _
      (succTail_rhsAvoids_startAt base hb)
  refine htravel.trans ?_
  refine Markov.Reaches.head (succ_cross base k hb v suffix hs) ?_
  cases v with
  | nil =>
      have e1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
          seekAt base :: (encList stick sep [] ++ boundary :: suffix)))
          = (debtAt base :: (List.replicate k stick ++ fuelSep ::
              seekAt base :: boundary :: suffix)) := by
        simp [encList]
      rw [e1]
      refine Markov.Reaches.head (succ_nilCase base k hb suffix hs) ?_
      have e2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
          stick :: sep :: backAt base :: boundary :: suffix))
          = (debtAt base :: (List.replicate k stick ++ fuelSep ::
              (List.replicate 1 stick ++ sep :: backAt base ::
                boundary :: suffix))) := by
        simp
      rw [e2]
      exact succ_back_and_exit base k 1 hb suffix hs
  | cons n rest =>
      have c1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
          seekAt base :: (encList stick sep (n :: rest) ++
            boundary :: suffix)))
          = (debtAt base :: (List.replicate k stick ++ fuelSep ::
              seekAt base :: (List.replicate n stick ++ sep ::
                (encList stick sep rest ++ boundary :: suffix)))) := by
        simp [encList, List.append_assoc]
      rw [c1]
      refine (succ_seek_travel base k n hb rest suffix hs).trans ?_
      refine Markov.Reaches.head
        (succ_addStick base k n hb rest suffix hs) ?_
      refine (succ_erase base k n hb rest suffix hs).trans ?_
      refine Markov.Reaches.head (succ_turn base k n hb suffix hs) ?_
      have c2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
          (List.replicate n stick ++ stick :: sep :: backAt base ::
            boundary :: suffix)))
          = (debtAt base :: (List.replicate k stick ++ fuelSep ::
              (List.replicate (n + 1) stick ++ sep :: backAt base ::
                boundary :: suffix))) := by
        simp [List.replicate_succ', List.append_assoc]
      rw [c2]
      exact succ_back_and_exit base k (n + 1) hb suffix hs

/-- **`UnitCorrectAt` for `succ`.** -/
theorem succ_correct (base : Nat) (hb : firstBase ≤ base) :
    UnitCorrectAt base .succ := by
  constructor
  · intro k v w suffix hs he
    cases k with
    | zero => simp [evalb] at he
    | succ k =>
        have hw : w = [v.headI + 1] := by
          simpa [evalb] using he.symm
        subst hw
        exact succ_success base k hb v suffix hs
  · intro k v suffix hs he
    cases k with
    | succ k => simp [evalb] at he
    | zero =>
        refine ⟨failAt base :: fuelSep ::
          (encList stick sep v ++ boundary :: suffix), ?_, rfl⟩
        refine Markov.Reaches.single ?_
        show Markov.step (succProg base)
          (unitWord (startAt base) 0 v suffix)
          = .next (failAt base :: fuelSep ::
              (encList stick sep v ++ boundary :: suffix))
        have hprog : succProg base = commonProg base ++
            (Markov.travelProg (enterAt base) [stick] ++
              ([R [enterAt base, fuelSep] [fuelSep, seekAt base]] ++
                Markov.travelProg (seekAt base) [stick] ++
                [ R [seekAt base, sep] [stick, sep, eraseAt base]
                , R [seekAt base, boundary]
                    [stick, sep, backAt base, boundary]
                , R [eraseAt base, stick] [eraseAt base]
                , R [eraseAt base, sep] [eraseAt base]
                , R [eraseAt base, boundary] [backAt base, boundary] ] ++
                Markov.travelLeftProg (backAt base) [sep, stick, fuelSep] ++
                [R [debtAt base, backAt base] [doneAt base, stick]] ++
                cleanupProg base)) := by
          simp only [succProg, List.append_assoc]
        rw [hprog]
        exact common_fail_step base hb v suffix hs _

/-! ## `UnitCorrectAt` for `tail`

Simpler than `succ`: after the cross, `seek` *erases* the head entry's
sticks (`eraseProg (seekAt base) [stick]`), `[seek,sep]` drops the entry
separator and turns into `back` (or `[seek,⊣]` for `v = []`); both paths
merge at the back-travel over `[⊢, I]` and the shared exit. -/

theorem tailTail_rhsAvoids_startAt (base : Nat) (hb : firstBase ≤ base) :
    Markov.RhsAvoids [startAt base]
      ([R [enterAt base, fuelSep] [fuelSep, seekAt base]
       ,R [seekAt base, stick] [seekAt base]
       ,R [seekAt base, sep] [backAt base]
       ,R [seekAt base, boundary] [backAt base, boundary]] ++
        Markov.travelLeftProg (backAt base) [fuelSep, stick] ++
        [R [debtAt base, backAt base] [doneAt base, stick]] ++
        cleanupProg base) := by
  have key : ∀ y ∈ [stick, fuelSep, boundary, seekAt base, backAt base,
      doneAt base], startAt base ≠ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact control_ne_data (startAt_ge hb) dataLetter_stick
    · exact control_ne_data (startAt_ge hb) dataLetter_fuelSep
    · exact control_ne_data (startAt_ge hb) dataLetter_boundary
    · exact ctl_ne_ctl (by decide)
    · exact ctl_ne_ctl (by decide)
    · exact ctl_ne_ctl (by decide)
  intro r hr M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rw [hM]
  simp only [cleanupProg, List.append_nil, Markov.travelLeftProg,
    List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl | rfl | rfl) | (rfl | rfl)) | rfl <;>
    simp only [R_rhs, List.mem_cons, List.not_mem_nil, or_false] <;>
    intro h <;>
    first
      | (rcases h with h | h <;> exact key _ (by simp) h)
      | exact key _ (by simp) h

/-- Phase 3a for `tail`: identical cross rule, over `tailProg`. -/
theorem tail_cross (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (tailProg base)
      (debtAt base :: (List.replicate k stick ++ enterAt base ::
        fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      = .next (debtAt base :: (List.replicate k stick ++ fuelSep ::
          seekAt base :: (encList stick sep v ++ boundary :: suffix))) := by
  set L := debtAt base :: List.replicate k stick with hL
  set T := encList stick sep v ++ boundary :: suffix with hT
  have hT_data : ∀ x : Nat, base ≤ x → x ∉ T := by
    intro x hx h
    rw [hT] at h
    rcases List.mem_append.mp h with h | h
    · exact control_not_mem_encList (le_trans hb hx) v h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
      · exact below_not_mem hx hs h
  have hword_abs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ enterAt base → x ∉ L ++ enterAt base :: fuelSep :: T := by
    intro x hx hxd hxe h
    rcases List.mem_append.mp h with h | h
    · rw [hL] at h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact hxd h
      · exact control_not_mem_replicate (le_trans hb hx) k h
    · simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact hxe h
      · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
      · exact hT_data _ hx h
  have hstart : startAt base ∉ L ++ enterAt base :: fuelSep :: T :=
    hword_abs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide))
      (ctl_ne_ctl (by decide))
  have henter_L : enterAt base ∉ L := by
    rw [hL]
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact ctl_ne_ctl (by decide) h
    · exact control_not_mem_replicate (enterAt_ge hb) k h
  have henter_rest : enterAt base ∉ fuelSep :: T := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep h
    · exact hT_data _ (ctl_base_le base 4) h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (L ++ enterAt base :: fuelSep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (L ++ enterAt base :: fuelSep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (L ++ enterAt base :: fuelSep :: T) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L henter_L,
      Markov.rewriteFirst?_anchor _ _ henter_rest]
    have : ¬ (stick = fuelSep) := by decide
    simp [Markov.startsWith, this]
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base] (L ++ enterAt base :: fuelSep :: T)
      = some (L ++ fuelSep :: seekAt base :: T) := by
    rw [Markov.rewriteFirst?_skip _ _ L henter_L,
      Markov.rewriteFirst?_anchor _ _ henter_rest]
    simp [Markov.startsWith]
  have hw1 : (debtAt base :: (List.replicate k stick ++ enterAt base ::
      fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      = L ++ enterAt base :: fuelSep :: T := by
    rw [hL, hT]; simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      seekAt base :: (encList stick sep v ++ boundary :: suffix)))
      = L ++ fuelSep :: seekAt base :: T := by
    rw [hL, hT]; simp
  rw [hw1, hw2]
  simp only [tailProg, commonProg, Markov.travelProg, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, Bool.false_eq_true, if_false]

/-- Phase 3b for `tail`: `seek` erases the head entry's sticks. -/
theorem tail_seek_erase (base k n : Nat) (hb : firstBase ≤ base)
    (rest : List Nat) (suffix : Word Nat)
    (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (tailProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        seekAt base :: (List.replicate n stick ++ sep ::
          (encList stick sep rest ++ boundary :: suffix))))
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        seekAt base :: sep ::
          (encList stick sep rest ++ boundary :: suffix))) := by
  have hloc := Markov.erase_reaches_gen (M := seekAt base) (T := [stick])
    (List.replicate n stick)
    (debtAt base :: (List.replicate k stick ++ [fuelSep]))
    (sep :: (encList stick sep rest ++ boundary :: suffix))
    (by
      intro h
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at h
      rcases h with h | h | h
      · exact ctl_ne_ctl (by decide) h
      · exact control_not_mem_replicate (seekAt_ge hb) k h
      · exact control_ne_data (seekAt_ge hb) dataLetter_fuelSep h)
    (by
      intro h
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with h | h | h | h
      · exact control_ne_data (seekAt_ge hb) dataLetter_sep h
      · exact control_not_mem_encList (seekAt_ge hb) rest h
      · exact control_ne_data (seekAt_ge hb) dataLetter_boundary h
      · exact below_not_mem (ctl_base_le base 5) hs h)
    (control_not_mem_replicate (seekAt_ge hb) n)
    (fun a ha => by rw [List.eq_of_mem_replicate ha]; simp)
  have hword : ∀ M ∈ [startAt base, enterAt base],
      M ∉ (debtAt base :: (List.replicate k stick ++ [fuelSep])) ++
        (seekAt base :: (List.replicate n stick ++
          sep :: (encList stick sep rest ++ boundary :: suffix))) := by
    intro M hM h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    have disp : ∀ x : Nat, x ≠ debtAt base → x ≠ seekAt base →
        base ≤ x →
        x ∈ (debtAt base :: (List.replicate k stick ++ [fuelSep])) ++
          (seekAt base :: (List.replicate n stick ++
            sep :: (encList stick sep rest ++ boundary :: suffix))) →
        False := by
      intro x hxd hxs hx hh
      rcases List.mem_append.mp hh with hh | hh
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hh
        rcases hh with hh | hh | hh
        · exact hxd hh
        · exact control_not_mem_replicate (le_trans hb hx) k hh
        · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep hh
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hh
        rcases hh with hh | hh | hh | hh | hh | hh
        · exact hxs hh
        · exact control_not_mem_replicate (le_trans hb hx) n hh
        · exact control_ne_data (le_trans hb hx) dataLetter_sep hh
        · exact control_not_mem_encList (le_trans hb hx) rest hh
        · exact control_ne_data (le_trans hb hx) dataLetter_boundary hh
        · exact below_not_mem hx hs hh
    rcases hM with hM | hM <;> rw [hM] at h
    · exact disp _ (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
        (ctl_base_le base 0) h
    · exact disp _ (ctl_ne_ctl (by decide)) (ctl_ne_ctl (by decide))
        (ctl_base_le base 4) h
  have hq : Markov.RhsAvoids [startAt base, enterAt base]
      (Markov.eraseProg (seekAt base) [stick]) := by
    intro r hr M hM
    simp only [Markov.eraseProg, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    subst hr
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro h
    rcases hM with hM | hM <;> rw [hM] at h
    · exact ctl_ne_ctl (by decide) h
    · exact ctl_ne_ctl (by decide) h
  have hmid := Markov.reaches_middle_of_pinnedBy
    (s := [R [seekAt base, sep] [backAt base]
          ,R [seekAt base, boundary] [backAt base, boundary]] ++
        (Markov.travelLeftProg (backAt base) [fuelSep, stick] ++
          [R [debtAt base, backAt base] [doneAt base, stick]]))
    (succPrefix_pinned base) hword hq hloc
  have hshape : tailProg base
      = (commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
          [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) ++
        Markov.eraseProg (seekAt base) [stick] ++
        ([R [seekAt base, sep] [backAt base]
         ,R [seekAt base, boundary] [backAt base, boundary]] ++
          (Markov.travelLeftProg (backAt base) [fuelSep, stick] ++
            [R [debtAt base, backAt base] [doneAt base, stick]])) := by
    simp only [tailProg, cleanupProg, Markov.eraseProg, List.map_cons,
      List.map_nil, R, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [hshape]
  have hw1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      seekAt base :: (List.replicate n stick ++ sep ::
        (encList stick sep rest ++ boundary :: suffix))))
      = (debtAt base :: (List.replicate k stick ++ [fuelSep])) ++
        (seekAt base :: (List.replicate n stick ++
          sep :: (encList stick sep rest ++ boundary :: suffix))) := by
    simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      seekAt base :: sep ::
        (encList stick sep rest ++ boundary :: suffix)))
      = (debtAt base :: (List.replicate k stick ++ [fuelSep])) ++
        (seekAt base :: (sep ::
          (encList stick sep rest ++ boundary :: suffix))) := by
    simp
  rw [hw1, hw2]
  exact hmid

/-- Phase 3c (cons branch): `[seek,sep]` drops the entry separator. -/
theorem tail_dropSep (base k : Nat) (hb : firstBase ≤ base)
    (rest : List Nat) (suffix : Word Nat)
    (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (tailProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        seekAt base :: sep ::
          (encList stick sep rest ++ boundary :: suffix)))
      = .next (debtAt base :: (List.replicate k stick ++ fuelSep ::
          backAt base :: (encList stick sep rest ++ boundary :: suffix))) := by
  set L := debtAt base :: (List.replicate k stick ++ [fuelSep]) with hL
  set T := encList stick sep rest ++ boundary :: suffix with hT
  have hT_no : ∀ x : Nat, base ≤ x → x ∉ T := by
    intro x hx h
    rw [hT] at h
    rcases List.mem_append.mp h with h | h
    · exact control_not_mem_encList (le_trans hb hx) rest h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
      · exact below_not_mem hx hs h
  have hL_no : ∀ x : Nat, base ≤ x → x ≠ debtAt base → x ∉ L := by
    intro x hx hxd h
    rw [hL] at h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h
    · exact hxd h
    · exact control_not_mem_replicate (le_trans hb hx) k h
    · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
  have habs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ seekAt base → x ∉ L ++ seekAt base :: sep :: T := by
    intro x hx hxd hxs h
    rcases List.mem_append.mp h with h | h
    · exact hL_no x hx hxd h
    · simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact hxs h
      · exact control_ne_data (le_trans hb hx) dataLetter_sep h
      · exact hT_no x hx h
  have hstart : startAt base ∉ L ++ seekAt base :: sep :: T :=
    habs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide))
      (ctl_ne_ctl (by decide))
  have henter : enterAt base ∉ L ++ seekAt base :: sep :: T :=
    habs _ (ctl_base_le base 4) (ctl_ne_ctl (by decide))
      (ctl_ne_ctl (by decide))
  have hseek_L : seekAt base ∉ L :=
    hL_no _ (ctl_base_le base 5) (ctl_ne_ctl (by decide))
  have hseek_rest : seekAt base ∉ sep :: T := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact control_ne_data (seekAt_ge hb) dataLetter_sep h
    · exact hT_no _ (ctl_base_le base 5) h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (L ++ seekAt base :: sep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base] (L ++ seekAt base :: sep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (L ++ seekAt base :: sep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base] (L ++ seekAt base :: sep :: T) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h5 : Markov.rewriteFirst? [seekAt base, stick]
      [seekAt base] (L ++ seekAt base :: sep :: T) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    have : ¬ (stick = sep) := by decide
    simp [Markov.startsWith, this]
  have h6 : Markov.rewriteFirst? [seekAt base, sep]
      [backAt base] (L ++ seekAt base :: sep :: T)
      = some (L ++ backAt base :: T) := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    simp [Markov.startsWith]
  have hw1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      seekAt base :: sep :: (encList stick sep rest ++ boundary :: suffix)))
      = L ++ seekAt base :: sep :: T := by
    rw [hL, hT]; simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      backAt base :: (encList stick sep rest ++ boundary :: suffix)))
      = L ++ backAt base :: T := by
    rw [hL, hT]; simp
  rw [hw1, hw2]
  simp only [tailProg, commonProg, Markov.travelProg, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, h5, h6,
    Bool.false_eq_true, if_false]

/-- Phase 3c (nil branch): `[seek,⊣]` turns directly. -/
theorem tail_nilCase (base k : Nat) (hb : firstBase ≤ base)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.step (tailProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        seekAt base :: boundary :: suffix))
      = .next (debtAt base :: (List.replicate k stick ++ fuelSep ::
          backAt base :: boundary :: suffix)) := by
  set L := debtAt base :: (List.replicate k stick ++ [fuelSep]) with hL
  have hL_no : ∀ x : Nat, base ≤ x → x ≠ debtAt base → x ∉ L := by
    intro x hx hxd h
    rw [hL] at h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h
    · exact hxd h
    · exact control_not_mem_replicate (le_trans hb hx) k h
    · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
  have hrest_no : ∀ x : Nat, base ≤ x → x ≠ seekAt base →
      x ∉ seekAt base :: boundary :: suffix := by
    intro x hx hxs h
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact hxs h
    · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
    · exact below_not_mem hx hs h
  have habs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ seekAt base → x ∉ L ++ seekAt base :: boundary :: suffix := by
    intro x hx hxd hxs h
    rcases List.mem_append.mp h with h | h
    · exact hL_no x hx hxd h
    · exact hrest_no x hx hxs h
  have hstart : startAt base ∉ L ++ seekAt base :: boundary :: suffix :=
    habs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide))
      (ctl_ne_ctl (by decide))
  have henter : enterAt base ∉ L ++ seekAt base :: boundary :: suffix :=
    habs _ (ctl_base_le base 4) (ctl_ne_ctl (by decide))
      (ctl_ne_ctl (by decide))
  have hseek_L : seekAt base ∉ L :=
    hL_no _ (ctl_base_le base 5) (ctl_ne_ctl (by decide))
  have hseek_rest : seekAt base ∉ boundary :: suffix := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · exact control_ne_data (seekAt_ge hb) dataLetter_boundary h
    · exact below_not_mem (ctl_base_le base 5) hs h
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep] (L ++ seekAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base]
      (L ++ seekAt base :: boundary :: suffix) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base] (L ++ seekAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base] (L ++ seekAt base :: boundary :: suffix)
      = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h5 : Markov.rewriteFirst? [seekAt base, stick]
      [seekAt base] (L ++ seekAt base :: boundary :: suffix) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    have : ¬ (stick = boundary) := by decide
    simp [Markov.startsWith, this]
  have h6 : Markov.rewriteFirst? [seekAt base, sep]
      [backAt base] (L ++ seekAt base :: boundary :: suffix) = none := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    have : ¬ (sep = boundary) := by decide
    simp [Markov.startsWith, this]
  have h7 : Markov.rewriteFirst? [seekAt base, boundary]
      [backAt base, boundary] (L ++ seekAt base :: boundary :: suffix)
      = some (L ++ backAt base :: boundary :: suffix) := by
    rw [Markov.rewriteFirst?_skip _ _ L hseek_L,
      Markov.rewriteFirst?_anchor _ _ hseek_rest]
    simp [Markov.startsWith]
  have hw1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      seekAt base :: boundary :: suffix))
      = L ++ seekAt base :: boundary :: suffix := by
    rw [hL]; simp
  have hw2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
      backAt base :: boundary :: suffix))
      = L ++ backAt base :: boundary :: suffix := by
    rw [hL]; simp
  rw [hw1, hw2]
  simp only [tailProg, commonProg, Markov.travelProg, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Markov.step,
    R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, h5, h6, h7,
    Bool.false_eq_true, if_false]

/-- Phases 4–5 for `tail`: `back` crosses `⊢` and the fuel, then the exit
rule restores the parked stick.  Both value paths merge here with
`rest' = v.tail`. -/
theorem tail_back_and_exit (base k : Nat) (hb : firstBase ≤ base)
    (rest' : List Nat) (suffix : Word Nat)
    (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (tailProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        backAt base :: (encList stick sep rest' ++ boundary :: suffix)))
      (unitWord (doneAt base) (k + 1) rest' suffix) := by
  set w : Word Nat := List.replicate k stick ++ [fuelSep] with hwdef
  set T2 : Word Nat := encList stick sep rest' ++ boundary :: suffix
    with hT2
  have hT2_no : ∀ x : Nat, base ≤ x → x ∉ T2 := by
    intro x hx h
    rw [hT2] at h
    rcases List.mem_append.mp h with h | h
    · exact control_not_mem_encList (le_trans hb hx) rest' h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact control_ne_data (le_trans hb hx) dataLetter_boundary h
      · exact below_not_mem hx hs h
  have hloc := Markov.travelLeft_reaches_gen (M := backAt base)
    (T := [fuelSep, stick])
    (by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact control_ne_data (backAt_ge hb) dataLetter_fuelSep h
      · exact control_ne_data (backAt_ge hb) dataLetter_stick h)
    w [debtAt base] T2
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => ctl_ne_ctl (by decide) h)
    (hT2_no _ (ctl_base_le base 6))
    (by
      intro h
      rw [hwdef] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with h | h
      · exact control_not_mem_replicate (backAt_ge hb) k h
      · exact control_ne_data (backAt_ge hb) dataLetter_fuelSep h)
    (by
      intro a ha
      rw [hwdef] at ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with ha | ha
      · rw [List.eq_of_mem_replicate ha]; simp
      · rw [ha]; simp)
  have hword : ∀ M ∈ [startAt base, enterAt base, seekAt base],
      M ∉ [debtAt base] ++ (w ++ backAt base :: T2) := by
    intro M hM h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    have hM3 : M ≠ debtAt base ∧ M ≠ backAt base ∧ base ≤ M := by
      rcases hM with hM | hM | hM <;> rw [hM] <;>
        exact ⟨ctl_ne_ctl (by decide), ctl_ne_ctl (by decide), by
          first
            | exact ctl_base_le base 0
            | exact ctl_base_le base 4
            | exact ctl_base_le base 5⟩
    obtain ⟨hMd, hMb, hMge⟩ := hM3
    rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact hMd h
    · rcases List.mem_append.mp h with h | h
      · rw [hwdef] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at h
        rcases h with h | h
        · exact control_not_mem_replicate (le_trans hb hMge) k h
        · exact control_ne_data (le_trans hb hMge) dataLetter_fuelSep h
      · simp only [List.mem_cons] at h
        rcases h with h | h
        · exact hMb h
        · exact hT2_no _ hMge h
  have hq : Markov.RhsAvoids [startAt base, enterAt base, seekAt base]
      (Markov.travelLeftProg (backAt base) [fuelSep, stick]) := by
    intro r hr M hM
    simp only [Markov.travelLeftProg, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    have key : ∀ y ∈ [backAt base, fuelSep, stick], M ≠ y := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hM with hM | hM | hM <;> rw [hM] <;>
        rcases hy with rfl | rfl | rfl <;>
        first
          | exact ctl_ne_ctl (by decide)
          | exact control_ne_data (startAt_ge hb) dataLetter_fuelSep
          | exact control_ne_data (startAt_ge hb) dataLetter_stick
          | exact control_ne_data (enterAt_ge hb) dataLetter_fuelSep
          | exact control_ne_data (enterAt_ge hb) dataLetter_stick
          | exact control_ne_data (seekAt_ge hb) dataLetter_fuelSep
          | exact control_ne_data (seekAt_ge hb) dataLetter_stick
    rcases hr with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
      intro h <;> rcases h with h | h <;>
      exact key _ (by simp) h
  have hpin : Markov.PinnedBy [startAt base, enterAt base, seekAt base]
      ((commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
          [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) ++
        Markov.eraseProg (seekAt base) [stick] ++
        [R [seekAt base, sep] [backAt base]
        ,R [seekAt base, boundary] [backAt base, boundary]]) := by
    intro r hr
    have hmem : r = R [startAt base, fuelSep] [failAt base, fuelSep] ∨
        r = R [startAt base, stick] [debtAt base, enterAt base] ∨
        r = R [enterAt base, stick] [stick, enterAt base] ∨
        r = R [enterAt base, fuelSep] [fuelSep, seekAt base] ∨
        r = R [seekAt base, stick] [seekAt base] ∨
        r = R [seekAt base, sep] [backAt base] ∨
        r = R [seekAt base, boundary] [backAt base, boundary] := by
      simpa [commonProg, Markov.travelProg, Markov.eraseProg, R,
        List.append_assoc, or_assoc] using hr
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨startAt base, by simp, by simp⟩
    · exact ⟨startAt base, by simp, by simp⟩
    · exact ⟨enterAt base, by simp, by simp⟩
    · exact ⟨enterAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
    · exact ⟨seekAt base, by simp, by simp⟩
  have hmid := Markov.reaches_middle_of_pinnedBy
    (s := [R [debtAt base, backAt base] [doneAt base, stick]])
    hpin hword hq hloc
  have hshape : tailProg base
      = ((commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
            [R [enterAt base, fuelSep] [fuelSep, seekAt base]]) ++
          Markov.eraseProg (seekAt base) [stick] ++
          [R [seekAt base, sep] [backAt base]
          ,R [seekAt base, boundary] [backAt base, boundary]]) ++
        Markov.travelLeftProg (backAt base) [fuelSep, stick] ++
        [R [debtAt base, backAt base] [doneAt base, stick]] := by
    simp only [tailProg, cleanupProg, Markov.eraseProg, List.map_cons,
      List.map_nil, R, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]
  have hstep1 : Markov.Reaches (tailProg base)
      (debtAt base :: (List.replicate k stick ++ fuelSep ::
        backAt base :: (encList stick sep rest' ++ boundary :: suffix)))
      ([debtAt base] ++ backAt base :: (w ++ T2)) := by
    rw [hshape]
    have hsrc : (debtAt base :: (List.replicate k stick ++ fuelSep ::
        backAt base :: (encList stick sep rest' ++ boundary :: suffix)))
        = [debtAt base] ++ (w ++ backAt base :: T2) := by
      rw [hwdef, hT2]; simp
    rw [hsrc]
    exact hmid
  refine hstep1.trans ?_
  have habs : ∀ x : Nat, base ≤ x → x ≠ debtAt base →
      x ≠ backAt base → x ∉ debtAt base :: backAt base :: (w ++ T2) := by
    intro x hx hxd hxb h
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact hxd h
    · exact hxb h
    · rcases List.mem_append.mp h with h | h
      · rw [hwdef] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at h
        rcases h with h | h
        · exact control_not_mem_replicate (le_trans hb hx) k h
        · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
      · exact hT2_no x hx h
  have hstart := habs _ (ctl_base_le base 0) (ctl_ne_ctl (by decide))
    (ctl_ne_ctl (by decide))
  have henter := habs _ (ctl_base_le base 4) (ctl_ne_ctl (by decide))
    (ctl_ne_ctl (by decide))
  have hseek := habs _ (ctl_base_le base 5) (ctl_ne_ctl (by decide))
    (ctl_ne_ctl (by decide))
  have h1 : Markov.rewriteFirst? [startAt base, fuelSep]
      [failAt base, fuelSep]
      (debtAt base :: backAt base :: (w ++ T2)) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h2 : Markov.rewriteFirst? [startAt base, stick]
      [debtAt base, enterAt base]
      (debtAt base :: backAt base :: (w ++ T2)) = none :=
    Markov.rewriteFirst?_not_mem _ (x := startAt base) (by simp) _ hstart
  have h3 : Markov.rewriteFirst? [enterAt base, stick]
      [stick, enterAt base]
      (debtAt base :: backAt base :: (w ++ T2)) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h4 : Markov.rewriteFirst? [enterAt base, fuelSep]
      [fuelSep, seekAt base]
      (debtAt base :: backAt base :: (w ++ T2)) = none :=
    Markov.rewriteFirst?_not_mem _ (x := enterAt base) (by simp) _ henter
  have h5 : Markov.rewriteFirst? [seekAt base, stick]
      [seekAt base] (debtAt base :: backAt base :: (w ++ T2)) = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have h6 : Markov.rewriteFirst? [seekAt base, sep]
      [backAt base] (debtAt base :: backAt base :: (w ++ T2)) = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have h7 : Markov.rewriteFirst? [seekAt base, boundary]
      [backAt base, boundary]
      (debtAt base :: backAt base :: (w ++ T2)) = none :=
    Markov.rewriteFirst?_not_mem _ (x := seekAt base) (by simp) _ hseek
  have hwT2_no : ∀ x : Nat, base ≤ x → x ∉ w ++ T2 := by
    intro x hx h
    rcases List.mem_append.mp h with h | h
    · rw [hwdef] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with h | h
      · exact control_not_mem_replicate (le_trans hb hx) k h
      · exact control_ne_data (le_trans hb hx) dataLetter_fuelSep h
    · exact hT2_no x hx h
  have hpre1 : ∀ a : Nat, IsDataLetter a →
      Markov.rewriteFirst? [a, backAt base] [backAt base, a]
        (debtAt base :: backAt base :: (w ++ T2)) = none := by
    intro a ha
    have hkey := Markov.rewriteFirst?_pre1 (M := backAt base) (a := a)
      (b := debtAt base) [] [backAt base, a]
      (fun h => control_ne_data (backAt_ge hb) ha h)
      (fun h => ctl_ne_ctl (by decide) h)
      [] (w ++ T2) (by simp) (hwT2_no _ (ctl_base_le base 6))
    have hcond : ¬ (a = debtAt base ∧
        Markov.startsWith ([] : Word Nat) (w ++ T2) = true) := by
      rintro ⟨h, -⟩
      exact control_ne_data (debtAt_ge hb) ha h.symm
    simpa [hcond] using hkey
  have h8 := hpre1 fuelSep dataLetter_fuelSep
  have h9 := hpre1 stick dataLetter_stick
  have h10 : Markov.rewriteFirst? [debtAt base, backAt base]
      [doneAt base, stick] (debtAt base :: backAt base :: (w ++ T2))
      = some (doneAt base :: stick :: (w ++ T2)) := by
    have hrest : debtAt base ∉ backAt base :: (w ++ T2) := by
      intro h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · exact ctl_ne_ctl (by decide) h
      · exact hwT2_no _ (ctl_base_le base 3) h
    rw [Markov.rewriteFirst?_anchor _ _ hrest]
    simp [Markov.startsWith]
  have hexit : Markov.step (tailProg base)
      ([debtAt base] ++ backAt base :: (w ++ T2))
      = .next (doneAt base :: stick :: (w ++ T2)) := by
    have hw3 : ([debtAt base] ++ backAt base :: (w ++ T2))
        = debtAt base :: backAt base :: (w ++ T2) := by simp
    rw [hw3]
    simp only [tailProg, commonProg, Markov.travelProg,
      Markov.travelLeftProg, List.map_cons, List.map_nil, cleanupProg,
      List.append_nil, List.cons_append, List.nil_append, Markov.step,
      R_lhs, R_rhs, R_terminal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      Bool.false_eq_true, if_false]
  refine Markov.Reaches.head hexit ?_
  have hfin : unitWord (doneAt base) (k + 1) rest' suffix
      = doneAt base :: stick :: (w ++ T2) := by
    rw [hwdef, hT2]
    simp [unitWord, List.replicate_succ, List.append_assoc]
  rw [hfin]
  exact .refl _

/-- Success trajectory of `tailProg`: output `v.tail`, fuel preserved. -/
theorem tail_success (base k : Nat) (hb : firstBase ≤ base) (v : List Nat)
    (suffix : Word Nat) (hs : ∀ a ∈ suffix, a < base) :
    Markov.Reaches (tailProg base)
      (unitWord (startAt base) (k + 1) v suffix)
      (unitWord (doneAt base) (k + 1) v.tail suffix) := by
  have hSTAIL : tailProg base
      = commonProg base ++ Markov.travelProg (enterAt base) [stick] ++
        ([R [enterAt base, fuelSep] [fuelSep, seekAt base]
         ,R [seekAt base, stick] [seekAt base]
         ,R [seekAt base, sep] [backAt base]
         ,R [seekAt base, boundary] [backAt base, boundary]] ++
          Markov.travelLeftProg (backAt base) [fuelSep, stick] ++
          [R [debtAt base, backAt base] [doneAt base, stick]] ++
          cleanupProg base) := by
    simp only [tailProg, List.append_assoc]
  have hentry : Markov.step (tailProg base)
      (unitWord (startAt base) (k + 1) v suffix)
      = .next (debtAt base :: enterAt base :: (List.replicate k stick ++
          fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
    rw [hSTAIL, List.append_assoc]
    exact common_entry_step base k hb v suffix hs _
  refine Markov.Reaches.head hentry ?_
  have htravel : Markov.Reaches (tailProg base)
      (debtAt base :: enterAt base :: (List.replicate k stick ++
        fuelSep :: (encList stick sep v ++ boundary :: suffix)))
      (debtAt base :: (List.replicate k stick ++ enterAt base ::
        fuelSep :: (encList stick sep v ++ boundary :: suffix))) := by
    rw [hSTAIL]
    exact enter_travel_reaches base k hb v suffix hs _
      (tailTail_rhsAvoids_startAt base hb)
  refine htravel.trans ?_
  refine Markov.Reaches.head (tail_cross base k hb v suffix hs) ?_
  cases v with
  | nil =>
      have e1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
          seekAt base :: (encList stick sep [] ++ boundary :: suffix)))
          = (debtAt base :: (List.replicate k stick ++ fuelSep ::
              seekAt base :: boundary :: suffix)) := by
        simp [encList]
      rw [e1]
      refine Markov.Reaches.head (tail_nilCase base k hb suffix hs) ?_
      have e2 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
          backAt base :: boundary :: suffix))
          = (debtAt base :: (List.replicate k stick ++ fuelSep ::
              backAt base :: (encList stick sep [] ++
                boundary :: suffix))) := by
        simp [encList]
      rw [e2]
      exact tail_back_and_exit base k hb [] suffix hs
  | cons n rest =>
      have c1 : (debtAt base :: (List.replicate k stick ++ fuelSep ::
          seekAt base :: (encList stick sep (n :: rest) ++
            boundary :: suffix)))
          = (debtAt base :: (List.replicate k stick ++ fuelSep ::
              seekAt base :: (List.replicate n stick ++ sep ::
                (encList stick sep rest ++ boundary :: suffix)))) := by
        simp [encList, List.append_assoc]
      rw [c1]
      refine (tail_seek_erase base k n hb rest suffix hs).trans ?_
      refine Markov.Reaches.head (tail_dropSep base k hb rest suffix hs) ?_
      exact tail_back_and_exit base k hb rest suffix hs

/-- **`UnitCorrectAt` for `tail`.** -/
theorem tail_correct (base : Nat) (hb : firstBase ≤ base) :
    UnitCorrectAt base .tail := by
  constructor
  · intro k v w suffix hs he
    cases k with
    | zero => simp [evalb] at he
    | succ k =>
        have hw : w = v.tail := by
          simpa [evalb] using he.symm
        subst hw
        exact tail_success base k hb v suffix hs
  · intro k v suffix hs he
    cases k with
    | succ k => simp [evalb] at he
    | zero =>
        refine ⟨failAt base :: fuelSep ::
          (encList stick sep v ++ boundary :: suffix), ?_, rfl⟩
        refine Markov.Reaches.single ?_
        show Markov.step (tailProg base)
          (unitWord (startAt base) 0 v suffix)
          = .next (failAt base :: fuelSep ::
              (encList stick sep v ++ boundary :: suffix))
        have hprog : tailProg base = commonProg base ++
            (Markov.travelProg (enterAt base) [stick] ++
              ([R [enterAt base, fuelSep] [fuelSep, seekAt base]
               ,R [seekAt base, stick] [seekAt base]
               ,R [seekAt base, sep] [backAt base]
               ,R [seekAt base, boundary] [backAt base, boundary]] ++
                Markov.travelLeftProg (backAt base) [fuelSep, stick] ++
                [R [debtAt base, backAt base] [doneAt base, stick]] ++
                cleanupProg base)) := by
          simp only [tailProg, List.append_assoc]
        rw [hprog]
        exact common_fail_step base hb v suffix hs _

end ComputabilityEquivalence.MarkovCompiler.TotalUnit
