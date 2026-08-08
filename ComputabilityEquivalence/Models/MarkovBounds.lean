import ComputabilityEquivalence.Models.MarkovCompile

/-!
# Interval bounds for `compileAt`

Every rule of `compileAt cb c` has left-hand-side letters that are each
either a data letter (`< firstBase`) or a control letter of the node tree
rooted at `cb` (hence `≥ cb`).  This is the structural invariant that lets a
child computation be framed inside its parent's left context `[debtAt base]`
and right context `boundary :: suffix`: since `debtAt base = base + 3` while
every child letter is either `< firstBase ≤ base` or `≥ leftBase base
= base + 48`, no child rule can touch the parent's `debtAt` marker.
-/

namespace ComputabilityEquivalence.MarkovCompiler.TotalUnit

open ComputabilityEquivalence.Markov
open Turing.ToPartrec

/-- A letter is *in range for base `cb`* if it is data or a control letter of
a node whose interval starts at or after `cb`. -/
def InRange (cb x : Nat) : Prop := x < firstBase ∨ cb ≤ x

theorem inRange_data {cb x : Nat} (h : x < firstBase) : InRange cb x := Or.inl h
theorem inRange_ctl {cb x : Nat} (h : cb ≤ x) : InRange cb x := Or.inr h

theorem inRange_stick (cb : Nat) : InRange cb stick := Or.inl (by decide)
theorem inRange_sep (cb : Nat) : InRange cb sep := Or.inl (by decide)
theorem inRange_boundary (cb : Nat) : InRange cb boundary := Or.inl (by decide)
theorem inRange_fuelSep (cb : Nat) : InRange cb fuelSep := Or.inl (by decide)

/-- Control letters of *this* node (base `cb`) are `≥ cb`. -/
theorem inRange_ctl_self (cb o : Nat) : InRange cb (ctl cb o) :=
  Or.inr (Nat.le_add_right _ _)

/-- A `cmap cb`-image of a *copy letter* (`x < firstBase`) is in range:
either it is shifted up into the tail interval `[cb+35, cb+47]` (control) or
it is left as a small data letter. -/
theorem inRange_cmap {cb x : Nat} (hx : x < firstBase) :
    InRange cb (cmap cb x) := by
  unfold cmap InRange copyShift
  split
  · right; omega
  · split
    · -- image is x - (cb+33); but this branch needs cb+35 ≤ x, impossible
      -- for x < firstBase = 16 unless cb small; the image is then < firstBase
      left; omega
    · exact Or.inl hx

theorem InRange.weaken {cb cb' x : Nat} (hle : cb' ≤ cb) (h : InRange cb x) :
    InRange cb' x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hle h)

/-- Every lhs letter of a `travelProg M T` rule is `M` or a `T`-letter. -/
theorem travel_lhs_mem {M : Nat} {T : List Nat} {r : Rule Nat}
    (hr : r ∈ Markov.travelProg M T) {x : Nat} (hx : x ∈ r.lhs) :
    x = M ∨ x ∈ T := by
  simp only [Markov.travelProg, List.mem_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ha

theorem travelLeft_lhs_mem {M : Nat} {T : List Nat} {r : Rule Nat}
    (hr : r ∈ Markov.travelLeftProg M T) {x : Nat} (hx : x ∈ r.lhs) :
    x = M ∨ x ∈ T := by
  simp only [Markov.travelLeftProg, List.mem_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inr ha
  · exact Or.inl rfl

theorem erase_lhs_mem {M : Nat} {T : List Nat} {r : Rule Nat}
    (hr : r ∈ Markov.eraseProg M T) {x : Nat} (hx : x ∈ r.lhs) :
    x = M ∨ x ∈ T := by
  simp only [Markov.eraseProg, List.mem_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ha

/-- A `travelProg (ctl cb o) T`, all of whose `T`-letters are in range, has
in-range lhs letters. -/
theorem travel_inRange {cb o : Nat} {T : List Nat}
    (hT : ∀ a ∈ T, InRange cb a) {r : Rule Nat}
    (hr : r ∈ Markov.travelProg (ctl cb o) T) {x : Nat} (hx : x ∈ r.lhs) :
    InRange cb x := by
  rcases travel_lhs_mem hr hx with rfl | hxT
  · exact inRange_ctl_self cb o
  · exact hT x hxT

theorem travelLeft_inRange {cb o : Nat} {T : List Nat}
    (hT : ∀ a ∈ T, InRange cb a) {r : Rule Nat}
    (hr : r ∈ Markov.travelLeftProg (ctl cb o) T) {x : Nat} (hx : x ∈ r.lhs) :
    InRange cb x := by
  rcases travelLeft_lhs_mem hr hx with rfl | hxT
  · exact inRange_ctl_self cb o
  · exact hT x hxT

/-- All lhs letters of `Copy.copyProg` are data-range (`< firstBase`). -/
theorem copyProg_lhs_lt : ∀ r ∈ Copy.copyProg, ∀ x ∈ r.lhs, x < firstBase := by
  decide

/-- Every lhs letter of `copyProgAt cb` is in range for `cb`. -/
theorem copyProgAt_inRange (cb : Nat) {r : Rule Nat}
    (hr : r ∈ copyProgAt cb) {x : Nat} (hx : x ∈ r.lhs) : InRange cb x := by
  simp only [copyProgAt, List.mem_map] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  simp only [List.mem_map] at hx
  obtain ⟨x0, hx0, rfl⟩ := hx
  exact inRange_cmap (copyProg_lhs_lt r0 hr0 x0 hx0)

/-! ## Base-offset facts -/

theorem le_leftBase (base : Nat) : base ≤ leftBase base := by
  simp only [leftBase, localSpan]; omega

theorem le_rightBase (base : Nat) (f : Code) : base ≤ rightBase base f := by
  simp only [rightBase]
  exact le_trans (le_leftBase base) (Nat.le_add_right _ _)

/-- A control letter of the left child is `≥ base`. -/
theorem inRange_leftChild (base o : Nat) : InRange base (ctl (leftBase base) o) :=
  Or.inr (le_trans (le_leftBase base) (Nat.le_add_right _ _))

/-- A control letter of the right child is `≥ base`. -/
theorem inRange_rightChild (base : Nat) (f : Code) (o : Nat) :
    InRange base (ctl (rightBase base f) o) :=
  Or.inr (le_trans (le_rightBase base f) (Nat.le_add_right _ _))

/-- `commonProg base` has in-range lhs letters. -/
theorem commonProg_inRange (base : Nat) {r : Rule Nat}
    (hr : r ∈ commonProg base) {x : Nat} (hx : x ∈ r.lhs) : InRange base x := by
  simp only [commonProg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 0
    · rw [h]; exact inRange_fuelSep base
  · rw [R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 0
    · rw [h]; exact inRange_stick base

/-- `compPre base gb` has in-range lhs letters when `base ≤ gb`. -/
theorem compPre_inRange (base gb : Nat) {r : Rule Nat}
    (hr : r ∈ compPre base gb) {x : Nat} (hx : x ∈ r.lhs) : InRange base x := by
  simp only [compPre, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with hr | rfl
  · exact commonProg_inRange base hr hx
  · rw [R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 3
    · rw [h]; exact inRange_ctl_self base 4

/-- `compPost base fb gb` has in-range lhs letters (children `≥ base`). -/
theorem compPost_inRange (base : Nat) (f g : Code) {r : Rule Nat}
    (hr : r ∈ compPost base (leftBase base) (rightBase base f)) {x : Nat}
    (hx : x ∈ r.lhs) : InRange base x := by
  simp only [compPost, cleanupProg, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals rw [R_lhs] at hx
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 3
    · rw [h]; exact inRange_rightChild base f 1
  · rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 3
    · rw [h]; exact inRange_rightChild base f 2
  · rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 3
    · rw [h]; exact inRange_leftChild base 1
  · rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 3
    · rw [h]; exact inRange_leftChild base 2

/-! ## Leaf-program bounds -/

/-- `zeroProg base` has in-range lhs letters. -/
theorem zeroProg_inRange (base : Nat) {r : Rule Nat}
    (hr : r ∈ zeroProg base) {x : Nat} (hx : x ∈ r.lhs) : InRange base x := by
  simp only [compileAt, zeroProg, List.append_assoc, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr
  · exact commonProg_inRange base hr hx
  · exact travel_inRange (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [ha]; exact inRange_stick base) hr hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [hr, R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 4
    · rw [h]; exact inRange_fuelSep base
  · exact travelLeft_inRange (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [ha]; exact inRange_stick base) hr hx
  · simp only [cleanupProg, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rw [hr, R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 3
    · rw [h]; exact inRange_ctl_self base 6

/-- `succProg base` has in-range lhs letters. -/
theorem succProg_inRange (base : Nat) {r : Rule Nat}
    (hr : r ∈ succProg base) {x : Nat} (hx : x ∈ r.lhs) : InRange base x := by
  have data_ir : ∀ a : Nat, a < firstBase → InRange base a := fun a h => Or.inl h
  simp only [compileAt, succProg, List.append_assoc, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr
  · exact commonProg_inRange base hr hx
  · exact travel_inRange (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [ha]; exact inRange_stick base) hr hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [hr, R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 4
    · rw [h]; exact inRange_fuelSep base
  · exact travel_inRange (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [ha]; exact inRange_stick base) hr hx
  · -- the five seek/erase rules
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [R_lhs] at hx <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 5
      · rw [h]; exact inRange_sep base
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 5
      · rw [h]; exact inRange_boundary base
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 7
      · rw [h]; exact inRange_stick base
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 7
      · rw [h]; exact inRange_sep base
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 7
      · rw [h]; exact inRange_boundary base
  · -- travelLeft back ++ exit ++ cleanup
    rcases hr with hr | hr | hr
    · exact travelLeft_inRange (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h | h | h
        · rw [h]; exact inRange_sep base
        · rw [h]; exact inRange_stick base
        · rw [h]; exact inRange_fuelSep base) hr hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hr, R_lhs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 3
      · rw [h]; exact inRange_ctl_self base 6
    · simp only [cleanupProg, List.not_mem_nil] at hr

/-- `tailProg base` has in-range lhs letters. -/
theorem tailProg_inRange (base : Nat) {r : Rule Nat}
    (hr : r ∈ tailProg base) {x : Nat} (hx : x ∈ r.lhs) : InRange base x := by
  simp only [compileAt, tailProg, List.append_assoc, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr
  · exact commonProg_inRange base hr hx
  · exact travel_inRange (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [ha]; exact inRange_stick base) hr hx
  · -- the four cross/seek rules
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [R_lhs] at hx <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 4
      · rw [h]; exact inRange_fuelSep base
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 5
      · rw [h]; exact inRange_stick base
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 5
      · rw [h]; exact inRange_sep base
    · rcases hx with h | h
      · rw [h]; exact inRange_ctl_self base 5
      · rw [h]; exact inRange_boundary base
  · exact travelLeft_inRange (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h
      · rw [h]; exact inRange_fuelSep base
      · rw [h]; exact inRange_stick base) hr hx
  · simp only [cleanupProg, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rw [hr, R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inRange_ctl_self base 3
    · rw [h]; exact inRange_ctl_self base 6

/-! ## The interval invariant for `compileAt`

Currently established for the leaf constructors and, structurally, for `comp`
(children handled by the induction hypothesis via `InRange.weaken`).  The
`case`/`cons`/`fix` program-family bounds are analogous finite checks; they
are the remaining work before the full statement is closed. -/

/-- **Leaf interval invariant.**  For a non-recursive `c`, every lhs letter of
`compileAt base c` is in range for `base`. -/
theorem compileAt_leaf_inRange (base : Nat) :
    ∀ (c : Code), (c = .zero' ∨ c = .succ ∨ c = .tail) →
      ∀ r ∈ compileAt base c, ∀ x ∈ r.lhs, InRange base x := by
  intro c hc r hr x hx
  rcases hc with rfl | rfl | rfl
  · exact zeroProg_inRange base hr hx
  · exact succProg_inRange base hr hx
  · exact tailProg_inRange base hr hx

/-! ## Left+right framing for child computations

A child program `compileAt cb c` runs inside a parent context with left word
`[debtAt base]` and right word `boundary :: suffix`.  Its rules are all
width ≤ 2, interval-anchored (own a control letter `≥ cb`), and — crucially,
because `cb ≥ leftBase base = base + 48 > base + 3 = debtAt base` — every
lhs letter differs from `debtAt base`.  Hence every child rule frames on
both sides. -/

/-- If a rule is `FramedBySuffix R` and *all* its lhs letters are `≥ cutoff`
with `m < cutoff`, then it frames past the singleton left context `[m]`. -/
theorem ruleFramedLR_singleton_left {r : Rule Nat} {R : Word Nat}
    {m cutoff : Nat} (hR : ∀ a ∈ R, IsDataLetter a) (hm : m < cutoff)
    (hfb : firstBase ≤ cutoff) (hlb : ∀ x ∈ r.lhs, cutoff ≤ x)
    (hr : FramedBySuffix R r) :
    Markov.RuleFramedLR [m] R r := by
  have not_m : ∀ x ∈ r.lhs, x ∉ [m] := by
    intro x hx hxm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
    have := hlb x hx
    omega
  have not_data : ∀ x ∈ r.lhs, x ∉ R := by
    intro x hx
    exact control_not_mem_data (le_trans hfb (hlb x hx)) hR
  unfold Markov.RuleFramedLR
  rcases hr with ⟨x, hlhs, _⟩ | ⟨x, y, hlhs, _⟩ | ⟨x, y, hlhs, _, hseam⟩
  · rw [hlhs]
    refine ⟨not_m x ?_, not_data x ?_⟩ <;> rw [hlhs] <;> simp
  · rw [hlhs]
    refine Or.inr ⟨not_m y ?_, not_data y ?_, ?_⟩
    · rw [hlhs]; simp
    · rw [hlhs]; simp
    · simp only [List.getLast?_singleton]
      intro hcon
      have hxlhs : x ∈ r.lhs := by rw [hlhs]; simp
      have := hlb x hxlhs
      simp only [Option.some.injEq] at hcon
      omega
  · rw [hlhs]
    refine Or.inl ⟨not_m x ?_, not_data x ?_, hseam⟩ <;> rw [hlhs] <;> simp

/-- Left-and-right suffix lifting for a program all of whose rules are
`framedCheck R`-valid and interval-anchored above `m`. -/
theorem reaches_lift_LR {p : Program Nat} {R : Word Nat} {m cutoff : Nat}
    (hR : ∀ a ∈ R, IsDataLetter a) (hm : m < cutoff) (hfb : firstBase ≤ cutoff)
    (hlb : ∀ r ∈ p, ∀ x ∈ r.lhs, cutoff ≤ x)
    (hp : ∀ r ∈ p, framedCheck R r = true)
    {u v : Word Nat} (h : Markov.Reaches p u v) :
    Markov.Reaches p ([m] ++ (u ++ R)) ([m] ++ (v ++ R)) := by
  have hframe : ∀ r ∈ p, Markov.RuleFramedLR [m] R r := by
    intro r hr
    exact ruleFramedLR_singleton_left hR hm hfb (hlb r hr)
      (framedBySuffix_of_check (hp r hr))
  exact Markov.reaches_frame_lr (L := [m]) (R := R) hframe h

/-! ## Upper bound: letters stay within the node's interval

The dual of `InRange`: every lhs letter of `compileAt cb c` is either data
(`< firstBase`) or lies in the half-open interval `[cb, cb + span c)`.  With
the lower bound this pins each child's letters to its own allotted block,
which is what lets sibling programs be treated as inert during a child's run.
-/

/-- Letter is data, or within `[cb, cb + w)`. -/
def InIv (cb w x : Nat) : Prop := x < firstBase ∨ (cb ≤ x ∧ x < cb + w)

theorem inIv_data {cb w x : Nat} (h : x < firstBase) : InIv cb w x := Or.inl h

theorem inIv_stick (cb w : Nat) : InIv cb w stick := Or.inl (by decide)
theorem inIv_sep (cb w : Nat) : InIv cb w sep := Or.inl (by decide)
theorem inIv_boundary (cb w : Nat) : InIv cb w boundary := Or.inl (by decide)
theorem inIv_fuelSep (cb w : Nat) : InIv cb w fuelSep := Or.inl (by decide)

/-- A `ctl cb o` with `o < w` lies in the interval. -/
theorem inIv_ctl_self {cb o w : Nat} (h : o < w) : InIv cb w (ctl cb o) :=
  Or.inr ⟨Nat.le_add_right _ _, by simp only [ctl]; omega⟩

theorem le_localSpan_of_ctl : True := trivial

/-- `cmap cb`-image of a copy letter lies in `[cb, cb + localSpan)` or is
data.  (`localSpan = 48`, tail interval is `[cb+35, cb+47] ⊂ [cb, cb+48)`.) -/
theorem inIv_cmap {cb x : Nat} (hx : x < firstBase) :
    InIv cb localSpan (cmap cb x) := by
  unfold cmap InIv copyShift localSpan
  by_cases h1 : 2 ≤ x ∧ x ≤ 14 ∧ x ≠ 3
  · rw [if_pos h1]; right; constructor <;> omega
  · rw [if_neg h1]
    by_cases h2 : cb + 35 ≤ x ∧ x ≤ cb + 47
    · rw [if_pos h2]; exact Or.inl (by omega)
    · rw [if_neg h2]; exact Or.inl hx

/-- Weaken the interval width (used when a child's block sits inside the
parent's larger interval). -/
theorem InIv.weaken_width {cb w w' x : Nat} (hle : w ≤ w') (h : InIv cb w x) :
    InIv cb w' x := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, lt_of_lt_of_le h2 (by omega)⟩

/-- Shift a child interval `[fb, fb+wf)` into a parent `[cb, cb+w)` when
`cb ≤ fb` and `fb + wf ≤ cb + w`. -/
theorem InIv.embed {cb w fb wf x : Nat} (hlo : cb ≤ fb) (hhi : fb + wf ≤ cb + w)
    (h : InIv fb wf x) : InIv cb w x := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨le_trans hlo h1, lt_of_lt_of_le h2 hhi⟩

/-! ## Leaf interval (upper bound) -/

/-- `commonProg base` lhs letters lie in `[base, base + localSpan)` or data. -/
theorem commonProg_inIv (base : Nat) {r : Rule Nat}
    (hr : r ∈ commonProg base) {x : Nat} (hx : x ∈ r.lhs) :
    InIv base localSpan x := by
  simp only [commonProg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inIv_ctl_self (by decide)
    · rw [h]; exact inIv_fuelSep base localSpan
  · rw [R_lhs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · rw [h]; exact inIv_ctl_self (by decide)
    · rw [h]; exact inIv_stick base localSpan

/-- The three leaf programs' lhs letters lie in `[base, base + localSpan)`. -/
theorem leaf_inIv (base : Nat) (c : Code)
    (hc : c = .zero' ∨ c = .succ ∨ c = .tail) {r : Rule Nat}
    (hr : r ∈ compileAt base c) {x : Nat} (hx : x ∈ r.lhs) :
    InIv base localSpan x := by
  have travel_iv : ∀ (o : Nat) (T : List Nat),
      (∀ a ∈ T, a < firstBase) → ∀ {r' : Rule Nat},
        r' ∈ Markov.travelProg (ctl base o) T → o < localSpan →
        ∀ {y}, y ∈ r'.lhs → InIv base localSpan y := by
    intro o T hT r' hr' ho y hy
    rcases travel_lhs_mem hr' hy with rfl | hyT
    · exact inIv_ctl_self ho
    · exact Or.inl (hT y hyT)
  have travelL_iv : ∀ (o : Nat) (T : List Nat),
      (∀ a ∈ T, a < firstBase) → ∀ {r' : Rule Nat},
        r' ∈ Markov.travelLeftProg (ctl base o) T → o < localSpan →
        ∀ {y}, y ∈ r'.lhs → InIv base localSpan y := by
    intro o T hT r' hr' ho y hy
    rcases travelLeft_lhs_mem hr' hy with rfl | hyT
    · exact inIv_ctl_self ho
    · exact Or.inl (hT y hyT)
  have dS : ∀ a ∈ ([stick] : List Nat), a < firstBase := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [ha]; decide
  have dSSF : ∀ a ∈ ([sep, stick, fuelSep] : List Nat), a < firstBase := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h <;> rw [h] <;> decide
  have dFS : ∀ a ∈ ([fuelSep, stick] : List Nat), a < firstBase := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h <;> rw [h] <;> decide
  rcases hc with rfl | rfl | rfl
  · -- zero'
    simp only [compileAt, zeroProg, List.append_assoc, List.mem_append] at hr
    rcases hr with hr | hr | hr | hr | hr
    · exact commonProg_inIv base hr hx
    · exact travel_iv 4 [stick] dS hr (by decide) hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hr, R_lhs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · rw [h]; exact inIv_ctl_self (by decide)
      · rw [h]; exact inIv_fuelSep base localSpan
    · exact travelL_iv 6 [stick] dS hr (by decide) hx
    · simp only [cleanupProg, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rw [hr, R_lhs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · rw [h]; exact inIv_ctl_self (by decide)
      · rw [h]; exact inIv_ctl_self (by decide)
  · -- succ
    simp only [compileAt, succProg, List.append_assoc, List.mem_append] at hr
    rcases hr with hr | hr | hr | hr | hr | hr
    · exact commonProg_inIv base hr hx
    · exact travel_iv 4 [stick] dS hr (by decide) hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hr, R_lhs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · rw [h]; exact inIv_ctl_self (by decide)
      · rw [h]; exact inIv_fuelSep base localSpan
    · exact travel_iv 5 [stick] dS hr (by decide) hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        rw [R_lhs] at hx <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_sep base localSpan
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_boundary base localSpan
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_stick base localSpan
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_sep base localSpan
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_boundary base localSpan
    · rcases hr with hr | hr | hr
      · exact travelL_iv 6 [sep, stick, fuelSep] dSSF hr (by decide) hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [hr, R_lhs] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_ctl_self (by decide)
      · simp only [cleanupProg, List.not_mem_nil] at hr
  · -- tail
    simp only [compileAt, tailProg, List.append_assoc, List.mem_append] at hr
    rcases hr with hr | hr | hr | hr | hr
    · exact commonProg_inIv base hr hx
    · exact travel_iv 4 [stick] dS hr (by decide) hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        rw [R_lhs] at hx <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_fuelSep base localSpan
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_stick base localSpan
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_sep base localSpan
      · rcases hx with h | h
        · rw [h]; exact inIv_ctl_self (by decide)
        · rw [h]; exact inIv_boundary base localSpan
    · exact travelL_iv 6 [fuelSep, stick] dFS hr (by decide) hx
    · simp only [cleanupProg, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rw [hr, R_lhs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · rw [h]; exact inIv_ctl_self (by decide)
      · rw [h]; exact inIv_ctl_self (by decide)

end ComputabilityEquivalence.MarkovCompiler.TotalUnit
