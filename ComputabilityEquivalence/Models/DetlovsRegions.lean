import ComputabilityEquivalence.Models.DetlovsRelocate

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false

/-!
# Detlovs compiler: the region gadgets

The `comp` construction (`Models/DetlovsComp*.lean`) runs the callees `g 0, …, g (n-1)` one at
a time on a *stage word*

```
M_k :: enc(acc_k) ++ bnd :: enc(v) ++ bnd :: suffix
```

whose tape carries two data regions: the **accumulator** of results computed
so far, and the **parked argument vector** `v` that every callee still needs.
Two tape surgeries are needed and neither is available from
`Models/MarkovPrimitives.lean`, whose gadgets move a single marker but never
change the region structure:

* **`joinProg`** merges the value block a callee just returned into the
  accumulator.  Because `encList` is a monoid homomorphism
  (`encList_append`), merging two adjacent regions is literally *deleting one
  `bnd`* — the whole gadget is seven rules.
* **`dropProg`** erases the parked argument vector once the last callee is
  done, so that `f`'s block sees exactly the accumulator.  Ten rules.

Both are parameterised by a **base marker** `b`: `joinProg` owns the control
window `[b, b+3)` and `dropProg` owns `[b, b+4)`, so a caller allocates them
by bumping `b`.  Their exit marker `M'` is *external* and unconstrained,
which is what lets the last gadget of a block hand straight over to the
block's done marker even though that marker lies *below* `b`.

Two pieces of infrastructure come first:

* **`LhsMarkedIn lo hi a c p`** — every rule of `p` demands a control letter
  of `[lo, hi)` that moreover lies in the window `[a, c)`.  One hypothesis
  from which `PinnedAway lo hi M p` follows for *every* `M` outside `[a, c)`,
  so a gadget's several internal markers need one prefix hypothesis between
  them rather than one each.  It composes over `++` and is monotone in the
  window, which is what the composite rule-list assembly needs.
* the **`ctrlOf` calculus for symbolic markers**.  `Models/DetlovsLeaves.lean`'s control readings
  were all `by decide` because its markers were numerals; here they are
  `b`, `b+1`, … with `b` free, so each shape needs its own lemma
  (`ctrlOf_pair_left`, `ctrlOf_travelProg`, …).
-/

namespace ComputabilityEquivalence

namespace Markov

variable {α : Type}

/-- **`encList` is a monoid homomorphism.**  Each entry contributes its
tallies *and* its closing separator, so no boundary correction is needed and
concatenating codes concatenates the lists they code.  This is the identity
that makes `joinProg` a `bnd`-deletion rather than a re-encoding. -/
theorem encList_append (stick sep : α) :
    ∀ (l₁ l₂ : List ℕ),
      encList stick sep (l₁ ++ l₂) = encList stick sep l₁ ++ encList stick sep l₂
  | [], _ => by simp [encList]
  | n :: l₁, l₂ => by
    simp only [List.cons_append, encList, encList_append stick sep l₁ l₂,
      List.append_assoc]

end Markov

namespace Detlovs

open Markov

/-! ## Disciplines over ordered union

The leaves file needed only the `cons` forms (`lettersIn_cons` &c.), because a leaf's
program is a literal list.  A composite program is built by appending whole
rule *groups*, so each discipline also gets its `++` form. -/

theorem lettersIn_append {lo hi : ℕ} {p q : Program ℕ}
    (hp : LettersIn lo hi p) (hq : LettersIn lo hi q) : LettersIn lo hi (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · exact hq r h

theorem soloProg_append {lo hi : ℕ} {p q : Program ℕ}
    (hp : SoloProg lo hi p) (hq : SoloProg lo hi q) : SoloProg lo hi (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · exact hq r h

theorem doneFree_append {d : ℕ} {p q : Program ℕ}
    (hp : DoneFree d p) (hq : DoneFree d q) : DoneFree d (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · exact hq r h

theorem nonTerminal_append {p q : Program ℕ}
    (hp : NonTerminal p) (hq : NonTerminal q) : NonTerminal (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · exact hq r h

theorem pinnedAway_append {lo hi M : ℕ} {p q : Program ℕ}
    (hp : PinnedAway lo hi M p) (hq : PinnedAway lo hi M q) :
    PinnedAway lo hi M (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · exact hq r h

theorem lhsPinned_append {lo hi : ℕ} {p q : Program ℕ}
    (hp : LhsPinned lo hi p) (hq : LhsPinned lo hi q) : LhsPinned lo hi (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · exact hq r h

/-! ## Marker windows

`PinnedAway lo hi M p` is a statement about *one* running marker.  A gadget
runs through several markers in succession, so proving its prefix dormant at
each seam would need one `PinnedAway` hypothesis per marker.  `LhsMarkedIn`
packages them: it says where *all* of `p`'s trigger letters live, and every
marker outside that window then gets its `PinnedAway` for free. -/

/-- Every rule of `p` is triggered by a control letter of `[lo, hi)` lying in
the window `[a, c)`. -/
def LhsMarkedIn (lo hi a c : ℕ) (p : Program ℕ) : Prop :=
  ∀ r ∈ p, ∃ x ∈ r.lhs, (lo ≤ x ∧ x < hi) ∧ (a ≤ x ∧ x < c)

/-- A plain `def … : Prop` is not unfolded by typeclass resolution, so the
instance has to be handed the body explicitly — the same shape the other
disciplines use in `Models/DetlovsBlocks.lean`.  Without it a numeral-level
`by decide` on a `LhsMarkedIn` goal fails to synthesize `Decidable`. -/
instance instDecidableLhsMarkedIn (lo hi a c : ℕ) (p : Program ℕ) :
    Decidable (LhsMarkedIn lo hi a c p) :=
  inferInstanceAs (Decidable
    (∀ r ∈ p, ∃ x ∈ r.lhs, (lo ≤ x ∧ x < hi) ∧ (a ≤ x ∧ x < c)))

theorem pinnedAway_of_lhsMarkedIn {lo hi a c M : ℕ} {p : Program ℕ}
    (h : LhsMarkedIn lo hi a c p) (hM : ¬ (a ≤ M ∧ M < c)) : PinnedAway lo hi M p := by
  intro r hr
  obtain ⟨x, hx, hctrl, hwin⟩ := h r hr
  exact ⟨x, hx, hctrl, fun he => hM (he ▸ hwin)⟩

theorem lhsPinned_of_lhsMarkedIn {lo hi a c : ℕ} {p : Program ℕ}
    (h : LhsMarkedIn lo hi a c p) : LhsPinned lo hi p := by
  intro r hr
  obtain ⟨x, hx, hctrl, -⟩ := h r hr
  exact ⟨x, hx, hctrl⟩

theorem lhsMarkedIn_mono {lo hi a c a' c' : ℕ} {p : Program ℕ}
    (h : LhsMarkedIn lo hi a c p) (h1 : a' ≤ a) (h2 : c ≤ c') :
    LhsMarkedIn lo hi a' c' p := by
  intro r hr
  obtain ⟨x, hx, hctrl, hwin⟩ := h r hr
  exact ⟨x, hx, hctrl, by omega, by omega⟩

theorem lhsMarkedIn_append {lo hi a c : ℕ} {p q : Program ℕ}
    (hp : LhsMarkedIn lo hi a c p) (hq : LhsMarkedIn lo hi a c q) :
    LhsMarkedIn lo hi a c (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · exact hq r h

theorem lhsMarkedIn_nil {lo hi a c : ℕ} : LhsMarkedIn lo hi a c [] := by
  intro r hr
  exact absurd hr List.not_mem_nil

theorem lhsMarkedIn_cons {lo hi a c : ℕ} {r : Rule ℕ} {p : Program ℕ}
    (hr : ∃ x ∈ r.lhs, (lo ≤ x ∧ x < hi) ∧ (a ≤ x ∧ x < c))
    (hp : LhsMarkedIn lo hi a c p) : LhsMarkedIn lo hi a c (r :: p) := by
  intro r' hr'
  rcases List.mem_cons.mp hr' with rfl | hm
  · exact hr
  · exact hp r' hm

/-! ## A deterministic membership splitter

`simp` on `x ∈ [a, c]` produces a disjunction whose shape depends on the
simp set; the gadget proofs below need a stable `rcases` pattern, so the
split is done by an explicit lemma. -/

theorem mem_pair {x a c : ℕ} (h : x ∈ [a, c]) : x = a ∨ x = c := by
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inl rfl
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    · exact absurd h List.not_mem_nil

/-! ## The `ctrlOf` calculus for symbolic markers -/

theorem ctrlOf_singleton_mem {lo hi M : ℕ} (h : lo ≤ M ∧ M < hi) :
    ctrlOf lo hi [M] = [M] := by
  rw [ctrlOf_cons, if_pos h]; rfl

theorem ctrlOf_singleton_not {lo hi x : ℕ} (h : ¬ (lo ≤ x ∧ x < hi)) :
    ctrlOf lo hi [x] = [] := by
  rw [ctrlOf_cons, if_neg h]; rfl

theorem ctrlOf_pair_left {lo hi M x : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hx : ¬ (lo ≤ x ∧ x < hi)) : ctrlOf lo hi [M, x] = [M] := by
  rw [ctrlOf_cons, if_pos hM, ctrlOf_singleton_not hx]

theorem ctrlOf_pair_right {lo hi M x : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hx : ¬ (lo ≤ x ∧ x < hi)) : ctrlOf lo hi [x, M] = [M] := by
  rw [ctrlOf_cons, if_neg hx, ctrlOf_singleton_mem hM]

/-! ### Control readings of the travel and erase gadgets

`reaches_embed_phase` asks for `ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs
= [M]` on every rule of the phase.  With a numeral marker that is `by
decide`; with a symbolic one it is these three lemmas, proved once for an
arbitrary tape alphabet `T`. -/

theorem ctrlOf_travelProg {lo hi M : ℕ} (hM : lo ≤ M ∧ M < hi) {T : List ℕ}
    (hT : ∀ x ∈ T, ¬ (lo ≤ x ∧ x < hi)) :
    ∀ r ∈ travelProg M T, ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M] := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact ⟨ctrlOf_pair_left hM (hT x hx), ctrlOf_pair_right hM (hT x hx)⟩

theorem ctrlOf_travelLeftProg {lo hi M : ℕ} (hM : lo ≤ M ∧ M < hi) {T : List ℕ}
    (hT : ∀ x ∈ T, ¬ (lo ≤ x ∧ x < hi)) :
    ∀ r ∈ travelLeftProg M T, ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M] := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact ⟨ctrlOf_pair_right hM (hT x hx), ctrlOf_pair_left hM (hT x hx)⟩

theorem ctrlOf_eraseProg {lo hi M : ℕ} (hM : lo ≤ M ∧ M < hi) {T : List ℕ}
    (hT : ∀ x ∈ T, ¬ (lo ≤ x ∧ x < hi)) :
    ∀ r ∈ eraseProg M T, ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M] := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact ⟨ctrlOf_pair_left hM (hT x hx), ctrlOf_singleton_mem hM⟩

/-- Control reading of a three-letter word whose middle letter is the marker
and whose two flanks are foreign.  The carry gadget's rules are the only
three-letter rules in the compiler, so this lives here rather than beside
`ctrlOf_pair_left`/`ctrlOf_pair_right`. -/
theorem ctrlOf_triple_mid {lo hi M x y : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hx : ¬ (lo ≤ x ∧ x < hi)) (hy : ¬ (lo ≤ y ∧ y < hi)) :
    ctrlOf lo hi [x, M, y] = [M] := by
  rw [ctrlOf_cons, if_neg hx, ctrlOf_pair_left hM hy]

/-- …and of the same three letters with the marker moved to the front. -/
theorem ctrlOf_triple_head {lo hi M x y : ℕ} (hM : lo ≤ M ∧ M < hi)
    (hx : ¬ (lo ≤ x ∧ x < hi)) (hy : ¬ (lo ≤ y ∧ y < hi)) :
    ctrlOf lo hi [M, x, y] = [M] := by
  rw [ctrlOf_cons, if_pos hM, ctrlOf_cons, if_neg hx, ctrlOf_singleton_not hy]

theorem ctrlOf_carryLeftProg {lo hi M : ℕ} (hM : lo ≤ M ∧ M < hi) {T A : List ℕ}
    (hT : ∀ x ∈ T, ¬ (lo ≤ x ∧ x < hi)) (hA : ∀ x ∈ A, ¬ (lo ≤ x ∧ x < hi)) :
    ∀ r ∈ carryLeftProg M T A,
      ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M] := by
  intro r hr
  obtain ⟨y, hy, hr'⟩ := List.mem_flatMap.mp hr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr'
  exact ⟨ctrlOf_triple_mid hM (hT y hy) (hA c hc),
    ctrlOf_triple_head hM (hA c hc) (hT y hy)⟩

/-! ### Retiring a gadget at a seam

At the seam that *ends* a phase, the phase's own rules carry the very marker
the seam fires on, so `PinnedAway` cannot retire them (`Models/DetlovsLeaves.lean` meets this first
at `get_round`'s `gR4`).  What does retire them is the shape of the tape: the
marker's neighbour is a letter the gadget's alphabet does not contain.  These
three lemmas package that argument once per gadget kind. -/

theorem not_applies_travelProg {M c : ℕ} {T : List ℕ} (hT : ∀ x ∈ T, x ≠ c)
    {L R : Word ℕ} (hL : M ∉ L) (hR : M ∉ R) (hMc : M ≠ c) :
    ¬ Applies (travelProg M T) (L ++ M :: c :: R) := by
  refine not_applies_of_all_none ?_
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact rewriteFirst?_pair_miss _ hL hR hMc (hT x hx)

theorem not_applies_eraseProg {M c : ℕ} {T : List ℕ} (hT : ∀ x ∈ T, x ≠ c)
    {L R : Word ℕ} (hL : M ∉ L) (hR : M ∉ R) (hMc : M ≠ c) :
    ¬ Applies (eraseProg M T) (L ++ M :: c :: R) := by
  refine not_applies_of_all_none ?_
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact rewriteFirst?_pair_miss _ hL hR hMc (hT x hx)

theorem not_applies_travelLeftProg {M c : ℕ} {T : List ℕ} (hT : ∀ x ∈ T, x ≠ c)
    (hMT : ∀ x ∈ T, M ≠ x) {L R : Word ℕ} (hL : M ∉ L) (hR : M ∉ R) (hMc : M ≠ c) :
    ¬ Applies (travelLeftProg M T) (L ++ c :: M :: R) := by
  refine not_applies_of_all_none ?_
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  show rewriteFirst? (x :: M :: []) [M, x] (L ++ c :: M :: R) = none
  rw [rewriteFirst?_pre1 [] [M, x] (hMT x hx) hMc L R hL hR]
  exact if_neg (fun h => hT x hx h.1)

/-- Dormancy of the leftward *carry* gadget: like `not_applies_travelLeftProg`,
the sweep stalls as soon as the marker's left neighbour leaves `T`.  The
payload alphabet `A` plays no role — the left neighbour alone decides. -/
theorem not_applies_carryLeftProg {M c : ℕ} {T A : List ℕ} (hT : ∀ x ∈ T, x ≠ c)
    (hMT : ∀ x ∈ T, M ≠ x) {L R : Word ℕ} (hL : M ∉ L) (hR : M ∉ R)
    (hMc : M ≠ c) :
    ¬ Applies (carryLeftProg M T A) (L ++ c :: M :: R) := by
  refine not_applies_of_all_none ?_
  intro r hr
  obtain ⟨y, hy, hr'⟩ := List.mem_flatMap.mp hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr'
  show rewriteFirst? (y :: M :: [d]) [M, d, y] (L ++ c :: M :: R) = none
  rw [rewriteFirst?_pre1 [d] [M, d, y] (hMT y hy) hMc L R hL hR]
  exact if_neg (fun h => hT y hy h.1)

/-! ## The `join` gadget

Merge the value block a callee has just returned into the accumulator.  On
entry the tape reads

```
b :: enc l₁ ++ bnd :: enc l₂ ++ R
```

and on exit

```
M' :: enc (l₁ ++ l₂) ++ R.
```

Because `encList_append` makes the code of a concatenation the concatenation
of the codes, the *only* tape change needed is the deletion of the `bnd`
between the two regions.  The gadget therefore lays a scratch wall at the far
left (rule `jEnter`), walks right to the `bnd` (phase `travelProg`), deletes
it and turns around (`jMerge`), walks back (phase `travelLeftProg`), and eats
its own wall while publishing the exit marker (`jExit`).

Control window `[b, b+3)`.  The exit marker `M'` is unconstrained — it may
lie anywhere, in particular *below* `b`, which is what lets the caller's done
marker be produced directly. -/

/-- Lay a scratch wall at the left end and arm the right-traveller. -/
def jEnter (b : ℕ) : Rule ℕ := ⟨[b], [bnd, b + 1], false⟩

/-- Delete the region boundary and turn around. -/
def jMerge (b : ℕ) : Rule ℕ := ⟨[b + 1, bnd], [b + 2], false⟩

/-- Eat the scratch wall and publish the exit marker. -/
def jExit (b M' : ℕ) : Rule ℕ := ⟨[bnd, b + 2], [M'], false⟩

/-- The seven-rule region merge. -/
def joinProg (b M' : ℕ) : Program ℕ :=
  jEnter b :: (travelProg (b + 1) [stick, sep] ++
    (jMerge b :: (travelLeftProg (b + 2) [stick, sep] ++ [jExit b M'])))

/-- The gadget really is built from the `Models/MarkovPrimitives.lean`
primitives, so their `_reaches_gen` lemmas apply verbatim. -/
example (b M' : ℕ) :
    joinProg b M' =
      [⟨[b], [bnd, b + 1], false⟩,
       ⟨[b + 1, stick], [stick, b + 1], false⟩,
       ⟨[b + 1, sep], [sep, b + 1], false⟩,
       ⟨[b + 1, bnd], [b + 2], false⟩,
       ⟨[stick, b + 2], [b + 2, stick], false⟩,
       ⟨[sep, b + 2], [b + 2, sep], false⟩,
       ⟨[bnd, b + 2], [M'], false⟩] := rfl


/-! ## Disciplines of the travel and erase gadgets

The leaves file could discharge every discipline by `decide`, because `getProg i`'s
markers were numerals and `decide` refuses a goal with a free variable.  A
*relocatable* gadget has symbolic markers, so each discipline needs a
proof.  These are the generic halves, one per primitive; the gadget-specific
halves further down glue them with the `++` and `::` lemmas. -/

theorem lettersIn_nil {lo hi : ℕ} : LettersIn lo hi [] := by
  intro r hr
  exact absurd hr List.not_mem_nil

theorem soloProg_nil {lo hi : ℕ} : SoloProg lo hi [] := by
  intro r hr
  exact absurd hr List.not_mem_nil

theorem doneFree_nil {d : ℕ} : DoneFree d [] := by
  intro r hr
  exact absurd hr List.not_mem_nil

theorem nonTerminal_nil : NonTerminal ([] : Program ℕ) := by
  intro r hr
  exact absurd hr List.not_mem_nil

/-- **A marker-preserving phase is `Solo`.**  `ctrlOf` of each side is the
one-element list `[M]`, so the length conditions are `rfl`.  Lets the three
`ctrlOf_*Prog` lemmas above serve double duty: they are already the
hypothesis of `reaches_embed_phase`. -/
theorem soloProg_of_ctrl {lo hi M : ℕ} {p : Program ℕ}
    (h : ∀ r ∈ p, ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M]) :
    SoloProg lo hi p := by
  intro r hr
  obtain ⟨h1, h2⟩ := h r hr
  rw [h1, h2]
  exact ⟨rfl, le_refl _⟩

/-- …and its left sides all carry `M`, so it sits inside any control window
containing `M`. -/
theorem lhsMarkedIn_of_ctrl {lo hi a c M : ℕ} {p : Program ℕ}
    (h : ∀ r ∈ p, ctrlOf lo hi r.lhs = [M] ∧ ctrlOf lo hi r.rhs = [M])
    (hM : a ≤ M ∧ M < c) : LhsMarkedIn lo hi a c p := by
  intro r hr
  have hx : M ∈ ctrlOf lo hi r.lhs := by rw [(h r hr).1]; simp
  obtain ⟨hm, hb⟩ := mem_ctrlOf.mp hx
  exact ⟨M, hm, hb, hM⟩

theorem lettersIn_travelProg {lo hi M : ℕ} (hM : lo ≤ M ∧ M < hi) {T : List ℕ}
    (hT : ∀ x ∈ T, x < dataBound) : LettersIn lo hi (travelProg M T) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  refine ⟨?_, ?_⟩ <;> intro y hy <;> rcases mem_pair hy with rfl | rfl <;>
    first
      | exact Or.inr hM
      | exact Or.inl (hT _ hx)

theorem lettersIn_travelLeftProg {lo hi M : ℕ} (hM : lo ≤ M ∧ M < hi) {T : List ℕ}
    (hT : ∀ x ∈ T, x < dataBound) : LettersIn lo hi (travelLeftProg M T) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  refine ⟨?_, ?_⟩ <;> intro y hy <;> rcases mem_pair hy with rfl | rfl <;>
    first
      | exact Or.inr hM
      | exact Or.inl (hT _ hx)

theorem lettersIn_eraseProg {lo hi M : ℕ} (hM : lo ≤ M ∧ M < hi) {T : List ℕ}
    (hT : ∀ x ∈ T, x < dataBound) : LettersIn lo hi (eraseProg M T) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases mem_pair hy with rfl | rfl
    · exact Or.inr hM
    · exact Or.inl (hT _ hx)
  · intro y hy
    rw [List.mem_singleton.mp hy]
    exact Or.inr hM

theorem doneFree_travelProg {d M : ℕ} (hdM : d ≠ M) {T : List ℕ}
    (hdT : ∀ x ∈ T, d ≠ x) : DoneFree d (travelProg M T) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  intro hy
  rcases mem_pair hy with h | h
  · exact hdM h
  · exact hdT _ hx h

theorem doneFree_travelLeftProg {d M : ℕ} (hdM : d ≠ M) {T : List ℕ}
    (hdT : ∀ x ∈ T, d ≠ x) : DoneFree d (travelLeftProg M T) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  intro hy
  rcases mem_pair hy with h | h
  · exact hdT _ hx h
  · exact hdM h

theorem doneFree_eraseProg {d M : ℕ} (hdM : d ≠ M) {T : List ℕ}
    (hdT : ∀ x ∈ T, d ≠ x) : DoneFree d (eraseProg M T) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  intro hy
  rcases mem_pair hy with h | h
  · exact hdM h
  · exact hdT _ hx h

theorem nonTerminal_travelProg {M : ℕ} {T : List ℕ} :
    NonTerminal (travelProg M T) := by
  intro r hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
  rfl

theorem nonTerminal_travelLeftProg {M : ℕ} {T : List ℕ} :
    NonTerminal (travelLeftProg M T) := by
  intro r hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
  rfl

theorem nonTerminal_eraseProg {M : ℕ} {T : List ℕ} :
    NonTerminal (eraseProg M T) := by
  intro r hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
  rfl

/-! ### The carry gadget's generic halves

`carryLeftProg` is a `flatMap` of rows rather than a `map`, so its
discipline proofs destructure membership twice — `List.mem_flatMap` then
`List.mem_map` — but are otherwise the same three-line arguments as the
`travel`/`erase` versions above. -/

theorem lettersIn_carryLeftProg {lo hi M : ℕ} (hM : lo ≤ M ∧ M < hi)
    {T A : List ℕ} (hT : ∀ x ∈ T, x < dataBound) (hA : ∀ x ∈ A, x < dataBound) :
    LettersIn lo hi (carryLeftProg M T A) := by
  intro r hr
  obtain ⟨y, hy, hr'⟩ := List.mem_flatMap.mp hr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr'
  refine ⟨?_, ?_⟩ <;> intro z hz <;> simp only [List.mem_cons,
    List.not_mem_nil, or_false] at hz <;> rcases hz with rfl | rfl | rfl <;>
    first
      | exact Or.inr hM
      | exact Or.inl (hT _ hy)
      | exact Or.inl (hA _ hc)

theorem doneFree_carryLeftProg {d M : ℕ} (hdM : d ≠ M) {T A : List ℕ}
    (hdT : ∀ x ∈ T, d ≠ x) (hdA : ∀ x ∈ A, d ≠ x) :
    DoneFree d (carryLeftProg M T A) := by
  intro r hr
  obtain ⟨y, hy, hr'⟩ := List.mem_flatMap.mp hr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr'
  intro hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact hdT _ hy rfl
  · exact hdM rfl
  · exact hdA _ hc rfl

theorem nonTerminal_carryLeftProg {M : ℕ} {T A : List ℕ} :
    NonTerminal (carryLeftProg M T A) := by
  intro r hr
  obtain ⟨y, -, hr'⟩ := List.mem_flatMap.mp hr
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr'
  rfl
theorem join_reaches {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ joinProg b M' ++ S)
    (hd : dataBound ≤ lo) (hlo : lo ≤ b) (hhi : b + 3 ≤ hi)
    (hP : LhsMarkedIn lo hi lo b P)
    (l₁ l₂ : List ℕ) {R : Word ℕ} (hR : Inert lo hi R) :
    Reaches Q (b :: (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ R)))
      (M' :: (encList stick sep (l₁ ++ l₂) ++ R)) := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hstL : stick < lo := by omega
  have hspL : sep < lo := by omega
  have hbnL : bnd < lo := by omega
  -- alphabet side conditions, shared by every phase
  have hTctrl : ∀ x ∈ ([stick, sep] : List ℕ), ¬ (lo ≤ x ∧ x < hi) := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hTbnd : ∀ x ∈ ([stick, sep] : List ℕ), x ≠ bnd := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hTne : ∀ x ∈ ([stick, sep] : List ℕ), b + 2 ≠ x := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hMT2 : b + 2 ∉ ([stick, sep] : List ℕ) := by
    intro h; rcases mem_pair h with h | h <;> omega
  -- inertness of the data regions
  have hE1 : Inert lo hi (encList stick sep l₁) := inert_encList hstL hspL l₁
  have hE2 : Inert lo hi (encList stick sep l₂) := inert_encList hstL hspL l₂
  have hE2R : Inert lo hi (encList stick sep l₂ ++ R) := inert_append hE2 hR
  have hbE2R : Inert lo hi (bnd :: (encList stick sep l₂ ++ R)) :=
    inert_cons (Or.inl hbnL) hE2R
  have hmid : Inert lo hi (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ R)) :=
    inert_append hE1 hbE2R
  have hbnil : Inert lo hi ([bnd] : Word ℕ) := inert_cons (Or.inl hbnL) inert_nil
  have hbE1 : Inert lo hi (bnd :: encList stick sep l₁) := inert_cons (Or.inl hbnL) hE1
  have hE1E2R : Inert lo hi (encList stick sep l₁ ++ (encList stick sep l₂ ++ R)) :=
    inert_append hE1 hE2R
  have hT1 : ∀ a ∈ encList stick sep l₁, a ∈ ([stick, sep] : List ℕ) := by
    intro a ha; rcases mem_encList ha with rfl | rfl <;> simp
  -- windows for the growing prefix
  have hjE : ∃ x ∈ (jEnter b).lhs, (lo ≤ x ∧ x < hi) ∧ (lo ≤ x ∧ x < b + 1) :=
    ⟨b, by simp [jEnter], ⟨by omega, by omega⟩, by omega⟩
  have hP1 : LhsMarkedIn lo hi lo (b + 1) (P ++ [jEnter b]) :=
    lhsMarkedIn_append (lhsMarkedIn_mono hP (le_refl _) (by omega))
      (lhsMarkedIn_cons hjE lhsMarkedIn_nil)
  have hTmark : LhsMarkedIn lo hi lo (b + 2) (travelProg (b + 1) [stick, sep]) := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨b + 1, by simp, ⟨by omega, by omega⟩, by omega⟩
  have hjM : ∃ x ∈ (jMerge b).lhs, (lo ≤ x ∧ x < hi) ∧ (lo ≤ x ∧ x < b + 2) :=
    ⟨b + 1, by simp [jMerge], ⟨by omega, by omega⟩, by omega⟩
  have hP2 : LhsMarkedIn lo hi lo (b + 2)
      (P ++ [jEnter b] ++ travelProg (b + 1) [stick, sep] ++ [jMerge b]) :=
    lhsMarkedIn_append
      (lhsMarkedIn_append (lhsMarkedIn_mono hP1 (le_refl _) (by omega)) hTmark)
      (lhsMarkedIn_cons hjM lhsMarkedIn_nil)
  -- the five decompositions of the ordered union
  have hQ1 : Q = P ++ [jEnter b] ++
      (travelProg (b + 1) [stick, sep] ++
        (jMerge b :: (travelLeftProg (b + 2) [stick, sep] ++ [jExit b M'])) ++ S) := by
    rw [hQ, joinProg]; simp
  have hQ2 : Q = P ++ [jEnter b] ++ travelProg (b + 1) [stick, sep] ++
      ((jMerge b :: (travelLeftProg (b + 2) [stick, sep] ++ [jExit b M'])) ++ S) := by
    rw [hQ, joinProg]; simp
  have hQ3 : Q = P ++ [jEnter b] ++ travelProg (b + 1) [stick, sep] ++ [jMerge b] ++
      (travelLeftProg (b + 2) [stick, sep] ++ [jExit b M'] ++ S) := by
    rw [hQ, joinProg]; simp
  have hQ4 : Q = P ++ [jEnter b] ++ travelProg (b + 1) [stick, sep] ++ [jMerge b] ++
      travelLeftProg (b + 2) [stick, sep] ++ ([jExit b M'] ++ S) := by
    rw [hQ, joinProg]; simp
  have hQ5 : Q = P ++ [jEnter b] ++ travelProg (b + 1) [stick, sep] ++ [jMerge b] ++
      travelLeftProg (b + 2) [stick, sep] ++ [jExit b M'] ++ S := by
    rw [hQ, joinProg]; simp
  -- move 1: lay the scratch wall, arm the right-traveller
  have hu0 : ctrlOf lo hi
      (b :: (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ R))) = [b] :=
    ctrlOf_marker inert_nil hmid (by omega) (by omega)
  have hstep1 : step Q (b :: (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ R)))
      = .next (bnd :: (b + 1) :: (encList stick sep l₁ ++ bnd ::
          (encList stick sep l₂ ++ R))) := by
    refine step_seam (r := jEnter b) hQ1 rfl
      (not_applies_of_pinnedAway (pinnedAway_of_lhsMarkedIn hP (by omega)) hu0) ?_
    show rewriteFirst? [b] [bnd, b + 1] ([] ++ b :: _) = _
    rw [rewriteFirst?_single_hit _ List.not_mem_nil
      (not_mem_of_inert hmid (by omega) (by omega))]
    rfl
  -- move 2: walk right to the region boundary
  have hu1 : ctrlOf lo hi (bnd :: (b + 1) :: (encList stick sep l₁ ++ bnd ::
      (encList stick sep l₂ ++ R))) = [b + 1] :=
    ctrlOf_marker (A := [bnd]) hbnil hmid (by omega) (by omega)
  have hph1 : Reaches Q (bnd :: (b + 1) :: (encList stick sep l₁ ++ bnd ::
        (encList stick sep l₂ ++ R)))
      (bnd :: (encList stick sep l₁ ++ (b + 1) :: bnd ::
        (encList stick sep l₂ ++ R))) := by
    refine reaches_embed_phase hQ2
      (pinnedAway_of_lhsMarkedIn hP1 (by omega))
      (ctrlOf_travelProg ⟨by omega, by omega⟩ hTctrl) hu1 ?_
    exact travel_reaches_gen (encList stick sep l₁) [bnd]
      (bnd :: (encList stick sep l₂ ++ R))
      (not_mem_of_inert hbnil (by omega) (by omega))
      (not_mem_of_inert hbE2R (by omega) (by omega))
      (not_mem_of_inert hE1 (by omega) (by omega)) hT1
  -- move 3: delete the boundary, turn around
  have hu2 : ctrlOf lo hi (bnd :: (encList stick sep l₁ ++ (b + 1) :: bnd ::
      (encList stick sep l₂ ++ R))) = [b + 1] :=
    ctrlOf_marker (A := bnd :: encList stick sep l₁) hbE1 hbE2R (by omega) (by omega)
  have hna2 : ¬ Applies (P ++ [jEnter b] ++ travelProg (b + 1) [stick, sep])
      (bnd :: (encList stick sep l₁ ++ (b + 1) :: bnd ::
        (encList stick sep l₂ ++ R))) := by
    refine not_applies_append (p := P ++ [jEnter b])
      (q := travelProg (b + 1) [stick, sep])
      (not_applies_of_pinnedAway (pinnedAway_of_lhsMarkedIn hP1 (by omega)) hu2) ?_
    exact not_applies_travelProg (c := bnd) hTbnd
      (not_mem_of_inert hbE1 (by omega) (by omega))
      (not_mem_of_inert hE2R (by omega) (by omega)) (by omega)
  have hstep2 : step Q (bnd :: (encList stick sep l₁ ++ (b + 1) :: bnd ::
        (encList stick sep l₂ ++ R)))
      = .next (bnd :: (encList stick sep l₁ ++ (b + 2) ::
        (encList stick sep l₂ ++ R))) := by
    refine step_seam (r := jMerge b) hQ3 rfl hna2 ?_
    show rewriteFirst? [b + 1, bnd] [b + 2]
      ((bnd :: encList stick sep l₁) ++ (b + 1) :: bnd :: _) = _
    rw [rewriteFirst?_pair_hit [b + 2]
      (not_mem_of_inert hbE1 (by omega) (by omega))
      (not_mem_of_inert hE2R (by omega) (by omega)) (by omega)]
    simp
  -- move 4: walk back to the scratch wall
  have hu3 : ctrlOf lo hi (bnd :: (encList stick sep l₁ ++ (b + 2) ::
      (encList stick sep l₂ ++ R))) = [b + 2] :=
    ctrlOf_marker (A := bnd :: encList stick sep l₁) hbE1 hE2R (by omega) (by omega)
  have hph2 : Reaches Q (bnd :: (encList stick sep l₁ ++ (b + 2) ::
        (encList stick sep l₂ ++ R)))
      (bnd :: (b + 2) :: (encList stick sep l₁ ++ (encList stick sep l₂ ++ R))) := by
    refine reaches_embed_phase hQ4
      (pinnedAway_of_lhsMarkedIn hP2 (by omega))
      (ctrlOf_travelLeftProg ⟨by omega, by omega⟩ hTctrl) hu3 ?_
    exact travelLeft_reaches_gen hMT2 (encList stick sep l₁) [bnd]
      (encList stick sep l₂ ++ R)
      (not_mem_of_inert hbnil (by omega) (by omega))
      (not_mem_of_inert hE2R (by omega) (by omega))
      (not_mem_of_inert hE1 (by omega) (by omega)) hT1
  -- move 5: eat the wall, publish the exit marker
  have hu4 : ctrlOf lo hi
      (bnd :: (b + 2) :: (encList stick sep l₁ ++ (encList stick sep l₂ ++ R)))
      = [b + 2] :=
    ctrlOf_marker (A := [bnd]) hbnil hE1E2R (by omega) (by omega)
  have hna3 : ¬ Applies (P ++ [jEnter b] ++ travelProg (b + 1) [stick, sep] ++
      [jMerge b] ++ travelLeftProg (b + 2) [stick, sep])
      (bnd :: (b + 2) :: (encList stick sep l₁ ++ (encList stick sep l₂ ++ R))) := by
    refine not_applies_append
      (p := P ++ [jEnter b] ++ travelProg (b + 1) [stick, sep] ++ [jMerge b])
      (q := travelLeftProg (b + 2) [stick, sep])
      (not_applies_of_pinnedAway (pinnedAway_of_lhsMarkedIn hP2 (by omega)) hu4) ?_
    exact not_applies_travelLeftProg (c := bnd) (L := []) hTbnd hTne List.not_mem_nil
      (not_mem_of_inert hE1E2R (by omega) (by omega)) (by omega)
  have hstep3 : step Q
      (bnd :: (b + 2) :: (encList stick sep l₁ ++ (encList stick sep l₂ ++ R)))
      = .next (M' :: (encList stick sep l₁ ++ (encList stick sep l₂ ++ R))) := by
    refine step_seam (r := jExit b M') hQ5 rfl hna3 ?_
    show rewriteFirst? (bnd :: (b + 2) :: []) [M'] ([] ++ bnd :: (b + 2) :: _) = _
    rw [rewriteFirst?_pre1 [] [M'] (by omega) (by omega) []
      (encList stick sep l₁ ++ (encList stick sep l₂ ++ R)) List.not_mem_nil
      (not_mem_of_inert hE1E2R (by omega) (by omega))]
    simp [startsWith]
  rw [encList_append, List.append_assoc]
  exact Reaches.head hstep1
    (hph1.trans (Reaches.head hstep2 (hph2.trans (Reaches.single hstep3))))

/-! ## The `drop` gadget

Discard the second region and fuse the surviving boundary.  On entry the
tape reads

```
b :: enc l₁ ++ bnd :: enc l₂ ++ bnd :: R
```

and on exit

```
M' :: enc l₁ ++ bnd :: R
```

so the region `enc l₂` is gone, one boundary letter with it, and the
control marker has been renamed from the gadget's start marker `b` to the
caller's chosen exit marker `M'`.  This is what retires the parked argument
vector once the last callee has read it.

The run is seven moves over four private markers `b`, `b+1`, `b+2`, `b+3`:

1. `dEnter` lays a scratch wall `bnd` at the far left and arms the
   right-traveller `b+1`;
2. `travelProg (b+1)` walks the marker rightwards across `enc l₁`;
3. `dMerge` consumes the *first* boundary and arms the eraser `b+2`;
4. `eraseProg (b+2)` eats `enc l₂` letter by letter;
5. `dTurn` meets the *second* boundary, keeps it, and arms the
   left-traveller `b+3`;
6. `travelLeftProg (b+3)` walks back across `enc l₁`;
7. `dExit` eats the scratch wall and publishes `M'`.

The wall in move 1 is what gives move 7 a fixed left-hand landmark, exactly
as in `getProg` (`Models/DetlovsLeaves.lean`).  Note move 5 emits `[b+3, bnd]` rather than
`[bnd, b+3]`: the kept boundary must end up to the *right* of the marker so
that the left-traveller of move 6 carries it no further. -/

/-- Lay a scratch wall at the left end and arm the right-traveller. -/
def dEnter (b : ℕ) : Rule ℕ := ⟨[b], [bnd, b + 1], false⟩

/-- Consume the first region boundary and arm the eraser. -/
def dMerge (b : ℕ) : Rule ℕ := ⟨[b + 1, bnd], [b + 2], false⟩

/-- Meet the second boundary, keep it, and turn around. -/
def dTurn (b : ℕ) : Rule ℕ := ⟨[b + 2, bnd], [b + 3, bnd], false⟩

/-- Eat the scratch wall and publish the exit marker. -/
def dExit (b M' : ℕ) : Rule ℕ := ⟨[bnd, b + 3], [M'], false⟩

/-- The ten-rule region discard. -/
def dropProg (b M' : ℕ) : Program ℕ :=
  dEnter b :: (travelProg (b + 1) [stick, sep] ++
    (dMerge b :: (eraseProg (b + 2) [stick, sep] ++
      (dTurn b :: (travelLeftProg (b + 3) [stick, sep] ++ [dExit b M'])))))

/-- As with `joinProg`: the gadget really is the three
`Models/MarkovPrimitives.lean` primitives glued by four seam rules, so
their `_reaches_gen` lemmas apply verbatim. -/
example (b M' : ℕ) :
    dropProg b M' =
      [⟨[b], [bnd, b + 1], false⟩,
       ⟨[b + 1, stick], [stick, b + 1], false⟩,
       ⟨[b + 1, sep], [sep, b + 1], false⟩,
       ⟨[b + 1, bnd], [b + 2], false⟩,
       ⟨[b + 2, stick], [b + 2], false⟩,
       ⟨[b + 2, sep], [b + 2], false⟩,
       ⟨[b + 2, bnd], [b + 3, bnd], false⟩,
       ⟨[stick, b + 3], [b + 3, stick], false⟩,
       ⟨[sep, b + 3], [b + 3, sep], false⟩,
       ⟨[bnd, b + 3], [M'], false⟩] := rfl

/-- **The `drop` gadget is correct in situ.**  Same contract as
`join_reaches`: `P` may be any earlier part of the emitted block whose
rules are keyed on control letters strictly below `b`, `S` may be anything
at all, and `R` any inert remainder of the frame.  The exit marker `M'` is
unconstrained — it is written but never read, so it may lie below `b`,
which is what lets the caller hand control back to its own done marker. -/
theorem drop_reaches {Q P S : Program ℕ} {lo hi b M' : ℕ}
    (hQ : Q = P ++ dropProg b M' ++ S)
    (hd : dataBound ≤ lo) (hlo : lo ≤ b) (hhi : b + 4 ≤ hi)
    (hP : LhsMarkedIn lo hi lo b P)
    (l₁ l₂ : List ℕ) {R : Word ℕ} (hR : Inert lo hi R) :
    Reaches Q
      (b :: (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ bnd :: R)))
      (M' :: (encList stick sep l₁ ++ bnd :: R)) := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hstL : stick < lo := by omega
  have hspL : sep < lo := by omega
  have hbnL : bnd < lo := by omega
  -- alphabet side conditions, shared by every phase
  have hTctrl : ∀ x ∈ ([stick, sep] : List ℕ), ¬ (lo ≤ x ∧ x < hi) := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hTbnd : ∀ x ∈ ([stick, sep] : List ℕ), x ≠ bnd := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hTne : ∀ x ∈ ([stick, sep] : List ℕ), b + 3 ≠ x := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hMT3 : b + 3 ∉ ([stick, sep] : List ℕ) := by
    intro h; rcases mem_pair h with h | h <;> omega
  -- inertness of the data regions
  have hE1 : Inert lo hi (encList stick sep l₁) := inert_encList hstL hspL l₁
  have hE2 : Inert lo hi (encList stick sep l₂) := inert_encList hstL hspL l₂
  have hbnil : Inert lo hi ([bnd] : Word ℕ) := inert_cons (Or.inl hbnL) inert_nil
  have hbR : Inert lo hi (bnd :: R) := inert_cons (Or.inl hbnL) hR
  have hE2bR : Inert lo hi (encList stick sep l₂ ++ bnd :: R) :=
    inert_append hE2 hbR
  have hbE2bR : Inert lo hi (bnd :: (encList stick sep l₂ ++ bnd :: R)) :=
    inert_cons (Or.inl hbnL) hE2bR
  have hmid : Inert lo hi
      (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ bnd :: R)) :=
    inert_append hE1 hbE2bR
  have hbE1 : Inert lo hi (bnd :: encList stick sep l₁) :=
    inert_cons (Or.inl hbnL) hE1
  have hE1bR : Inert lo hi (encList stick sep l₁ ++ bnd :: R) :=
    inert_append hE1 hbR
  have hT1 : ∀ a ∈ encList stick sep l₁, a ∈ ([stick, sep] : List ℕ) := by
    intro a ha; rcases mem_encList ha with rfl | rfl <;> simp
  have hT2 : ∀ a ∈ encList stick sep l₂, a ∈ ([stick, sep] : List ℕ) := by
    intro a ha; rcases mem_encList ha with rfl | rfl <;> simp
  -- the growing control windows of the prefix
  have hdE : ∃ x ∈ (dEnter b).lhs, (lo ≤ x ∧ x < hi) ∧ (lo ≤ x ∧ x < b + 1) :=
    ⟨b, by simp [dEnter], ⟨by omega, by omega⟩, by omega⟩
  have hP1 : LhsMarkedIn lo hi lo (b + 1) (P ++ [dEnter b]) :=
    lhsMarkedIn_append (lhsMarkedIn_mono hP (le_refl _) (by omega))
      (lhsMarkedIn_cons hdE lhsMarkedIn_nil)
  have hTRmark : LhsMarkedIn lo hi lo (b + 2) (travelProg (b + 1) [stick, sep]) := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨b + 1, by simp, ⟨by omega, by omega⟩, by omega⟩
  have hdM : ∃ x ∈ (dMerge b).lhs, (lo ≤ x ∧ x < hi) ∧ (lo ≤ x ∧ x < b + 2) :=
    ⟨b + 1, by simp [dMerge], ⟨by omega, by omega⟩, by omega⟩
  have hP2 : LhsMarkedIn lo hi lo (b + 2)
      (P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b]) :=
    lhsMarkedIn_append
      (lhsMarkedIn_append (lhsMarkedIn_mono hP1 (le_refl _) (by omega)) hTRmark)
      (lhsMarkedIn_cons hdM lhsMarkedIn_nil)
  have hERmark : LhsMarkedIn lo hi lo (b + 3) (eraseProg (b + 2) [stick, sep]) := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨b + 2, by simp, ⟨by omega, by omega⟩, by omega⟩
  have hdT : ∃ x ∈ (dTurn b).lhs, (lo ≤ x ∧ x < hi) ∧ (lo ≤ x ∧ x < b + 3) :=
    ⟨b + 2, by simp [dTurn], ⟨by omega, by omega⟩, by omega⟩
  have hP3 : LhsMarkedIn lo hi lo (b + 3)
      (P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b] ++
        eraseProg (b + 2) [stick, sep] ++ [dTurn b]) :=
    lhsMarkedIn_append
      (lhsMarkedIn_append (lhsMarkedIn_mono hP2 (le_refl _) (by omega)) hERmark)
      (lhsMarkedIn_cons hdT lhsMarkedIn_nil)
  -- the seven decompositions of the emitted program
  have hQ1 : Q = P ++ [dEnter b] ++
      (travelProg (b + 1) [stick, sep] ++
        (dMerge b :: (eraseProg (b + 2) [stick, sep] ++
          (dTurn b :: (travelLeftProg (b + 3) [stick, sep] ++ [dExit b M'])))) ++ S) := by
    rw [hQ, dropProg]; simp
  have hQ2 : Q = P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++
      ((dMerge b :: (eraseProg (b + 2) [stick, sep] ++
        (dTurn b :: (travelLeftProg (b + 3) [stick, sep] ++ [dExit b M'])))) ++ S) := by
    rw [hQ, dropProg]; simp
  have hQ3 : Q = P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b] ++
      (eraseProg (b + 2) [stick, sep] ++
        (dTurn b :: (travelLeftProg (b + 3) [stick, sep] ++ [dExit b M'])) ++ S) := by
    rw [hQ, dropProg]; simp
  have hQ4 : Q = P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b] ++
      eraseProg (b + 2) [stick, sep] ++
      ((dTurn b :: (travelLeftProg (b + 3) [stick, sep] ++ [dExit b M'])) ++ S) := by
    rw [hQ, dropProg]; simp
  have hQ5 : Q = P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b] ++
      eraseProg (b + 2) [stick, sep] ++ [dTurn b] ++
      (travelLeftProg (b + 3) [stick, sep] ++ [dExit b M'] ++ S) := by
    rw [hQ, dropProg]; simp
  have hQ6 : Q = P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b] ++
      eraseProg (b + 2) [stick, sep] ++ [dTurn b] ++
      travelLeftProg (b + 3) [stick, sep] ++ ([dExit b M'] ++ S) := by
    rw [hQ, dropProg]; simp
  have hQ7 : Q = P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b] ++
      eraseProg (b + 2) [stick, sep] ++ [dTurn b] ++
      travelLeftProg (b + 3) [stick, sep] ++ [dExit b M'] ++ S := by
    rw [hQ, dropProg]; simp
  -- move 1: lay the wall
  have hu0 : ctrlOf lo hi
      (b :: (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ bnd :: R)))
      = [b] :=
    ctrlOf_marker inert_nil hmid (by omega) (by omega)
  have hstep1 : step Q
      (b :: (encList stick sep l₁ ++ bnd :: (encList stick sep l₂ ++ bnd :: R)))
      = .next (bnd :: (b + 1) :: (encList stick sep l₁ ++ bnd ::
          (encList stick sep l₂ ++ bnd :: R))) := by
    refine step_seam (r := dEnter b) hQ1 rfl
      (not_applies_of_pinnedAway (pinnedAway_of_lhsMarkedIn hP (by omega)) hu0) ?_
    show rewriteFirst? [b] [bnd, b + 1] ([] ++ b :: _) = _
    rw [rewriteFirst?_single_hit _ List.not_mem_nil
      (not_mem_of_inert hmid (by omega) (by omega))]
    rfl
  -- move 2: travel right across the surviving region
  have hu1 : ctrlOf lo hi (bnd :: (b + 1) :: (encList stick sep l₁ ++ bnd ::
      (encList stick sep l₂ ++ bnd :: R))) = [b + 1] :=
    ctrlOf_marker (A := [bnd]) hbnil hmid (by omega) (by omega)
  have hph1 : Reaches Q
      (bnd :: (b + 1) :: (encList stick sep l₁ ++ bnd ::
        (encList stick sep l₂ ++ bnd :: R)))
      (bnd :: (encList stick sep l₁ ++ (b + 1) :: bnd ::
        (encList stick sep l₂ ++ bnd :: R))) := by
    refine reaches_embed_phase hQ2
      (pinnedAway_of_lhsMarkedIn hP1 (by omega))
      (ctrlOf_travelProg ⟨by omega, by omega⟩ hTctrl) hu1 ?_
    exact travel_reaches_gen (encList stick sep l₁) [bnd]
      (bnd :: (encList stick sep l₂ ++ bnd :: R))
      (not_mem_of_inert hbnil (by omega) (by omega))
      (not_mem_of_inert hbE2bR (by omega) (by omega))
      (not_mem_of_inert hE1 (by omega) (by omega)) hT1
  -- move 3: consume the first boundary, arm the eraser
  have hu2 : ctrlOf lo hi (bnd :: (encList stick sep l₁ ++ (b + 1) :: bnd ::
      (encList stick sep l₂ ++ bnd :: R))) = [b + 1] :=
    ctrlOf_marker (A := bnd :: encList stick sep l₁) hbE1 hbE2bR (by omega) (by omega)
  have hna2 : ¬ Applies (P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep])
      (bnd :: (encList stick sep l₁ ++ (b + 1) :: bnd ::
        (encList stick sep l₂ ++ bnd :: R))) := by
    refine not_applies_append (p := P ++ [dEnter b])
      (q := travelProg (b + 1) [stick, sep])
      (not_applies_of_pinnedAway (pinnedAway_of_lhsMarkedIn hP1 (by omega)) hu2) ?_
    exact not_applies_travelProg (c := bnd) hTbnd
      (not_mem_of_inert hbE1 (by omega) (by omega))
      (not_mem_of_inert hE2bR (by omega) (by omega)) (by omega)
  have hstep2 : step Q (bnd :: (encList stick sep l₁ ++ (b + 1) :: bnd ::
        (encList stick sep l₂ ++ bnd :: R)))
      = .next (bnd :: (encList stick sep l₁ ++ (b + 2) ::
        (encList stick sep l₂ ++ bnd :: R))) := by
    refine step_seam (r := dMerge b) hQ3 rfl hna2 ?_
    show rewriteFirst? [b + 1, bnd] [b + 2]
      ((bnd :: encList stick sep l₁) ++ (b + 1) :: bnd :: _) = _
    rw [rewriteFirst?_pair_hit [b + 2]
      (not_mem_of_inert hbE1 (by omega) (by omega))
      (not_mem_of_inert hE2bR (by omega) (by omega)) (by omega)]
    simp
  -- move 4: erase the discarded region
  have hu3 : ctrlOf lo hi (bnd :: (encList stick sep l₁ ++ (b + 2) ::
      (encList stick sep l₂ ++ bnd :: R))) = [b + 2] :=
    ctrlOf_marker (A := bnd :: encList stick sep l₁) hbE1 hE2bR (by omega) (by omega)
  have hph2 : Reaches Q
      (bnd :: (encList stick sep l₁ ++ (b + 2) ::
        (encList stick sep l₂ ++ bnd :: R)))
      (bnd :: (encList stick sep l₁ ++ (b + 2) :: bnd :: R)) := by
    refine reaches_embed_phase hQ4
      (pinnedAway_of_lhsMarkedIn hP2 (by omega))
      (ctrlOf_eraseProg ⟨by omega, by omega⟩ hTctrl) hu3 ?_
    exact erase_reaches_gen (encList stick sep l₂) (bnd :: encList stick sep l₁)
      (bnd :: R)
      (not_mem_of_inert hbE1 (by omega) (by omega))
      (not_mem_of_inert hbR (by omega) (by omega))
      (not_mem_of_inert hE2 (by omega) (by omega)) hT2
  -- move 5: meet the surviving boundary and turn around
  have hu4 : ctrlOf lo hi (bnd :: (encList stick sep l₁ ++ (b + 2) :: bnd :: R))
      = [b + 2] :=
    ctrlOf_marker (A := bnd :: encList stick sep l₁) hbE1 hbR (by omega) (by omega)
  have hna3 : ¬ Applies (P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++
      [dMerge b] ++ eraseProg (b + 2) [stick, sep])
      (bnd :: (encList stick sep l₁ ++ (b + 2) :: bnd :: R)) := by
    refine not_applies_append
      (p := P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b])
      (q := eraseProg (b + 2) [stick, sep])
      (not_applies_of_pinnedAway (pinnedAway_of_lhsMarkedIn hP2 (by omega)) hu4) ?_
    exact not_applies_eraseProg (c := bnd) hTbnd
      (not_mem_of_inert hbE1 (by omega) (by omega))
      (not_mem_of_inert hR (by omega) (by omega)) (by omega)
  have hstep3 : step Q (bnd :: (encList stick sep l₁ ++ (b + 2) :: bnd :: R))
      = .next (bnd :: (encList stick sep l₁ ++ (b + 3) :: bnd :: R)) := by
    refine step_seam (r := dTurn b) hQ5 rfl hna3 ?_
    show rewriteFirst? [b + 2, bnd] [b + 3, bnd]
      ((bnd :: encList stick sep l₁) ++ (b + 2) :: bnd :: _) = _
    rw [rewriteFirst?_pair_hit [b + 3, bnd]
      (not_mem_of_inert hbE1 (by omega) (by omega))
      (not_mem_of_inert hR (by omega) (by omega)) (by omega)]
    simp
  -- move 6: travel back to the wall
  have hu5 : ctrlOf lo hi (bnd :: (encList stick sep l₁ ++ (b + 3) :: bnd :: R))
      = [b + 3] :=
    ctrlOf_marker (A := bnd :: encList stick sep l₁) hbE1 hbR (by omega) (by omega)
  have hph3 : Reaches Q
      (bnd :: (encList stick sep l₁ ++ (b + 3) :: bnd :: R))
      (bnd :: (b + 3) :: (encList stick sep l₁ ++ bnd :: R)) := by
    refine reaches_embed_phase hQ6
      (pinnedAway_of_lhsMarkedIn hP3 (by omega))
      (ctrlOf_travelLeftProg ⟨by omega, by omega⟩ hTctrl) hu5 ?_
    exact travelLeft_reaches_gen hMT3 (encList stick sep l₁) [bnd] (bnd :: R)
      (not_mem_of_inert hbnil (by omega) (by omega))
      (not_mem_of_inert hbR (by omega) (by omega))
      (not_mem_of_inert hE1 (by omega) (by omega)) hT1
  -- move 7: eat the wall, publish the exit marker
  have hu6 : ctrlOf lo hi
      (bnd :: (b + 3) :: (encList stick sep l₁ ++ bnd :: R)) = [b + 3] :=
    ctrlOf_marker (A := [bnd]) hbnil hE1bR (by omega) (by omega)
  have hna4 : ¬ Applies (P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++
      [dMerge b] ++ eraseProg (b + 2) [stick, sep] ++ [dTurn b] ++
      travelLeftProg (b + 3) [stick, sep])
      (bnd :: (b + 3) :: (encList stick sep l₁ ++ bnd :: R)) := by
    refine not_applies_append
      (p := P ++ [dEnter b] ++ travelProg (b + 1) [stick, sep] ++ [dMerge b] ++
        eraseProg (b + 2) [stick, sep] ++ [dTurn b])
      (q := travelLeftProg (b + 3) [stick, sep])
      (not_applies_of_pinnedAway (pinnedAway_of_lhsMarkedIn hP3 (by omega)) hu6) ?_
    exact not_applies_travelLeftProg (c := bnd) (L := []) hTbnd hTne List.not_mem_nil
      (not_mem_of_inert hE1bR (by omega) (by omega)) (by omega)
  have hstep4 : step Q (bnd :: (b + 3) :: (encList stick sep l₁ ++ bnd :: R))
      = .next (M' :: (encList stick sep l₁ ++ bnd :: R)) := by
    refine step_seam (r := dExit b M') hQ7 rfl hna4 ?_
    show rewriteFirst? (bnd :: (b + 3) :: []) [M'] ([] ++ bnd :: (b + 3) :: _) = _
    rw [rewriteFirst?_pre1 [] [M'] (by omega) (by omega) []
      (encList stick sep l₁ ++ bnd :: R) List.not_mem_nil
      (not_mem_of_inert hE1bR (by omega) (by omega))]
    simp [startsWith]
  exact Reaches.head hstep1
    (hph1.trans (Reaches.head hstep2
      (hph2.trans (Reaches.head hstep3 (hph3.trans (Reaches.single hstep4))))))

/-! ## Disciplines of the two gadgets

`mcompiled_of_solo` asks for `LettersIn`, `SoloProg`, `DoneFree` and
`NonTerminal` on the whole emitted block, so every gadget spliced into a
block has to satisfy them.  `LhsMarkedIn` is not required by
`mcompiled_of_solo`; it is what lets a *later* gadget treat this one as
part of its dormant prefix `P`.

The exit marker `M'` is unconstrained by `join_reaches`/`drop_reaches`, but
`LettersIn` does see it — it is written — so it appears as a hypothesis
here and nowhere else. -/

theorem nonTerminal_joinProg (b M' : ℕ) : NonTerminal (joinProg b M') :=
  nonTerminal_cons rfl
    (nonTerminal_append nonTerminal_travelProg
      (nonTerminal_cons rfl
        (nonTerminal_append nonTerminal_travelLeftProg
          (nonTerminal_cons rfl nonTerminal_nil))))

theorem lettersIn_joinProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 3 ≤ hi) (hM' : M' < dataBound ∨ (lo ≤ M' ∧ M' < hi)) :
    LettersIn lo hi (joinProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hTd : ∀ x ∈ ([stick, sep] : List ℕ), x < dataBound := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  refine lettersIn_cons ⟨?_, ?_⟩
    (lettersIn_append (lettersIn_travelProg ⟨by omega, by omega⟩ hTd)
      (lettersIn_cons ⟨?_, ?_⟩
        (lettersIn_append (lettersIn_travelLeftProg ⟨by omega, by omega⟩ hTd)
          (lettersIn_cons ⟨?_, ?_⟩ lettersIn_nil))))
  · intro x hx
    rw [List.mem_singleton.mp hx]; exact Or.inr ⟨by omega, by omega⟩
  · intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · intro x hx
    rw [List.mem_singleton.mp hx]; exact Or.inr ⟨by omega, by omega⟩
  · intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · intro x hx
    rw [List.mem_singleton.mp hx]; exact hM'

theorem soloProg_joinProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 3 ≤ hi) : SoloProg lo hi (joinProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hTc : ∀ x ∈ ([stick, sep] : List ℕ), ¬ (lo ≤ x ∧ x < hi) := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hbn : ¬ (lo ≤ bnd ∧ bnd < hi) := by omega
  refine soloProg_cons ⟨?_, ?_⟩
    (soloProg_append (soloProg_of_ctrl (ctrlOf_travelProg ⟨by omega, by omega⟩ hTc))
      (soloProg_cons ⟨?_, ?_⟩
        (soloProg_append
          (soloProg_of_ctrl (ctrlOf_travelLeftProg ⟨by omega, by omega⟩ hTc))
          (soloProg_cons ⟨?_, ?_⟩ soloProg_nil))))
  · show (ctrlOf lo hi [b]).length = 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]; rfl
  · show (ctrlOf lo hi [bnd, b + 1]).length ≤ 1
    rw [ctrlOf_pair_right ⟨by omega, by omega⟩ hbn]; simp
  · show (ctrlOf lo hi [b + 1, bnd]).length = 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ hbn]; rfl
  · show (ctrlOf lo hi [b + 2]).length ≤ 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]; simp
  · show (ctrlOf lo hi [bnd, b + 2]).length = 1
    rw [ctrlOf_pair_right ⟨by omega, by omega⟩ hbn]; rfl
  · show (ctrlOf lo hi [M']).length ≤ 1
    by_cases h : lo ≤ M' ∧ M' < hi
    · rw [ctrlOf_singleton_mem h]; simp
    · rw [ctrlOf_singleton_not h]; simp

theorem doneFree_joinProg {d b M' : ℕ} (hdd : dataBound ≤ d)
    (hdb : d < b ∨ b + 3 ≤ d) : DoneFree d (joinProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hTd : ∀ x ∈ ([stick, sep] : List ℕ), d ≠ x := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  refine doneFree_cons ?_
    (doneFree_append (doneFree_travelProg (by rcases hdb with h | h <;> omega) hTd)
      (doneFree_cons ?_
        (doneFree_append
          (doneFree_travelLeftProg (by rcases hdb with h | h <;> omega) hTd)
          (doneFree_cons ?_ doneFree_nil))))
  · intro hx
    have := List.mem_singleton.mp hx
    rcases hdb with h | h <;> omega
  · intro hx
    rcases mem_pair hx with h | h <;> rcases hdb with h' | h' <;> omega
  · intro hx
    rcases mem_pair hx with h | h <;> rcases hdb with h' | h' <;> omega

theorem lhsMarkedIn_joinProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 3 ≤ hi) : LhsMarkedIn lo hi b (b + 3) (joinProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hTc : ∀ x ∈ ([stick, sep] : List ℕ), ¬ (lo ≤ x ∧ x < hi) := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  refine lhsMarkedIn_cons ⟨b, by simp [jEnter], ⟨by omega, by omega⟩, by omega⟩
    (lhsMarkedIn_append
      (lhsMarkedIn_of_ctrl (ctrlOf_travelProg ⟨by omega, by omega⟩ hTc)
        ⟨by omega, by omega⟩)
      (lhsMarkedIn_cons ⟨b + 1, by simp [jMerge], ⟨by omega, by omega⟩, by omega⟩
        (lhsMarkedIn_append
          (lhsMarkedIn_of_ctrl (ctrlOf_travelLeftProg ⟨by omega, by omega⟩ hTc)
            ⟨by omega, by omega⟩)
          (lhsMarkedIn_cons
            ⟨b + 2, by simp [jExit], ⟨by omega, by omega⟩, by omega⟩
            lhsMarkedIn_nil))))

theorem nonTerminal_dropProg (b M' : ℕ) : NonTerminal (dropProg b M') :=
  nonTerminal_cons rfl
    (nonTerminal_append nonTerminal_travelProg
      (nonTerminal_cons rfl
        (nonTerminal_append nonTerminal_eraseProg
          (nonTerminal_cons rfl
            (nonTerminal_append nonTerminal_travelLeftProg
              (nonTerminal_cons rfl nonTerminal_nil))))))

theorem lettersIn_dropProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 4 ≤ hi) (hM' : M' < dataBound ∨ (lo ≤ M' ∧ M' < hi)) :
    LettersIn lo hi (dropProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hTd : ∀ x ∈ ([stick, sep] : List ℕ), x < dataBound := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  refine lettersIn_cons ⟨?_, ?_⟩
    (lettersIn_append (lettersIn_travelProg ⟨by omega, by omega⟩ hTd)
      (lettersIn_cons ⟨?_, ?_⟩
        (lettersIn_append (lettersIn_eraseProg ⟨by omega, by omega⟩ hTd)
          (lettersIn_cons ⟨?_, ?_⟩
            (lettersIn_append
              (lettersIn_travelLeftProg ⟨by omega, by omega⟩ hTd)
              (lettersIn_cons ⟨?_, ?_⟩ lettersIn_nil))))))
  · intro x hx
    rw [List.mem_singleton.mp hx]; exact Or.inr ⟨by omega, by omega⟩
  · intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · intro x hx
    rw [List.mem_singleton.mp hx]; exact Or.inr ⟨by omega, by omega⟩
  · intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · intro x hx
    rw [List.mem_singleton.mp hx]; exact hM'

theorem soloProg_dropProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 4 ≤ hi) : SoloProg lo hi (dropProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hTc : ∀ x ∈ ([stick, sep] : List ℕ), ¬ (lo ≤ x ∧ x < hi) := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  have hbn : ¬ (lo ≤ bnd ∧ bnd < hi) := by omega
  refine soloProg_cons ⟨?_, ?_⟩
    (soloProg_append (soloProg_of_ctrl (ctrlOf_travelProg ⟨by omega, by omega⟩ hTc))
      (soloProg_cons ⟨?_, ?_⟩
        (soloProg_append
          (soloProg_of_ctrl (ctrlOf_eraseProg ⟨by omega, by omega⟩ hTc))
          (soloProg_cons ⟨?_, ?_⟩
            (soloProg_append
              (soloProg_of_ctrl
                (ctrlOf_travelLeftProg ⟨by omega, by omega⟩ hTc))
              (soloProg_cons ⟨?_, ?_⟩ soloProg_nil))))))
  · show (ctrlOf lo hi [b]).length = 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]; rfl
  · show (ctrlOf lo hi [bnd, b + 1]).length ≤ 1
    rw [ctrlOf_pair_right ⟨by omega, by omega⟩ hbn]; simp
  · show (ctrlOf lo hi [b + 1, bnd]).length = 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ hbn]; rfl
  · show (ctrlOf lo hi [b + 2]).length ≤ 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]; simp
  · show (ctrlOf lo hi [b + 2, bnd]).length = 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ hbn]; rfl
  · show (ctrlOf lo hi [b + 3, bnd]).length ≤ 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ hbn]; simp
  · show (ctrlOf lo hi [bnd, b + 3]).length = 1
    rw [ctrlOf_pair_right ⟨by omega, by omega⟩ hbn]; rfl
  · show (ctrlOf lo hi [M']).length ≤ 1
    by_cases h : lo ≤ M' ∧ M' < hi
    · rw [ctrlOf_singleton_mem h]; simp
    · rw [ctrlOf_singleton_not h]; simp

theorem doneFree_dropProg {d b M' : ℕ} (hdd : dataBound ≤ d)
    (hdb : d < b ∨ b + 4 ≤ d) : DoneFree d (dropProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hTd : ∀ x ∈ ([stick, sep] : List ℕ), d ≠ x := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  refine doneFree_cons ?_
    (doneFree_append (doneFree_travelProg (by rcases hdb with h | h <;> omega) hTd)
      (doneFree_cons ?_
        (doneFree_append
          (doneFree_eraseProg (by rcases hdb with h | h <;> omega) hTd)
          (doneFree_cons ?_
            (doneFree_append
              (doneFree_travelLeftProg (by rcases hdb with h | h <;> omega) hTd)
              (doneFree_cons ?_ doneFree_nil))))))
  · intro hx
    have := List.mem_singleton.mp hx
    rcases hdb with h | h <;> omega
  · intro hx
    rcases mem_pair hx with h | h <;> rcases hdb with h' | h' <;> omega
  · intro hx
    rcases mem_pair hx with h | h <;> rcases hdb with h' | h' <;> omega
  · intro hx
    rcases mem_pair hx with h | h <;> rcases hdb with h' | h' <;> omega

theorem lhsMarkedIn_dropProg {lo hi b M' : ℕ} (hd : dataBound ≤ lo) (hlo : lo ≤ b)
    (hhi : b + 4 ≤ hi) : LhsMarkedIn lo hi b (b + 4) (dropProg b M') := by
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hTc : ∀ x ∈ ([stick, sep] : List ℕ), ¬ (lo ≤ x ∧ x < hi) := by
    intro x hx; rcases mem_pair hx with rfl | rfl <;> omega
  refine lhsMarkedIn_cons ⟨b, by simp [dEnter], ⟨by omega, by omega⟩, by omega⟩
    (lhsMarkedIn_append
      (lhsMarkedIn_of_ctrl (ctrlOf_travelProg ⟨by omega, by omega⟩ hTc)
        ⟨by omega, by omega⟩)
      (lhsMarkedIn_cons ⟨b + 1, by simp [dMerge], ⟨by omega, by omega⟩, by omega⟩
        (lhsMarkedIn_append
          (lhsMarkedIn_of_ctrl (ctrlOf_eraseProg ⟨by omega, by omega⟩ hTc)
            ⟨by omega, by omega⟩)
          (lhsMarkedIn_cons
            ⟨b + 2, by simp [dTurn], ⟨by omega, by omega⟩, by omega⟩
            (lhsMarkedIn_append
              (lhsMarkedIn_of_ctrl
                (ctrlOf_travelLeftProg ⟨by omega, by omega⟩ hTc)
                ⟨by omega, by omega⟩)
              (lhsMarkedIn_cons
                ⟨b + 3, by simp [dExit], ⟨by omega, by omega⟩, by omega⟩
                lhsMarkedIn_nil))))))

/-! ## Audit: the gadgets on the real machine

`join_reaches` and `drop_reaches` are statements about `Reaches`.  The
examples below instead *execute* the literal rule list with `run`, so they
check the hand trace against `step`'s actual discipline — first applicable
rule in program order, leftmost occurrence — without going through either
theorem.  Both gadgets are `NonTerminal`, so `run` returns the word at which
nothing applies; when the exit marker lies outside the gadget's own control
window that word is exactly the claimed target.

`scripts/regions_smoke.py` re-runs these checks against an independent
implementation of the semantics over 110592 base/region/frame configurations
and 27648 embeddings in an adversarial dormant prefix.

### `join` at base 4, exit marker 3 -/

example :
    run 50 (joinProg 4 3)
        (4 :: (encList stick sep [2, 0] ++ bnd :: (encList stick sep [1] ++ [2, 9])))
      = some (3 :: (encList stick sep ([2, 0] ++ [1]) ++ [2, 9])) := rfl

/-- Eleven rewrites and one halting step, so twelve units of fuel suffice and
eleven do not.  This pins the trace length, not just its endpoint. -/
example : run 12 (joinProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 9]
    = some [3, 0, 0, 1, 1, 0, 1, 2, 9] := rfl

example : run 11 (joinProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 9] = none := rfl

/-- The boundary really is deleted… -/
example : run 50 (joinProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 9]
    ≠ some [3, 0, 0, 1, 1, 2, 0, 1, 2, 9] := by decide

/-- …and the result is the concatenation, not either half. -/
example : run 50 (joinProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 2, 9]
    ≠ some [3, 0, 0, 1, 1, 2, 9] := by decide

/-! ### `join` at base 7, empty first region, nonempty frame -/

example :
    run 60 (joinProg 7 3)
        (7 :: (encList stick sep [1, 1] ++ bnd :: (encList stick sep [3] ++ [2, 0, 11])))
      = some (3 :: (encList stick sep ([1, 1] ++ [3]) ++ [2, 0, 11])) := rfl

example :
    run 50 (joinProg 7 3)
        (7 :: (encList stick sep [] ++ bnd :: (encList stick sep [0, 2] ++ [])))
      = some (3 :: (encList stick sep ([] ++ [0, 2]) ++ [])) := rfl

/-! ### `join` embedded as `Q = P ++ joinProg b M' ++ S`

`lo = 3`, `hi = 12`, `b = 5`.  `P` is pinned on the control letter `4`, which
lies in `[lo, b)` exactly as `join_reaches` demands and never appears on the
tape; `S` is pinned on `11`, which never appears either. -/

example : LhsMarkedIn 3 12 3 5 [(⟨[4, 0], [4], false⟩ : Rule ℕ)] := by decide

example :
    run 60
        ([(⟨[4, 0], [4], false⟩ : Rule ℕ)] ++ joinProg 5 3 ++
          [(⟨[11], [0], false⟩ : Rule ℕ)])
        (5 :: (encList stick sep [2, 0] ++ bnd :: (encList stick sep [1] ++ [2, 12])))
      = some (3 :: (encList stick sep ([2, 0] ++ [1]) ++ [2, 12])) := rfl

/-! ### `drop` at base 4, exit marker 3 -/

example :
    run 60 (dropProg 4 3)
        (4 :: (encList stick sep [2, 0] ++
          bnd :: (encList stick sep [1, 1] ++ bnd :: [9])))
      = some (3 :: (encList stick sep [2, 0] ++ bnd :: [9])) := rfl

/-- Sixteen rewrites and one halting step. -/
example : run 17 (dropProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 0, 1, 2, 9]
    = some [3, 0, 0, 1, 1, 2, 9] := rfl

example : run 16 (dropProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 0, 1, 2, 9] = none := rfl

/-- The *second* region is the one erased… -/
example : run 60 (dropProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 0, 1, 2, 9]
    ≠ some [3, 0, 1, 0, 1, 2, 9] := by decide

/-- …the surviving boundary is kept… -/
example : run 60 (dropProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 0, 1, 2, 9]
    ≠ some [3, 0, 0, 1, 1, 9] := by decide

/-- …and something really is erased. -/
example : run 60 (dropProg 4 3) [4, 0, 0, 1, 1, 2, 0, 1, 0, 1, 2, 9]
    ≠ some [3, 0, 0, 1, 1, 2, 0, 1, 0, 1, 2, 9] := by decide

/-! ### `drop` with two empty regions, and embedded -/

example :
    run 60 (dropProg 6 3)
        (6 :: (encList stick sep [] ++
          bnd :: (encList stick sep [] ++ bnd :: [0, 10])))
      = some (3 :: (encList stick sep [] ++ bnd :: [0, 10])) := rfl

example :
    run 80
        ([(⟨[4, 1], [4], false⟩ : Rule ℕ)] ++ dropProg 5 3 ++
          [(⟨[11], [0], false⟩ : Rule ℕ)])
        (5 :: (encList stick sep [2, 0] ++
          bnd :: (encList stick sep [1, 1] ++ bnd :: [2, 12])))
      = some (3 :: (encList stick sep [2, 0] ++ bnd :: [2, 12])) := rfl

/-! ### The exit marker is unconstrained, and that is not an oversight

Neither theorem restricts `M'`, so it may land inside `[lo, b)` — exactly the
window `hP` lets the prefix be keyed on.  The examples below take `lo = 3`,
`b = 5`, `M' = 3` and a prefix keyed on `3`, and show both halves of the
situation: the theorems still apply, *and* the prefix really does fire at the
target word.  That is why the dormancy argument runs phase by phase, on the
marker each phase carries, rather than lifting a bare-gadget `Reaches` in one
shot through `reaches_append_right_of_inert` — whose hypothesis quantifies
over every word reachable from the start, the target included, and so would
demand a `PinnedAway lo hi M' P` that is unavailable here.  Phase-wise the
target's dormancy is never wanted: the closing seam step only needs dormancy
at the word before it, which still carries the gadget's own last marker. -/

example : LhsMarkedIn 3 12 3 5 [(⟨[3, 0], [3], false⟩ : Rule ℕ)] := by decide

example :
    Reaches ([(⟨[3, 0], [3], false⟩ : Rule ℕ)] ++ joinProg 5 3 ++ [])
      (5 :: (encList stick sep [2, 0] ++ bnd :: (encList stick sep [1] ++ [])))
      (3 :: (encList stick sep ([2, 0] ++ [1]) ++ [])) :=
  join_reaches (lo := 3) (hi := 12) rfl (by decide) (by decide) (by decide)
    (by decide) [2, 0] [1] (by intro x hx; cases hx)

example :
    Reaches ([(⟨[3, 0], [3], false⟩ : Rule ℕ)] ++ dropProg 5 3 ++ [])
      (5 :: (encList stick sep [2, 0] ++
        bnd :: (encList stick sep [1, 1] ++ bnd :: [])))
      (3 :: (encList stick sep [2, 0] ++ bnd :: [])) :=
  drop_reaches (lo := 3) (hi := 12) rfl (by decide) (by decide) (by decide)
    (by decide) [2, 0] [1, 1] (by intro x hx; cases hx)

/-- The prefix fires at the target, so the one-shot append lift really is
unavailable — the phase-wise argument is doing necessary work. -/
example : Applies [(⟨[3, 0], [3], false⟩ : Rule ℕ)]
    (3 :: (encList stick sep ([2, 0] ++ [1]) ++ ([] : Word ℕ))) :=
  ⟨⟨[3, 0], [3], false⟩, by simp, [3, 0, 1, 1, 0, 1], rfl⟩

/-- The word the closing seam step fires from carries `b + 2 = 7`, the
gadget's own marker, which is what `PinnedAway` is available for. -/
example : ctrlOf 3 12 [bnd, 7, 0, 0, 1, 1, 0, 1] = [7] := by decide

/-! ### The disciplines agree with the kernel at numerals

Each pair instantiates the symbolic lemma and then decides the same statement
outright, so the general proofs are not proving something weaker than the
concrete reading. -/

example : SoloProg 3 8 (joinProg 4 3) :=
  soloProg_joinProg (by decide) (by decide) (by decide)
example : SoloProg 3 8 (joinProg 4 3) := by decide

example : LettersIn 3 8 (joinProg 4 3) :=
  lettersIn_joinProg (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
example : LettersIn 3 8 (joinProg 4 3) := by decide

example : DoneFree 8 (joinProg 4 3) := doneFree_joinProg (by decide) (Or.inr (by decide))
example : DoneFree 8 (joinProg 4 3) := by decide

example : LhsMarkedIn 3 8 4 7 (joinProg 4 3) :=
  lhsMarkedIn_joinProg (by decide) (by decide) (by decide)
example : LhsMarkedIn 3 8 4 7 (joinProg 4 3) := by decide

example : SoloProg 3 9 (dropProg 4 3) :=
  soloProg_dropProg (by decide) (by decide) (by decide)
example : SoloProg 3 9 (dropProg 4 3) := by decide

example : LettersIn 3 9 (dropProg 4 3) :=
  lettersIn_dropProg (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
example : LettersIn 3 9 (dropProg 4 3) := by decide

example : DoneFree 9 (dropProg 4 3) := doneFree_dropProg (by decide) (Or.inr (by decide))
example : DoneFree 9 (dropProg 4 3) := by decide

example : LhsMarkedIn 3 9 4 8 (dropProg 4 3) :=
  lhsMarkedIn_dropProg (by decide) (by decide) (by decide)
example : LhsMarkedIn 3 9 4 8 (dropProg 4 3) := by decide

/-! ### …and every discipline hypothesis is load-bearing

Were any of these provable, the corresponding hypothesis would be dead weight
and the lemma above it suspiciously strong. -/

/-- `soloProg_joinProg` needs `b + 3 ≤ hi`: at `hi = 6` the marker `b + 2` is
outside the control window, so `jExit`'s left side reads *no* control letter
and the `length = 1` clause fails. -/
example : ¬ SoloProg 3 6 (joinProg 4 3) := by decide

/-- …and `lo ≤ b`: at `lo = 6` the marker `b = 4` is below the window. -/
example : ¬ SoloProg 6 9 (joinProg 4 3) := by decide

/-- `soloProg_dropProg` needs `b + 4 ≤ hi`, one wider, because `dropProg` runs
a fourth marker `b + 3`. -/
example : ¬ SoloProg 3 7 (dropProg 4 3) := by decide

/-- `doneFree_joinProg` needs `d ∉ [b, b + 3)`: `d = 5` is the traveller. -/
example : ¬ DoneFree 5 (joinProg 4 3) := by decide

/-- `doneFree_dropProg` needs `d ∉ [b, b + 4)`: `d = 7` is `dropProg`'s
left-traveller, which `joinProg`'s narrower window would have allowed. -/
example : ¬ DoneFree 7 (dropProg 4 3) := by decide

/-- `lettersIn_*` needs `hM'`: an exit marker that is neither a data letter
nor a control letter of `[lo, hi)` violates `LettersIn`. -/
example : ¬ LettersIn 3 8 (joinProg 4 20) := by decide

/-- `lhsMarkedIn_dropProg`'s window is `[b, b + 4)`; `[b, b + 3)` is too
narrow for `dExit`. -/
example : ¬ LhsMarkedIn 3 9 4 7 (dropProg 4 3) := by decide

end Detlovs

end ComputabilityEquivalence
