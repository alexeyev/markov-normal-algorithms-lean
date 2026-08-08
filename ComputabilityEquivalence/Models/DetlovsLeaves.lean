import ComputabilityEquivalence.Models.DetlovsSolo

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false

/-!
# Detlovs-faithful compiler: the leaves

The base functions of Mathlib's vector basis `Nat.Primrec'` — `zero`,
`succ` and `get` (projection) — compiled to normal algorithms and packaged
as `MCompiled` blocks.  Detlovs' Lemma II.4 territory (see
`docs/ARCHITECTURE.md`).

`mcompiled_zero` lives with the block spec
(`Models/DetlovsBlocks.lean`); this file adds

* `mcompiled_succ` — a **one**-rule algorithm.  Because
  `List.replicate (a+1) stick = stick :: List.replicate a stick`,
  prepending a tally and renaming the start marker to the done marker are
  the *same* rewrite, so `⟨[lo], [lo+1, stick], false⟩` is the whole
  successor block and its single step is `rfl`.
* `mcompiled_get` — projection, i.e. block selection.  A thirteen-rule
  algorithm that lays down a unary countdown of `i` separators behind a
  persistent left wall, erases one argument block per unit of countdown,
  then travels across the selected block, erases the rest of the tape up
  to the right wall, and walks the result marker back to the wall.

Two pieces of substrate are proved first because the `get` algorithm is
the first one whose rules are *not* all keyed on distinct markers, so the
`PinnedAway` discipline of `Models/DetlovsSolo.lean` no longer covers
every seam by itself:

* the **seam substrate** (`namespace Markov`): `rewriteFirst?` at a
  marker-headed left side, both hit (`rewriteFirst?_pair_hit`,
  `rewriteFirst?_single_hit`) and miss (`rewriteFirst?_pair_miss`), plus
  the `¬ Applies` combinators (`not_applies_of_all_none`,
  `not_applies_append`, `not_applies_singleton`) needed to retire the one
  or two same-marker rules a seam's prefix can contain.  `step_embed`
  then generalises `step_embed_phase` from `PinnedAway` to an arbitrary
  proof that the prefix is dormant.
* the **inertness layer**: `Inert lo hi w` says every letter of `w` is
  outside the control interval, so `ctrlOf_marker` reads off a word's
  control projection from its shape alone.  This is what supplies the
  `ctrlOf … = [M]` side condition of every phase embedding without
  re-deriving it per step.
-/

namespace ComputabilityEquivalence

namespace Markov

variable {α : Type} [DecidableEq α]

/-! ## Seam substrate -/

/-- The empty program applies to nothing. -/
theorem not_applies_nil {w : Word α} : ¬ Applies ([] : Program α) w := by
  rintro ⟨r, hr, -⟩
  exact absurd hr List.not_mem_nil

/-- A one-rule non-terminal program steps exactly where its rule rewrites. -/
theorem step_singleton {r : Rule α} {w v : Word α} (hterm : r.terminal = false)
    (h : rewriteFirst? r.lhs r.rhs w = some v) : step [r] w = .next v := by
  simp [step, h, hterm]

-- `not_applies_of_all_none` used to live here; it moved up to
-- `Models/MarkovFrame.lean` (same namespace) once the primitive gadgets of
-- `Models/MarkovPrimitives.lean` started needing it.

theorem not_applies_append {p q : Program α} {w : Word α}
    (hp : ¬ Applies p w) (hq : ¬ Applies q w) : ¬ Applies (p ++ q) w := by
  rintro ⟨r, hr, w', hw'⟩
  rcases List.mem_append.mp hr with h | h
  · exact hp ⟨r, h, w', hw'⟩
  · exact hq ⟨r, h, w', hw'⟩

theorem not_applies_singleton {r : Rule α} {w : Word α}
    (h : rewriteFirst? r.lhs r.rhs w = none) : ¬ Applies [r] w := by
  refine not_applies_of_all_none ?_
  intro r' hr'
  rw [List.mem_singleton.mp hr']
  exact h

theorem rewriteFirst?_pair_hit {M a : α} (r : Word α) {L R : Word α}
    (hL : M ∉ L) (hR : M ∉ R) (hMa : M ≠ a) :
    rewriteFirst? [M, a] r (L ++ M :: a :: R) = some (L ++ (r ++ R)) := by
  have hrest : M ∉ a :: R := by simp [hMa, hR]
  rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
  simp [startsWith]

theorem rewriteFirst?_pair_miss {M a b : α} (r : Word α) {L R : Word α}
    (hL : M ∉ L) (hR : M ∉ R) (hMb : M ≠ b) (hab : a ≠ b) :
    rewriteFirst? [M, a] r (L ++ M :: b :: R) = none := by
  have hrest : M ∉ b :: R := by simp [hMb, hR]
  rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
  simp [startsWith, hab]

theorem rewriteFirst?_single_hit {M : α} (r : Word α) {L R : Word α}
    (hL : M ∉ L) (hR : M ∉ R) :
    rewriteFirst? [M] r (L ++ M :: R) = some (L ++ (r ++ R)) := by
  rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hR]
  simp [startsWith]

end Markov

namespace Detlovs

open Markov

/-! ## Generalized phase embedding

`step_embed_phase` (`Models/DetlovsSolo.lean`) discharges the prefix with
`PinnedAway`, which needs *every* prefix rule to demand a control letter
other than the running marker.  A block whose rules are grouped by marker
breaks that at exactly one place per seam — the loop rules of the group
the seam retires carry the very marker the seam fires on — so the general
form takes the dormancy proof as a hypothesis instead. -/

theorem step_embed {Q P prog S : Program ℕ}
    (hQ : Q = P ++ prog ++ S) {u v : Word ℕ} (hP : ¬ Applies P u)
    (h : step prog u = .next v) : step Q u = .next v := by
  have happ : Applies prog u := applies_of_step_next h
  rw [hQ, List.append_assoc, step_append_right hP, step_append_left happ]
  exact h

/-- A single seam rule inside a larger block: the packaged form of
`step_embed` for a one-rule phase. -/
theorem step_seam {Q P S : Program ℕ} {r : Rule ℕ}
    (hQ : Q = P ++ [r] ++ S) (hterm : r.terminal = false)
    {u v : Word ℕ} (hP : ¬ Applies P u)
    (h : rewriteFirst? r.lhs r.rhs u = some v) : step Q u = .next v :=
  step_embed hQ hP (step_singleton hterm h)

/-- `PinnedAway` extends over a cons when the head rule demands a control
letter other than the marker.  Used where the head rule's *right* side
mentions a bound variable, so the whole `PinnedAway` claim is not closed
and `decide` refuses it, while the tail still is. -/
theorem pinnedAway_cons {lo hi M : ℕ} {r : Rule ℕ} {p : Program ℕ}
    (hr : ∃ x ∈ r.lhs, (lo ≤ x ∧ x < hi) ∧ x ≠ M) (hp : PinnedAway lo hi M p) :
    PinnedAway lo hi M (r :: p) := by
  intro r' hr'
  rcases List.mem_cons.mp hr' with rfl | hm
  · exact hr
  · exact hp r' hm

/-! ### Peeling one rule off a discipline

Same motive as `pinnedAway_cons`: an emitted program whose *first* rule
mentions a bound variable is not a closed term, so `decide` refuses the
whole claim (`Expected type must not contain free variables`) even though
it settles the closed tail.  Each discipline therefore gets a cons lemma,
and a schema's proof is "hand proof for the open head, `decide` for the
tail". -/

theorem lettersIn_cons {lo hi : ℕ} {r : Rule ℕ} {p : Program ℕ}
    (hr : (∀ x ∈ r.lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
          (∀ x ∈ r.rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)))
    (hp : LettersIn lo hi p) : LettersIn lo hi (r :: p) := by
  intro r' hr'
  rcases List.mem_cons.mp hr' with rfl | hm
  · exact hr
  · exact hp r' hm

theorem soloProg_cons {lo hi : ℕ} {r : Rule ℕ} {p : Program ℕ}
    (hr : (ctrlOf lo hi r.lhs).length = 1 ∧ (ctrlOf lo hi r.rhs).length ≤ 1)
    (hp : SoloProg lo hi p) : SoloProg lo hi (r :: p) := by
  intro r' hr'
  rcases List.mem_cons.mp hr' with rfl | hm
  · exact hr
  · exact hp r' hm

theorem doneFree_cons {d : ℕ} {r : Rule ℕ} {p : Program ℕ} (hr : d ∉ r.lhs)
    (hp : DoneFree d p) : DoneFree d (r :: p) := by
  intro r' hr'
  rcases List.mem_cons.mp hr' with rfl | hm
  · exact hr
  · exact hp r' hm

theorem nonTerminal_cons {r : Rule ℕ} {p : Program ℕ} (hr : r.terminal = false)
    (hp : NonTerminal p) : NonTerminal (r :: p) := by
  intro r' hr'
  rcases List.mem_cons.mp hr' with rfl | hm
  · exact hr
  · exact hp r' hm

/-! ## Control-inert words -/

/-- Letters invisible to the control projection of `[lo, hi)`. -/
def Inert (lo hi : ℕ) (w : Word ℕ) : Prop := ∀ x ∈ w, x < lo ∨ hi ≤ x

theorem inert_of_frameOK {lo hi : ℕ} {s : Word ℕ} (h : FrameOK lo hi s) :
    Inert lo hi s := h

theorem ctrlOf_eq_nil_of_inert {lo hi : ℕ} {w : Word ℕ} (h : Inert lo hi w) :
    ctrlOf lo hi w = [] :=
  ctrlOf_eq_nil fun x hx => by rcases h x hx with h' | h' <;> omega

theorem not_mem_of_inert {lo hi M : ℕ} {w : Word ℕ} (h : Inert lo hi w)
    (h1 : lo ≤ M) (h2 : M < hi) : M ∉ w := by
  intro hm
  rcases h M hm with h' | h' <;> omega

theorem inert_nil {lo hi : ℕ} : Inert lo hi ([] : Word ℕ) := by
  intro x hx; exact absurd hx List.not_mem_nil

theorem inert_cons {lo hi a : ℕ} {w : Word ℕ} (ha : a < lo ∨ hi ≤ a)
    (h : Inert lo hi w) : Inert lo hi (a :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

theorem inert_append {lo hi : ℕ} {u v : Word ℕ} (h1 : Inert lo hi u)
    (h2 : Inert lo hi v) : Inert lo hi (u ++ v) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem inert_replicate {lo hi a : ℕ} (ha : a < lo ∨ hi ≤ a) (n : ℕ) :
    Inert lo hi (List.replicate n a) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  exact ha

theorem inert_bnd {lo hi : ℕ} (h : bnd < lo) : Inert lo hi [bnd] :=
  inert_cons (Or.inl h) inert_nil

theorem inert_encList {lo hi : ℕ} (hst : stick < lo) (hsp : sep < lo)
    (l : List ℕ) : Inert lo hi (encList stick sep l) := by
  intro x hx
  rcases mem_encList hx with rfl | rfl
  · exact Or.inl hst
  · exact Or.inl hsp

/-- The exact control reading of a word with a single marker in it. -/
theorem ctrlOf_marker {lo hi M : ℕ} {A B : Word ℕ} (hA : Inert lo hi A)
    (hB : Inert lo hi B) (h1 : lo ≤ M) (h2 : M < hi) :
    ctrlOf lo hi (A ++ M :: B) = [M] := by
  rw [ctrlOf_append, ctrlOf_cons, if_pos ⟨h1, h2⟩, ctrlOf_eq_nil_of_inert hA,
    ctrlOf_eq_nil_of_inert hB]
  rfl

/-! ## The successor block -/

/-- Successor: a single rule.  Prepending one `stick` to the unary block and
renaming the start marker to the done marker are the *same* rewrite, because
`List.replicate (a+1) stick = stick :: List.replicate a stick`. -/
def succProg : Program ℕ := [⟨[3], [4, stick], false⟩]

/-- The single step of `succProg`, on a symbolic block length. -/
theorem step_succProg (a : ℕ) (suffix : Word ℕ) :
    step succProg (cword 3 [a] suffix) = .next (cword 4 [a + 1] suffix) := rfl

theorem mcompiled_succ : MCompiled 1 (fun v => Part.some (v.head + 1)) := by
  refine mcompiled_of_solo (prog := succProg) (lo := 3) (hi := 5)
    (le_refl _) (by omega) (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · intro v suffix _ y hy
    rw [Part.mem_some_iff] at hy
    subst hy
    obtain ⟨l, hl⟩ := v
    match l, hl with
    | [a], _ => exact Reaches.single (step_succProg a suffix)
  · intro _ _ _ _ _ _
    trivial

/-! ## The projection block

`get i` selects the `i`-th argument block.  Control interval `[3, 10)`:

| letter | role |
|---|---|
| `3` | start marker (the calling convention's `lo`) |
| `4` | done marker (`lo + 1`) |
| `6` | countdown marker — sits just left of the next argument block |
| `5` | eraser for one skipped block |
| `7` | traveller across the selected block |
| `8` | eraser for everything right of the selected block |
| `9` | left-traveller carrying the result marker back to the wall |

and the data letters `stick = 0`, `sep = 1`, `bnd = 2` as everywhere.

The prologue rule `gR1` rewrites the start marker into a **persistent left
wall** `bnd`, a unary countdown of `i` separators, and the countdown marker
`6`.  Each countdown round (`get_round`) spends one countdown separator and
erases one argument block; when the countdown is exhausted the wall itself
is what the countdown marker meets, which is the branch `get_exit` takes.
That the wall is a `bnd` and not a fresh letter is what lets the final rule
`gR7 = ⟨[bnd, 9], [4], false⟩` consume it and publish the result in one
rewrite.

The thirteen rules are a *flat list literal* grouped by marker.  Every
`P ++ phase ++ S` decomposition a seam or phase embedding needs therefore
holds by `rfl`, and the four multi-rule phases are literally
`MarkovPrimitives`' gadgets (checked by `rfl` below), so their reach
lemmas apply verbatim through `reaches_embed_phase`. -/

def gR1 (i : ℕ) : Rule ℕ := ⟨[3], (bnd :: List.replicate i sep) ++ [6], false⟩
def gR2 : Rule ℕ := ⟨[sep, 6], [5], false⟩
def gR3 : Rule ℕ := ⟨[bnd, 6], [bnd, 7], false⟩
def gE5 : Rule ℕ := ⟨[5, stick], [5], false⟩
def gR4 : Rule ℕ := ⟨[5, sep], [6], false⟩
def gT7 : Rule ℕ := ⟨[7, stick], [stick, 7], false⟩
def gR5 : Rule ℕ := ⟨[7, sep], [sep, 8], false⟩
def gE8a : Rule ℕ := ⟨[8, stick], [8], false⟩
def gE8b : Rule ℕ := ⟨[8, sep], [8], false⟩
def gR6 : Rule ℕ := ⟨[8, bnd], [9, bnd], false⟩
def gL9a : Rule ℕ := ⟨[stick, 9], [9, stick], false⟩
def gL9b : Rule ℕ := ⟨[sep, 9], [9, sep], false⟩
def gR7 : Rule ℕ := ⟨[bnd, 9], [4], false⟩

/-- The projection algorithm for index `i`. -/
def getProg (i : ℕ) : Program ℕ :=
  [gR1 i, gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b, gR6, gL9a, gL9b, gR7]

/-! ### The multi-rule phases are exactly the library gadgets -/

example : eraseProg 5 [stick] = [gE5] := rfl
example : travelProg 7 [stick] = [gT7] := rfl
example : eraseProg 8 [stick, sep] = [gE8a, gE8b] := rfl
example : travelLeftProg 9 [stick, sep] = [gL9a, gL9b] := rfl

/-! ### The prologue rule's syntactic obligations

`gR1 i` is the one rule of the block whose right side mentions `i`, so
every discipline claim about it is open and `decide` refuses it.  These
three lemmas are the hand proofs; the twelve-rule tail is closed. -/

/-- `gR1` demands the start marker, so it is dormant under any other
marker.  Every seam and phase of the block runs under marker `5`–`9`. -/
theorem pinnedAway_gR1 {i M : ℕ} (hM : M ≠ 3) {p : Program ℕ}
    (hp : PinnedAway 3 10 M p) : PinnedAway 3 10 M (gR1 i :: p) :=
  pinnedAway_cons ⟨3, List.mem_singleton_self 3, ⟨by omega, by omega⟩,
    fun e => hM e.symm⟩ hp

theorem lettersIn_gR1 (i : ℕ) :
    (∀ x ∈ (gR1 i).lhs, x < dataBound ∨ (3 ≤ x ∧ x < 10)) ∧
    (∀ x ∈ (gR1 i).rhs, x < dataBound ∨ (3 ≤ x ∧ x < 10)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [List.mem_singleton.mp hx]; right; omega
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · left; decide
    · rw [List.eq_of_mem_replicate hx]; left; decide
  · rw [List.mem_singleton.mp hx]; right; omega

theorem ctrlOf_gR1_rhs (i : ℕ) : ctrlOf 3 10 (gR1 i).rhs = [6] := by
  show ctrlOf 3 10 ((bnd :: List.replicate i sep) ++ [6]) = [6]
  rw [ctrlOf_append]
  rw [ctrlOf_eq_nil (w := bnd :: List.replicate i sep) ?_]
  · rfl
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · rw [List.eq_of_mem_replicate hx]; decide

/-! ### The loaded word -/

/-- Mid-run: the persistent left wall, `k` countdown separators still to
spend, the countdown marker, the remaining argument blocks, the right wall
and the caller's frame. -/
def getW (k : ℕ) (l : List ℕ) (suffix : Word ℕ) : Word ℕ :=
  (bnd :: List.replicate k sep) ++ (6 :: (encList stick sep l ++ bnd :: suffix))

/-- The same word regrouped so the countdown marker sits at the end of the
prologue rule's right side — the shape `gR1` actually produces. -/
theorem getW_eq (k : ℕ) (l : List ℕ) (suffix : Word ℕ) :
    getW k l suffix
      = ((bnd :: List.replicate k sep) ++ [6])
        ++ (encList stick sep l ++ bnd :: suffix) := by
  show (bnd :: List.replicate k sep)
      ++ (6 :: (encList stick sep l ++ bnd :: suffix)) = _
  rw [List.append_assoc]
  rfl

/-- The same word regrouped so the *last* countdown separator sits just
left of the countdown marker — the shape `get_round` consumes. -/
theorem getW_succ_cons (k m : ℕ) (l : List ℕ) (suffix : Word ℕ) :
    getW (k + 1) (m :: l) suffix
      = (bnd :: List.replicate k sep) ++
        (sep :: 6 :: (List.replicate m stick ++
          (sep :: (encList stick sep l ++ bnd :: suffix)))) := by
  show (bnd :: List.replicate (k + 1) sep)
      ++ (6 :: (encList stick sep (m :: l) ++ bnd :: suffix)) = _
  rw [List.replicate_succ']
  simp [encList]

/-! ### Prologue -/

/-- One step: the start marker becomes wall, countdown, countdown marker.
The prefix is empty, so no dormancy argument is needed. -/
theorem get_prologue (i : ℕ) (l : List ℕ) (suffix : Word ℕ)
    (hs : FrameOK 3 10 suffix) :
    step (getProg i) (cword 3 l suffix) = .next (getW i l suffix) := by
  have hsuf : Inert 3 10 suffix := inert_of_frameOK hs
  have hR : Inert 3 10 (encList stick sep l ++ bnd :: suffix) :=
    inert_append (inert_encList (by decide) (by decide) l) (inert_cons (by decide) hsuf)
  have hR3 : (3 : ℕ) ∉ encList stick sep l ++ bnd :: suffix :=
    not_mem_of_inert hR (by omega) (by omega)
  have hnil3 : (3 : ℕ) ∉ ([] : Word ℕ) := by simp
  refine step_seam (P := []) rfl rfl not_applies_nil ?_
  rw [getW_eq]
  show rewriteFirst? [3] ((bnd :: List.replicate i sep) ++ [6])
      ([] ++ 3 :: (encList stick sep l ++ bnd :: suffix)) = _
  rw [rewriteFirst?_single_hit _ hnil3 hR3]
  rfl

/-! ### One countdown round -/

/-- Spend one countdown separator and erase the argument block it stands
for, re-arming the countdown marker.  Three moves: seam `gR2` retires the
separator and arms the eraser `5`; phase `gE5` eats the block's tallies;
seam `gR4` eats the block's separator and restores marker `6`.

The `gR4` seam is the first place `PinnedAway` alone does not close the
prefix: `gE5` carries the *same* marker `5` the seam fires on, so it is
retired by an explicit `rewriteFirst?` miss instead. -/
theorem get_round (i : ℕ) {L Y : Word ℕ} (hL : Inert 3 10 L) (hY : Inert 3 10 Y)
    (m : ℕ) :
    Reaches (getProg i) (L ++ (sep :: 6 :: (List.replicate m stick ++ (sep :: Y))))
      (L ++ (6 :: Y)) := by
  have hstk : Inert 3 10 (List.replicate m stick) := inert_replicate (by decide) m
  have hsepY : Inert 3 10 (sep :: Y) := inert_cons (by decide) hY
  have hX : Inert 3 10 (List.replicate m stick ++ (sep :: Y)) := inert_append hstk hsepY
  have hL5 : (5 : ℕ) ∉ L := not_mem_of_inert hL (by omega) (by omega)
  have hL6 : (6 : ℕ) ∉ L := not_mem_of_inert hL (by omega) (by omega)
  have hY5 : (5 : ℕ) ∉ Y := not_mem_of_inert hY (by omega) (by omega)
  have hX6 : (6 : ℕ) ∉ List.replicate m stick ++ (sep :: Y) :=
    not_mem_of_inert hX (by omega) (by omega)
  have hstk5 : (5 : ℕ) ∉ List.replicate m stick :=
    not_mem_of_inert hstk (by omega) (by omega)
  have hsepY5 : (5 : ℕ) ∉ sep :: Y := not_mem_of_inert hsepY (by omega) (by omega)
  -- control readings
  have hu0 : ctrlOf 3 10 (L ++ (sep :: 6 :: (List.replicate m stick ++ (sep :: Y))))
      = [6] := by
    have he : L ++ (sep :: 6 :: (List.replicate m stick ++ (sep :: Y)))
        = (L ++ [sep]) ++ (6 :: (List.replicate m stick ++ (sep :: Y))) := by
      simp
    rw [he]
    exact ctrlOf_marker (inert_append hL (inert_cons (by decide) inert_nil)) hX
      (by omega) (by omega)
  have hu1 : ctrlOf 3 10 (L ++ (5 :: (List.replicate m stick ++ (sep :: Y)))) = [5] :=
    ctrlOf_marker hL hX (by omega) (by omega)
  have hu2 : ctrlOf 3 10 (L ++ (5 :: sep :: Y)) = [5] :=
    ctrlOf_marker hL hsepY (by omega) (by omega)
  -- seam gR2 : consume a countdown separator, arm the eraser
  have hstep1 : step (getProg i)
      (L ++ (sep :: 6 :: (List.replicate m stick ++ (sep :: Y))))
      = .next (L ++ (5 :: (List.replicate m stick ++ (sep :: Y)))) := by
    refine step_seam (P := [gR1 i]) rfl rfl
      (not_applies_of_pinnedAway (pinnedAway_gR1 (by omega) (by decide)) hu0) ?_
    show rewriteFirst? (sep :: 6 :: []) [5] (L ++ sep :: 6 :: _) = _
    rw [rewriteFirst?_pre1 [] [5] (by decide) (by decide) L _ hL6 hX6]
    simp [startsWith]
  -- phase gE5 : erase the skipped block
  have hph1 : Reaches (getProg i) (L ++ (5 :: (List.replicate m stick ++ (sep :: Y))))
      (L ++ (5 :: sep :: Y)) := by
    refine reaches_embed_phase (P := [gR1 i, gR2, gR3]) (prog := eraseProg 5 [stick])
      rfl (pinnedAway_gR1 (by omega) (by decide)) (by decide) hu1 ?_
    exact erase_reaches_gen (List.replicate m stick) L (sep :: Y) hL5 hsepY5 hstk5
      (fun a ha => by rw [List.eq_of_mem_replicate ha]; exact List.mem_singleton_self _)
  -- seam gR4 : erase the block separator, re-arm the countdown marker
  have hmissE5 : rewriteFirst? gE5.lhs gE5.rhs (L ++ (5 :: sep :: Y)) = none := by
    show rewriteFirst? [5, stick] [5] (L ++ 5 :: sep :: Y) = none
    exact rewriteFirst?_pair_miss [5] hL5 hY5 (by decide) (by decide)
  have hstep2 : step (getProg i) (L ++ (5 :: sep :: Y)) = .next (L ++ (6 :: Y)) := by
    refine step_seam (P := [gR1 i, gR2, gR3, gE5]) rfl rfl ?_ ?_
    · exact not_applies_append (p := [gR1 i, gR2, gR3]) (q := [gE5])
        (not_applies_of_pinnedAway (pinnedAway_gR1 (by omega) (by decide)) hu2)
        (not_applies_singleton hmissE5)
    · show rewriteFirst? [5, sep] [6] (L ++ 5 :: sep :: Y) = some (L ++ 6 :: Y)
      exact rewriteFirst?_pair_hit [6] hL5 hY5 (by decide)
  exact Reaches.head hstep1 (hph1.trans (Reaches.single hstep2))

/-- The countdown: spend `k` separators, discarding the first `k` argument
blocks.  Induction on `k`, generalizing the argument list. -/
theorem get_countdown (i : ℕ) (suffix : Word ℕ) (hs : FrameOK 3 10 suffix) :
    ∀ (k : ℕ) (l : List ℕ), k ≤ l.length →
      Reaches (getProg i) (getW k l suffix) (getW 0 (l.drop k) suffix) := by
  have hsuf : Inert 3 10 suffix := inert_of_frameOK hs
  intro k
  induction k with
  | zero => intro l _; exact Reaches.refl _
  | succ k ih =>
    intro l hk
    cases l with
    | nil => exact absurd hk (by simp)
    | cons m l' =>
      have hk' : k ≤ l'.length := by simpa using hk
      have hL : Inert 3 10 (bnd :: List.replicate k sep) :=
        inert_cons (by decide) (inert_replicate (by decide) k)
      have hY : Inert 3 10 (encList stick sep l' ++ bnd :: suffix) :=
        inert_append (inert_encList (by decide) (by decide) l')
          (inert_cons (by decide) hsuf)
      have hmid : Reaches (getProg i) (getW (k + 1) (m :: l') suffix)
          (getW k l' suffix) := by
        rw [getW_succ_cons]
        exact get_round i hL hY m
      exact hmid.trans (ih l' hk')

/-! ### Exit -/

/-- The countdown is spent: the countdown marker meets the wall.  Four
moves and three phases: seam `gR3` hands over to the traveller `7`; phase
`gT7` carries it across the selected block's tallies; seam `gR5` crosses
the block separator and arms the right-hand eraser `8`; phase `gE8` eats
everything up to the right wall; seam `gR6` turns at the wall into the
left-traveller `9`; phase `gL9` carries it back over the result; seam
`gR7` eats the left wall and publishes the done marker. -/
theorem get_exit (i m : ℕ) {Z R : Word ℕ} (hZ : Inert 3 10 Z) (hR : Inert 3 10 R)
    (hZT : ∀ a ∈ Z, a ∈ [stick, sep]) :
    Reaches (getProg i)
      (bnd :: 6 :: (List.replicate m stick ++ (sep :: (Z ++ (bnd :: R)))))
      (4 :: ((List.replicate m stick ++ [sep]) ++ (bnd :: R))) := by
  set W : Word ℕ := Z ++ (bnd :: R) with hWdef
  have hbndR : Inert 3 10 (bnd :: R) := inert_cons (by decide) hR
  have hW : Inert 3 10 W := inert_append hZ hbndR
  have hstk : Inert 3 10 (List.replicate m stick) := inert_replicate (by decide) m
  have hsepW : Inert 3 10 (sep :: W) := inert_cons (by decide) hW
  have hX : Inert 3 10 (List.replicate m stick ++ (sep :: W)) := inert_append hstk hsepW
  have hA : Inert 3 10 ([bnd] : Word ℕ) := inert_bnd (by decide)
  have hBS : Inert 3 10 (bnd :: List.replicate m stick) := inert_cons (by decide) hstk
  have hLp : Inert 3 10 ((bnd :: List.replicate m stick) ++ [sep]) :=
    inert_append hBS (inert_cons (by decide) inert_nil)
  have hRR : Inert 3 10 ((List.replicate m stick ++ [sep]) ++ (bnd :: R)) :=
    inert_append (inert_append hstk (inert_cons (by decide) inert_nil)) hbndR
  -- not-mem facts
  have hX6 : (6 : ℕ) ∉ List.replicate m stick ++ (sep :: W) :=
    not_mem_of_inert hX (by omega) (by omega)
  have hnil6 : (6 : ℕ) ∉ ([] : Word ℕ) := by simp
  have hnil9 : (9 : ℕ) ∉ ([] : Word ℕ) := by simp
  have hA7 : (7 : ℕ) ∉ ([bnd] : Word ℕ) := not_mem_of_inert hA (by omega) (by omega)
  have hsepW7 : (7 : ℕ) ∉ sep :: W := not_mem_of_inert hsepW (by omega) (by omega)
  have hstk7 : (7 : ℕ) ∉ List.replicate m stick :=
    not_mem_of_inert hstk (by omega) (by omega)
  have hBS7 : (7 : ℕ) ∉ bnd :: List.replicate m stick :=
    not_mem_of_inert hBS (by omega) (by omega)
  have hW7 : (7 : ℕ) ∉ W := not_mem_of_inert hW (by omega) (by omega)
  have hLp8 : (8 : ℕ) ∉ (bnd :: List.replicate m stick) ++ [sep] :=
    not_mem_of_inert hLp (by omega) (by omega)
  have hZ8 : (8 : ℕ) ∉ Z := not_mem_of_inert hZ (by omega) (by omega)
  have hbndR8 : (8 : ℕ) ∉ bnd :: R := not_mem_of_inert hbndR (by omega) (by omega)
  have hR8 : (8 : ℕ) ∉ R := not_mem_of_inert hR (by omega) (by omega)
  have hLp9 : (9 : ℕ) ∉ (bnd :: List.replicate m stick) ++ [sep] :=
    not_mem_of_inert hLp (by omega) (by omega)
  have hA9 : (9 : ℕ) ∉ ([bnd] : Word ℕ) := not_mem_of_inert hA (by omega) (by omega)
  have hbndR9 : (9 : ℕ) ∉ bnd :: R := not_mem_of_inert hbndR (by omega) (by omega)
  have hmid9 : (9 : ℕ) ∉ List.replicate m stick ++ [sep] :=
    not_mem_of_inert (inert_append hstk (inert_cons (by decide) inert_nil))
      (by omega) (by omega)
  have hRR9 : (9 : ℕ) ∉ (List.replicate m stick ++ [sep]) ++ (bnd :: R) :=
    not_mem_of_inert hRR (by omega) (by omega)
  -- seam gR3 : the countdown is spent; hand over to the traveller
  have hu0 : ctrlOf 3 10 (bnd :: 6 :: (List.replicate m stick ++ (sep :: W))) = [6] :=
    ctrlOf_marker hA hX (by omega) (by omega)
  have hmissR2 : rewriteFirst? gR2.lhs gR2.rhs
      (bnd :: 6 :: (List.replicate m stick ++ (sep :: W))) = none := by
    show rewriteFirst? (sep :: 6 :: []) [5] ([] ++ bnd :: 6 :: _) = none
    rw [rewriteFirst?_pre1 [] [5] (by decide) (by decide) [] _ hnil6 hX6]
    simp [startsWith, sep, bnd]
  have hstep1 : step (getProg i) (bnd :: 6 :: (List.replicate m stick ++ (sep :: W)))
      = .next (bnd :: 7 :: (List.replicate m stick ++ (sep :: W))) := by
    refine step_seam (P := [gR1 i, gR2]) rfl rfl ?_ ?_
    · exact not_applies_append (p := [gR1 i]) (q := [gR2])
        (not_applies_of_pinnedAway (pinnedAway_gR1 (by omega) (by decide)) hu0)
        (not_applies_singleton hmissR2)
    · show rewriteFirst? (bnd :: 6 :: []) [bnd, 7] ([] ++ bnd :: 6 :: _) = _
      rw [rewriteFirst?_pre1 [] [bnd, 7] (by decide) (by decide) [] _ hnil6 hX6]
      simp [startsWith]
  -- phase gT7 : travel right across the selected block
  have hu1 : ctrlOf 3 10 (bnd :: 7 :: (List.replicate m stick ++ (sep :: W))) = [7] :=
    ctrlOf_marker hA hX (by omega) (by omega)
  have hph1 : Reaches (getProg i) (bnd :: 7 :: (List.replicate m stick ++ (sep :: W)))
      ((bnd :: List.replicate m stick) ++ (7 :: sep :: W)) := by
    refine reaches_embed_phase (P := [gR1 i, gR2, gR3, gE5, gR4])
      (prog := travelProg 7 [stick]) rfl (pinnedAway_gR1 (by omega) (by decide))
      (by decide) hu1 ?_
    exact travel_reaches_gen (List.replicate m stick) [bnd] (sep :: W) hA7 hsepW7 hstk7
      (fun a ha => by rw [List.eq_of_mem_replicate ha]; exact List.mem_singleton_self _)
  -- seam gR5 : cross the block separator, arm the right-hand eraser
  have hu2 : ctrlOf 3 10 ((bnd :: List.replicate m stick) ++ (7 :: sep :: W)) = [7] :=
    ctrlOf_marker hBS hsepW (by omega) (by omega)
  have hmissT7 : rewriteFirst? gT7.lhs gT7.rhs
      ((bnd :: List.replicate m stick) ++ (7 :: sep :: W)) = none := by
    show rewriteFirst? [7, stick] [stick, 7]
      ((bnd :: List.replicate m stick) ++ 7 :: sep :: W) = none
    exact rewriteFirst?_pair_miss [stick, 7] hBS7 hW7 (by decide) (by decide)
  have hstep2 : step (getProg i) ((bnd :: List.replicate m stick) ++ (7 :: sep :: W))
      = .next ((bnd :: List.replicate m stick) ++ (sep :: 8 :: W)) := by
    refine step_seam (P := [gR1 i, gR2, gR3, gE5, gR4, gT7]) rfl rfl ?_ ?_
    · exact not_applies_append (p := [gR1 i, gR2, gR3, gE5, gR4]) (q := [gT7])
        (not_applies_of_pinnedAway (pinnedAway_gR1 (by omega) (by decide)) hu2)
        (not_applies_singleton hmissT7)
    · show rewriteFirst? [7, sep] [sep, 8]
        ((bnd :: List.replicate m stick) ++ 7 :: sep :: W)
        = some ((bnd :: List.replicate m stick) ++ (sep :: 8 :: W))
      exact rewriteFirst?_pair_hit [sep, 8] hBS7 hW7 (by decide)
  -- phase gE8 : erase everything up to the right wall
  have hreassoc : (bnd :: List.replicate m stick) ++ (sep :: 8 :: W)
      = ((bnd :: List.replicate m stick) ++ [sep]) ++ (8 :: W) := by
    rw [List.append_assoc]; rfl
  have hu3 : ctrlOf 3 10 (((bnd :: List.replicate m stick) ++ [sep]) ++ (8 :: W))
      = [8] := ctrlOf_marker hLp hW (by omega) (by omega)
  have hph2 : Reaches (getProg i) (((bnd :: List.replicate m stick) ++ [sep]) ++ (8 :: W))
      (((bnd :: List.replicate m stick) ++ [sep]) ++ (8 :: bnd :: R)) := by
    refine reaches_embed_phase (P := [gR1 i, gR2, gR3, gE5, gR4, gT7, gR5])
      (prog := eraseProg 8 [stick, sep]) rfl (pinnedAway_gR1 (by omega) (by decide))
      (by decide) hu3 ?_
    exact erase_reaches_gen Z ((bnd :: List.replicate m stick) ++ [sep]) (bnd :: R)
      hLp8 hbndR8 hZ8 hZT
  -- seam gR6 : hit the wall, hand over to the left-traveller
  have hu4 : ctrlOf 3 10 (((bnd :: List.replicate m stick) ++ [sep]) ++ (8 :: bnd :: R))
      = [8] := ctrlOf_marker hLp hbndR (by omega) (by omega)
  have hmissE8a : rewriteFirst? gE8a.lhs gE8a.rhs
      (((bnd :: List.replicate m stick) ++ [sep]) ++ (8 :: bnd :: R)) = none := by
    show rewriteFirst? [8, stick] [8]
      (((bnd :: List.replicate m stick) ++ [sep]) ++ 8 :: bnd :: R) = none
    exact rewriteFirst?_pair_miss [8] hLp8 hR8 (by decide) (by decide)
  have hmissE8b : rewriteFirst? gE8b.lhs gE8b.rhs
      (((bnd :: List.replicate m stick) ++ [sep]) ++ (8 :: bnd :: R)) = none := by
    show rewriteFirst? [8, sep] [8]
      (((bnd :: List.replicate m stick) ++ [sep]) ++ 8 :: bnd :: R) = none
    exact rewriteFirst?_pair_miss [8] hLp8 hR8 (by decide) (by decide)
  have hstep3 : step (getProg i)
      (((bnd :: List.replicate m stick) ++ [sep]) ++ (8 :: bnd :: R))
      = .next (((bnd :: List.replicate m stick) ++ [sep]) ++ (9 :: bnd :: R)) := by
    refine step_seam (P := [gR1 i, gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b]) rfl rfl ?_ ?_
    · refine not_applies_append (p := [gR1 i, gR2, gR3, gE5, gR4, gT7, gR5])
        (q := [gE8a, gE8b])
        (not_applies_of_pinnedAway (pinnedAway_gR1 (by omega) (by decide)) hu4) ?_
      exact not_applies_append (p := [gE8a]) (q := [gE8b])
        (not_applies_singleton hmissE8a) (not_applies_singleton hmissE8b)
    · show rewriteFirst? [8, bnd] [9, bnd]
        (((bnd :: List.replicate m stick) ++ [sep]) ++ 8 :: bnd :: R)
        = some (((bnd :: List.replicate m stick) ++ [sep]) ++ (9 :: bnd :: R))
      exact rewriteFirst?_pair_hit [9, bnd] hLp8 hR8 (by decide)
  -- phase gL9 : walk the result marker back to the wall
  have hu5 : ctrlOf 3 10 (((bnd :: List.replicate m stick) ++ [sep]) ++ (9 :: bnd :: R))
      = [9] := ctrlOf_marker hLp hbndR (by omega) (by omega)
  have hph3 : Reaches (getProg i)
      (((bnd :: List.replicate m stick) ++ [sep]) ++ (9 :: bnd :: R))
      (bnd :: 9 :: ((List.replicate m stick ++ [sep]) ++ (bnd :: R))) := by
    refine reaches_embed_phase
      (P := [gR1 i, gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b, gR6])
      (prog := travelLeftProg 9 [stick, sep]) rfl
      (pinnedAway_gR1 (by omega) (by decide)) (by decide) hu5 ?_
    exact travelLeft_reaches_gen (by decide) (List.replicate m stick ++ [sep]) [bnd]
      (bnd :: R) hA9 hbndR9 hmid9
      (fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · rw [List.eq_of_mem_replicate ha]; exact List.mem_cons_self
        · rw [List.mem_singleton.mp ha]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  -- seam gR7 : eat the wall and publish the result
  have hu6 : ctrlOf 3 10 (bnd :: 9 :: ((List.replicate m stick ++ [sep]) ++ (bnd :: R)))
      = [9] := ctrlOf_marker hA hRR (by omega) (by omega)
  have hmissL9a : rewriteFirst? gL9a.lhs gL9a.rhs
      (bnd :: 9 :: ((List.replicate m stick ++ [sep]) ++ (bnd :: R))) = none := by
    show rewriteFirst? (stick :: 9 :: []) [9, stick] ([] ++ bnd :: 9 :: _) = none
    rw [rewriteFirst?_pre1 [] [9, stick] (by decide) (by decide) [] _ hnil9 hRR9]
    simp [startsWith, stick, bnd]
  have hmissL9b : rewriteFirst? gL9b.lhs gL9b.rhs
      (bnd :: 9 :: ((List.replicate m stick ++ [sep]) ++ (bnd :: R))) = none := by
    show rewriteFirst? (sep :: 9 :: []) [9, sep] ([] ++ bnd :: 9 :: _) = none
    rw [rewriteFirst?_pre1 [] [9, sep] (by decide) (by decide) [] _ hnil9 hRR9]
    simp [startsWith, sep, bnd]
  have hstep4 : step (getProg i)
      (bnd :: 9 :: ((List.replicate m stick ++ [sep]) ++ (bnd :: R)))
      = .next (4 :: ((List.replicate m stick ++ [sep]) ++ (bnd :: R))) := by
    refine step_seam
      (P := [gR1 i, gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b, gR6, gL9a, gL9b])
      rfl rfl ?_ ?_
    · refine not_applies_append
        (p := [gR1 i, gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b, gR6]) (q := [gL9a, gL9b])
        (not_applies_of_pinnedAway (pinnedAway_gR1 (by omega) (by decide)) hu6) ?_
      exact not_applies_append (p := [gL9a]) (q := [gL9b])
        (not_applies_singleton hmissL9a) (not_applies_singleton hmissL9b)
    · show rewriteFirst? (bnd :: 9 :: []) [4] ([] ++ bnd :: 9 :: _) = _
      rw [rewriteFirst?_pre1 [] [4] (by decide) (by decide) [] _ hnil9 hRR9]
      simp [startsWith]
  refine Reaches.head hstep1 (hph1.trans (Reaches.head hstep2 ?_))
  rw [hreassoc]
  exact hph2.trans (Reaches.head hstep3 (hph3.trans (Reaches.single hstep4)))

/-- Selection: the countdown is spent and the head of the remaining
argument list is the answer. -/
theorem get_select (i m : ℕ) (l₁ : List ℕ) (suffix : Word ℕ)
    (hs : FrameOK 3 10 suffix) :
    Reaches (getProg i) (getW 0 (m :: l₁) suffix) (cword 4 [m] suffix) := by
  have hsuf : Inert 3 10 suffix := inert_of_frameOK hs
  have hZ : Inert 3 10 (encList stick sep l₁) := inert_encList (by decide) (by decide) l₁
  have hstart : getW 0 (m :: l₁) suffix
      = bnd :: 6 :: (List.replicate m stick ++
          (sep :: (encList stick sep l₁ ++ (bnd :: suffix)))) := by
    show (bnd :: List.replicate 0 sep)
        ++ (6 :: (encList stick sep (m :: l₁) ++ bnd :: suffix)) = _
    simp [encList]
  have hend : (4 :: ((List.replicate m stick ++ [sep]) ++ (bnd :: suffix)))
      = cword 4 [m] suffix := by
    show _ = 4 :: encList stick sep [m] ++ bnd :: suffix
    simp [encList]
  rw [hstart, ← hend]
  exact get_exit i m hZ hsuf (fun a ha => by
    rcases mem_encList ha with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self)

/-! ### Syntactic disciplines of the projection block -/

theorem lettersIn_getProg (i : ℕ) : LettersIn 3 10 (getProg i) :=
  lettersIn_cons (lettersIn_gR1 i)
    (by decide : LettersIn 3 10
      [gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b, gR6, gL9a, gL9b, gR7])

theorem soloProg_getProg (i : ℕ) : SoloProg 3 10 (getProg i) := by
  refine soloProg_cons ?_
    (by decide : SoloProg 3 10
      [gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b, gR6, gL9a, gL9b, gR7])
  refine ⟨?_, ?_⟩
  · show (ctrlOf 3 10 [3]).length = 1
    decide
  · rw [ctrlOf_gR1_rhs]
    decide

theorem doneFree_getProg (i : ℕ) : DoneFree 4 (getProg i) := by
  refine doneFree_cons ?_
    (by decide : DoneFree 4
      [gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b, gR6, gL9a, gL9b, gR7])
  show (4 : ℕ) ∉ [3]
  decide

theorem nonTerminal_getProg (i : ℕ) : NonTerminal (getProg i) :=
  nonTerminal_cons rfl
    (by decide : NonTerminal
      [gR2, gR3, gE5, gR4, gT7, gR5, gE8a, gE8b, gR6, gL9a, gL9b, gR7])

/-- **The projection leaf.**  Prologue, `i` countdown rounds, exit. -/
theorem mcompiled_get {n : ℕ} (i : Fin n) :
    MCompiled n (fun v => Part.some (v.get i)) := by
  refine mcompiled_of_solo (prog := getProg (i : ℕ)) (lo := 3) (hi := 10)
    (le_refl _) (by omega) (lettersIn_getProg _) (soloProg_getProg _)
    (doneFree_getProg _) (nonTerminal_getProg _) ?_ ?_
  · intro v suffix hs y hy
    rw [Part.mem_some_iff] at hy
    subst hy
    have hlen : (i : ℕ) < v.toList.length := by
      rw [List.Vector.toList_length]; exact i.2
    have hget : v.get i = v.toList[(i : ℕ)] := by
      rw [List.Vector.get_eq_get_toList, List.get_eq_getElem]
      simp
    refine Reaches.head (get_prologue _ _ _ hs) ?_
    refine (get_countdown _ _ hs (i : ℕ) v.toList (le_of_lt hlen)).trans ?_
    rw [List.drop_eq_getElem_cons hlen, hget]
    exact get_select _ _ _ _ hs
  · intro _ _ _ _ _ _
    trivial

/-! ### Concrete kernel evaluation

`#eval` would only report what the *compiler* computes; these are `rfl`
against explicit literals, so the kernel checks them.  The last one is a
negative control: with the index out of range the algorithm gets stuck on
`[bnd, 7, bnd]`, a word carrying no done marker — exactly what the arity
discipline (`i : Fin n`) is there to rule out. -/

example : run 40 (getProg 0) (cword 3 [2, 5, 3] []) = some (cword 4 [2] []) := rfl
example : run 40 (getProg 1) (cword 3 [2, 5, 3] []) = some (cword 4 [5] []) := rfl
example : run 40 (getProg 2) (cword 3 [2, 5, 3] []) = some (cword 4 [3] []) := rfl
example : run 40 (getProg 2) (cword 3 [2, 5, 3] [77, 88])
    = some (cword 4 [3] [77, 88]) := rfl
example : run 40 (getProg 0) (cword 3 [0] []) = some (cword 4 [0] []) := rfl
example : run 40 (getProg 3) (cword 3 [2, 5, 3] []) = some [bnd, 7, bnd] := rfl

end Detlovs

end ComputabilityEquivalence
