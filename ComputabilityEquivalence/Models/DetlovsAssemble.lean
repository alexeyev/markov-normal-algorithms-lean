import ComputabilityEquivalence.Models.DetlovsLeaves

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false
set_option maxRecDepth 10000

/-!
# Detlovs-faithful compiler: the unary wrapper

Assembly layer of the Detlovs-style constructor-induction proof of the
Markov compilation direction (design overview: `docs/ARCHITECTURE.md`).
A compiled block (`MCompiled 1 f`, `Models/DetlovsBlocks.lean`) speaks the
calling convention `cword lo [n] suffix`; the `MarkovComputes` statement
speaks bare unary words `List.replicate n stick`.  This file closes that
gap with a seven-rule wrapper `wrapProg lo hi prog`, machine-validated in
`scripts/wrap_smoke.py` and by the kernel `run` fixtures at the end of
this file:

* **boot** — the empty-left-side `seedRule` (placed *last*, so it fires
  only where every other rule is dormant — in particular on the bare
  input) plants `hi` at the front; `bootRule` turns it into the start
  marker `lo` plus an end-scout `hi + 1`; `walkRule` carries the scout
  across the sticks; `frameRule` retires it into the frame `sep, bnd`.
  Net effect: `List.replicate n stick` reaches `cword lo [n] []`
  (`boot_reaches`).  While the scout lives, one of `walkRule`/`frameRule`
  always applies ahead of the block, so the block — although its start
  marker is already present — cannot fire early.
* **block** — the block's own run embeds unchanged
  (`block_reaches` via `reaches_embed_interval`): the boot rules are
  pinned in `[hi, hi + 2)`, which nothing the block reaches mentions.
* **exit** — at the done word `cword (lo + 1) [y] []` the block is inert
  (`not_applies_done`), so `doneRule` rewrites the done marker to an
  eraser `hi + 2` — a letter *outside* every rule interval, so nothing
  dormant wakes; `sweepRule` carries it across the answer's sticks, and
  the sole terminal rule `haltRule` consumes eraser and frame together,
  halting on the bare unary answer (`exit_outputs`).
* **divergence** — on an input where the block never sticks
  (the `dom` clause's contrapositive), the wrapper's step *is* the
  block's step forever: `wrap_diverges` runs the progressing-invariant
  tool `not_outputs_of_progressing` over the four-family invariant
  "boot word or block-reachable word", so the wrapper has **no output
  word at all** — the textbook inapplicability convention, which is what
  the strict final statement needs.

`exists_wrapped` packages all four into the interface the final assembly
(`Models/DetlovsMarkov.lean`) consumes: a program over `ℕ` with all rule
letters below an explicit bound `B` (feeding the alphabet truncation),
computing `f` on bare unary words, with no output at all off the domain.
The backward direction of its graph clause is pure determinism:
`outputs_unique` pins any unary output to the forward witness.

The seam substrate gains three generic lemmas: `rewriteFirst?_pair_end`
(a marker-headed pair misses when the marker is last),
`rewriteFirst?_triple_hit`, and `step_seam_halt` (the terminal-seam
analogue of `step_seam`).
-/

namespace ComputabilityEquivalence

namespace Markov

variable {α : Type} [DecidableEq α]

/-- A marker-headed pair misses when the marker is the last letter. -/
theorem rewriteFirst?_pair_end {M a : α} (r : Word α) {L : Word α} (hL : M ∉ L) :
    rewriteFirst? [M, a] r (L ++ [M]) = none := by
  rw [rewriteFirst?_skip _ _ L hL]
  simp [rewriteFirst?, startsWith]

/-- Marker-headed triple hit at the unique occurrence of the marker. -/
theorem rewriteFirst?_triple_hit {M a b : α} (r : Word α) {L R : Word α}
    (hL : M ∉ L) (hR : M ∉ R) (hMa : M ≠ a) (hMb : M ≠ b) :
    rewriteFirst? [M, a, b] r (L ++ M :: a :: b :: R) = some (L ++ (r ++ R)) := by
  have hrest : M ∉ a :: b :: R := by simp [hMa, hMb, hR]
  rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
  simp [startsWith]

/-- A terminal seam: the single rule `r` fires inside `P ++ [r] ++ S` and halts. -/
theorem step_seam_halt {Q P S : Program α} {r : Rule α}
    (hQ : Q = P ++ [r] ++ S) (hterm : r.terminal = true)
    {u v : Word α} (hP : ¬ Applies P u)
    (h : rewriteFirst? r.lhs r.rhs u = some v) : step Q u = .halt v := by
  rw [hQ, List.append_assoc, step_append_right hP]
  simp [step, h, hterm]

end Markov

namespace Detlovs

open Markov

/-! ## The wrapper rules -/

/-- Boot 1: replace the seeded marker `hi` by the start marker `lo` and the
end-scout `hi + 1`. -/
def bootRule (lo hi : ℕ) : Rule ℕ := ⟨[hi], [lo, hi + 1], false⟩

/-- Boot 2: the scout walks right across the sticks. -/
def walkRule (hi : ℕ) : Rule ℕ := ⟨[hi + 1, stick], [stick, hi + 1], false⟩

/-- Boot 3: at the end the scout becomes the frame `sep, bnd`. -/
def frameRule (hi : ℕ) : Rule ℕ := ⟨[hi + 1], [sep, bnd], false⟩

/-- Exit 1: the done marker becomes the eraser `hi + 2`. -/
def doneRule (lo hi : ℕ) : Rule ℕ := ⟨[lo + 1], [hi + 2], false⟩

/-- Exit 2: the eraser walks right across the sticks. -/
def sweepRule (hi : ℕ) : Rule ℕ := ⟨[hi + 2, stick], [stick, hi + 2], false⟩

/-- Exit 3 (the only terminal rule): eraser and frame vanish together,
leaving the bare unary answer. -/
def haltRule (hi : ℕ) : Rule ℕ := ⟨[hi + 2, sep, bnd], [], true⟩

/-- Bootstrap (placed last): on a word none of the other rules touch —
in particular the bare unary input — seed the marker `hi` at the front. -/
def seedRule (hi : ℕ) : Rule ℕ := ⟨[], [hi], false⟩

def bootProg (lo hi : ℕ) : Program ℕ := [bootRule lo hi, walkRule hi, frameRule hi]

def exitProg (lo hi : ℕ) : Program ℕ :=
  [doneRule lo hi, sweepRule hi, haltRule hi, seedRule hi]

/-- The wrapper: boot phase, then the block, then exit phase and bootstrap. -/
def wrapProg (lo hi : ℕ) (p : Program ℕ) : Program ℕ :=
  bootProg lo hi ++ p ++ exitProg lo hi

/-! ## Word-shape helpers -/

private theorem not_mem_replicate_stick {x : ℕ} (n : ℕ) (hx : x ≠ stick) :
    x ∉ List.replicate n stick :=
  fun hm => hx (List.mem_replicate.mp hm).2

private theorem not_mem_walkword {x lo m : ℕ} (k j : ℕ) (hx0 : x ≠ lo) (hx1 : x ≠ stick)
    (hx2 : x ≠ m) :
    x ∉ lo :: (List.replicate k stick ++ m :: List.replicate j stick) := by
  intro hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hx0 rfl
  rcases List.mem_append.mp hm with hm | hm
  · exact hx1 (List.mem_replicate.mp hm).2
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hx2 rfl
  · exact hx1 (List.mem_replicate.mp hm).2

private theorem not_mem_frame {x : ℕ} (m : ℕ) (hx0 : x ≠ stick) (hx1 : x ≠ sep)
    (hx2 : x ≠ bnd) : x ∉ List.replicate m stick ++ [sep, bnd] := by
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hx0 (List.mem_replicate.mp hm).2
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hx1 rfl
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hx2 rfl
  · exact absurd hm List.not_mem_nil

private theorem not_mem_sweepword {x m : ℕ} (k j : ℕ) (hx0 : x ≠ stick) (hx1 : x ≠ sep)
    (hx2 : x ≠ bnd) (hx3 : x ≠ m) :
    x ∉ List.replicate k stick ++ m :: (List.replicate j stick ++ [sep, bnd]) := by
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hx0 (List.mem_replicate.mp hm).2
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hx3 rfl
  · exact not_mem_frame j hx0 hx1 hx2 hm

private theorem not_mem_cword_nil {x M m : ℕ} (hxM : x ≠ M) (hx : dataBound ≤ x) :
    x ∉ cword M [m] [] := by
  intro hm
  have hdb : dataBound = 3 := rfl
  have hst : stick = 0 := rfl
  have hsp : sep = 1 := rfl
  have hbd : bnd = 2 := rfl
  rcases mem_cword x hm with rfl | rfl | rfl | rfl | h
  · exact hxM rfl
  · omega
  · omega
  · omega
  · exact absurd h List.not_mem_nil

private theorem cword_one (M m : ℕ) :
    cword M [m] [] = M :: (List.replicate m stick ++ [sep, bnd]) := by
  simp [cword, encList]

private theorem replicate_shift (k : ℕ) (Y : Word ℕ) :
    List.replicate k stick ++ stick :: Y = List.replicate (k + 1) stick ++ Y := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

private theorem frameok_nil {lo hi : ℕ} : FrameOK lo hi [] :=
  fun _ hx => absurd hx List.not_mem_nil

private theorem bootProg_pinned {lo hi : ℕ} : LhsPinned hi (hi + 2) (bootProg lo hi) := by
  intro r hr
  simp only [bootProg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨hi, by simp [bootRule], by omega⟩
  · exact ⟨hi + 1, by simp [walkRule], by omega⟩
  · exact ⟨hi + 1, by simp [frameRule], by omega⟩

/-! ## The seven step lemmas -/

section Steps

variable {lo hi : ℕ} {p : Program ℕ}

/-- Step 0: on the bare unary input only the bootstrap applies. -/
theorem step_seed (hd3 : dataBound ≤ lo) (hw : lo + 2 ≤ hi) (hpin : LhsPinned lo hi p)
    (n : ℕ) :
    step (wrapProg lo hi p) (List.replicate n stick)
      = .next (hi :: List.replicate n stick) := by
  have hdb : dataBound = 3 := rfl
  have hst : stick = 0 := rfl
  have hP : ¬ Applies (bootProg lo hi ++ p ++ [doneRule lo hi, sweepRule hi, haltRule hi])
      (List.replicate n stick) := by
    refine not_applies_append (not_applies_append ?_ ?_) ?_
    · refine not_applies_of_all_none ?_
      intro r hr
      simp only [bootProg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact rewriteFirst?_not_mem (x := hi) _ (by simp [bootRule]) _
          (not_mem_replicate_stick n (by omega))
      · exact rewriteFirst?_not_mem (x := hi + 1) _ (by simp [walkRule]) _
          (not_mem_replicate_stick n (by omega))
      · exact rewriteFirst?_not_mem (x := hi + 1) _ (by simp [frameRule]) _
          (not_mem_replicate_stick n (by omega))
    · refine not_applies_of_lhsPinned hpin ?_
      intro x hx
      have := (List.mem_replicate.mp hx).2
      omega
    · refine not_applies_of_all_none ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact rewriteFirst?_not_mem (x := lo + 1) _ (by simp [doneRule]) _
          (not_mem_replicate_stick n (by omega))
      · exact rewriteFirst?_not_mem (x := hi + 2) _ (by simp [sweepRule]) _
          (not_mem_replicate_stick n (by omega))
      · exact rewriteFirst?_not_mem (x := hi + 2) _ (by simp [haltRule]) _
          (not_mem_replicate_stick n (by omega))
  refine step_seam (P := bootProg lo hi ++ p ++ [doneRule lo hi, sweepRule hi, haltRule hi])
    (S := []) (r := seedRule hi) (by simp [wrapProg, exitProg]) rfl hP ?_
  show rewriteFirst? [] [hi] (List.replicate n stick) = _
  rw [rewriteFirst?_nil_lhs]
  rfl

/-- Step 1: the seeded marker becomes `lo` plus the end-scout. -/
theorem step_boot (hw : lo + 2 ≤ hi) (n : ℕ) :
    step (wrapProg lo hi p) (hi :: List.replicate n stick)
      = .next (lo :: (hi + 1) :: List.replicate n stick) := by
  have hst : stick = 0 := rfl
  refine step_seam (P := []) (S := [walkRule hi, frameRule hi] ++ p ++ exitProg lo hi)
    (r := bootRule lo hi) (by simp [wrapProg, bootProg]) rfl not_applies_nil ?_
  show rewriteFirst? [hi] [lo, hi + 1] ([] ++ hi :: List.replicate n stick)
      = some ([] ++ ([lo, hi + 1] ++ List.replicate n stick))
  exact rewriteFirst?_single_hit _ (by simp)
    (not_mem_replicate_stick n (by omega))

/-- Step 2: the scout walks one stick to the right. -/
theorem step_walk (hw : lo + 2 ≤ hi) (k j : ℕ) :
    step (wrapProg lo hi p)
        (lo :: (List.replicate k stick ++ (hi + 1) :: List.replicate (j + 1) stick))
      = .next (lo :: (List.replicate (k + 1) stick ++ (hi + 1) :: List.replicate j stick)) := by
  have hst : stick = 0 := rfl
  have hP : ¬ Applies [bootRule lo hi]
      (lo :: (List.replicate k stick ++ (hi + 1) :: List.replicate (j + 1) stick)) :=
    not_applies_singleton (rewriteFirst?_not_mem (x := hi) _ (by simp [bootRule]) _
      (not_mem_walkword k (j + 1) (by omega) (by omega) (by omega)))
  refine step_seam (P := [bootRule lo hi])
    (S := [frameRule hi] ++ p ++ exitProg lo hi)
    (r := walkRule hi) (by simp [wrapProg, bootProg]) rfl hP ?_
  show rewriteFirst? [hi + 1, stick] [stick, hi + 1]
      ((lo :: List.replicate k stick) ++ (hi + 1) :: stick :: List.replicate j stick)
      = some ((lo :: (List.replicate (k + 1) stick ++ (hi + 1) :: List.replicate j stick)))
  have h0 := rewriteFirst?_pair_hit (M := hi + 1) (a := stick) [stick, hi + 1]
    (L := lo :: List.replicate k stick) (R := List.replicate j stick)
    (by
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · omega
      · exact absurd h (not_mem_replicate_stick k (by omega)))
    (not_mem_replicate_stick j (by omega)) (by omega)
  rw [h0]
  show _ = some ((lo :: List.replicate (k + 1) stick) ++ (hi + 1) :: List.replicate j stick)
  rw [show (lo :: List.replicate k stick) ++ ([stick, hi + 1] ++ List.replicate j stick)
      = lo :: (List.replicate k stick ++ stick :: (hi + 1) :: List.replicate j stick) by simp,
    replicate_shift]
  rfl

/-- Step 3: at the right end the scout writes the frame; the calling
convention word is reached. -/
theorem step_frame (hw : lo + 2 ≤ hi) (n : ℕ) :
    step (wrapProg lo hi p) (lo :: (List.replicate n stick ++ [hi + 1]))
      = .next (cword lo [n] []) := by
  have hst : stick = 0 := rfl
  have hP : ¬ Applies [bootRule lo hi, walkRule hi]
      (lo :: (List.replicate n stick ++ [hi + 1])) := by
    refine not_applies_of_all_none ?_
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact rewriteFirst?_not_mem (x := hi) _ (by simp [bootRule]) _
        (not_mem_walkword n 0 (by omega) (by omega) (by omega))
    · show rewriteFirst? [hi + 1, stick] [stick, hi + 1]
          ((lo :: List.replicate n stick) ++ [hi + 1]) = none
      refine rewriteFirst?_pair_end _ ?_
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · omega
      · exact absurd h (not_mem_replicate_stick n (by omega))
  refine step_seam (P := [bootRule lo hi, walkRule hi])
    (S := p ++ exitProg lo hi)
    (r := frameRule hi) (by simp [wrapProg, bootProg]) rfl hP ?_
  show rewriteFirst? [hi + 1] [sep, bnd]
      ((lo :: List.replicate n stick) ++ (hi + 1) :: [])
      = some (cword lo [n] [])
  have h0 := rewriteFirst?_single_hit (M := hi + 1) [sep, bnd]
    (L := lo :: List.replicate n stick) (R := [])
    (by
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · omega
      · exact absurd h (not_mem_replicate_stick n (by omega)))
    List.not_mem_nil
  rw [h0, cword_one]
  rfl

/-- Step 4: at the block's done word the done marker becomes the eraser. -/
theorem step_done (hd3 : dataBound ≤ lo) (hw : lo + 2 ≤ hi) (hpin : LhsPinned lo hi p)
    (hdf : DoneFree (lo + 1) p) (y : ℕ) :
    step (wrapProg lo hi p) (cword (lo + 1) [y] [])
      = .next ((hi + 2) :: (List.replicate y stick ++ [sep, bnd])) := by
  have hdb : dataBound = 3 := rfl
  have hst : stick = 0 := rfl
  have hsp : sep = 1 := rfl
  have hbd : bnd = 2 := rfl
  have hP : ¬ Applies (bootProg lo hi ++ p) (cword (lo + 1) [y] []) := by
    refine not_applies_append ?_ (not_applies_done hd3 hpin hdf frameok_nil)
    refine not_applies_of_all_none ?_
    intro r hr
    simp only [bootProg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact rewriteFirst?_not_mem (x := hi) _ (by simp [bootRule]) _
        (not_mem_cword_nil (by omega) (by omega))
    · exact rewriteFirst?_not_mem (x := hi + 1) _ (by simp [walkRule]) _
        (not_mem_cword_nil (by omega) (by omega))
    · exact rewriteFirst?_not_mem (x := hi + 1) _ (by simp [frameRule]) _
        (not_mem_cword_nil (by omega) (by omega))
  refine step_seam (P := bootProg lo hi ++ p)
    (S := [sweepRule hi, haltRule hi, seedRule hi])
    (r := doneRule lo hi) (by simp [wrapProg, exitProg]) rfl hP ?_
  rw [cword_one]
  show rewriteFirst? [lo + 1] [hi + 2]
      ([] ++ (lo + 1) :: (List.replicate y stick ++ [sep, bnd]))
      = some ([] ++ ([hi + 2] ++ (List.replicate y stick ++ [sep, bnd])))
  exact rewriteFirst?_single_hit _ (by simp)
    (not_mem_frame y (by omega) (by omega) (by omega))

/-- Step 5: the eraser walks one stick to the right. -/
theorem step_sweep (hd3 : dataBound ≤ lo) (hw : lo + 2 ≤ hi) (hpin : LhsPinned lo hi p)
    (k j : ℕ) :
    step (wrapProg lo hi p)
        (List.replicate k stick ++ (hi + 2) :: (List.replicate (j + 1) stick ++ [sep, bnd]))
      = .next (List.replicate (k + 1) stick
          ++ (hi + 2) :: (List.replicate j stick ++ [sep, bnd])) := by
  have hdb : dataBound = 3 := rfl
  have hst : stick = 0 := rfl
  have hsp : sep = 1 := rfl
  have hbd : bnd = 2 := rfl
  have hP : ¬ Applies (bootProg lo hi ++ p ++ [doneRule lo hi])
      (List.replicate k stick ++ (hi + 2) :: (List.replicate (j + 1) stick ++ [sep, bnd])) := by
    refine not_applies_append (not_applies_append ?_ ?_) ?_
    · refine not_applies_of_all_none ?_
      intro r hr
      simp only [bootProg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact rewriteFirst?_not_mem (x := hi) _ (by simp [bootRule]) _
          (not_mem_sweepword k (j + 1) (by omega) (by omega) (by omega) (by omega))
      · exact rewriteFirst?_not_mem (x := hi + 1) _ (by simp [walkRule]) _
          (not_mem_sweepword k (j + 1) (by omega) (by omega) (by omega) (by omega))
      · exact rewriteFirst?_not_mem (x := hi + 1) _ (by simp [frameRule]) _
          (not_mem_sweepword k (j + 1) (by omega) (by omega) (by omega) (by omega))
    · refine not_applies_of_lhsPinned hpin ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := (List.mem_replicate.mp hx).2
        omega
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      rcases List.mem_append.mp hx with hx | hx
      · have := (List.mem_replicate.mp hx).2
        omega
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact absurd hx List.not_mem_nil
    · refine not_applies_of_all_none ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      exact rewriteFirst?_not_mem (x := lo + 1) _ (by simp [doneRule]) _
        (not_mem_sweepword k (j + 1) (by omega) (by omega) (by omega) (by omega))
  refine step_seam (P := bootProg lo hi ++ p ++ [doneRule lo hi])
    (S := [haltRule hi, seedRule hi])
    (r := sweepRule hi) (by simp [wrapProg, exitProg]) rfl hP ?_
  show rewriteFirst? [hi + 2, stick] [stick, hi + 2]
      (List.replicate k stick ++ (hi + 2) :: stick :: (List.replicate j stick ++ [sep, bnd]))
      = some _
  have h0 := rewriteFirst?_pair_hit (M := hi + 2) (a := stick) [stick, hi + 2]
    (L := List.replicate k stick) (R := List.replicate j stick ++ [sep, bnd])
    (not_mem_replicate_stick k (by omega))
    (not_mem_frame j (by omega) (by omega) (by omega)) (by omega)
  rw [h0]
  rw [show List.replicate k stick ++ ([stick, hi + 2] ++ (List.replicate j stick ++ [sep, bnd]))
      = List.replicate k stick ++ stick :: ((hi + 2) :: (List.replicate j stick ++ [sep, bnd]))
      by simp, replicate_shift]

/-- Step 6 (the halt): eraser meets the frame; the terminal rule fires and
leaves the bare unary answer. -/
theorem step_halt_wrap (hd3 : dataBound ≤ lo) (hw : lo + 2 ≤ hi) (hpin : LhsPinned lo hi p)
    (y : ℕ) :
    step (wrapProg lo hi p)
        (List.replicate y stick ++ (hi + 2) :: ([] ++ [sep, bnd]))
      = .halt (List.replicate y stick) := by
  have hdb : dataBound = 3 := rfl
  have hst : stick = 0 := rfl
  have hsp : sep = 1 := rfl
  have hbd : bnd = 2 := rfl
  have hP : ¬ Applies (bootProg lo hi ++ p ++ [doneRule lo hi, sweepRule hi])
      (List.replicate y stick ++ (hi + 2) :: ([] ++ [sep, bnd])) := by
    refine not_applies_append (not_applies_append ?_ ?_) ?_
    · refine not_applies_of_all_none ?_
      intro r hr
      simp only [bootProg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact rewriteFirst?_not_mem (x := hi) _ (by simp [bootRule]) _
          (not_mem_sweepword y 0 (by omega) (by omega) (by omega) (by omega))
      · exact rewriteFirst?_not_mem (x := hi + 1) _ (by simp [walkRule]) _
          (not_mem_sweepword y 0 (by omega) (by omega) (by omega) (by omega))
      · exact rewriteFirst?_not_mem (x := hi + 1) _ (by simp [frameRule]) _
          (not_mem_sweepword y 0 (by omega) (by omega) (by omega) (by omega))
    · refine not_applies_of_lhsPinned hpin ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := (List.mem_replicate.mp hx).2
        omega
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact absurd hx List.not_mem_nil
    · refine not_applies_of_all_none ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact rewriteFirst?_not_mem (x := lo + 1) _ (by simp [doneRule]) _
          (not_mem_sweepword y 0 (by omega) (by omega) (by omega) (by omega))
      · show rewriteFirst? [hi + 2, stick] [stick, hi + 2]
            (List.replicate y stick ++ (hi + 2) :: sep :: [bnd]) = none
        exact rewriteFirst?_pair_miss _ (not_mem_replicate_stick y (by omega))
          (by
            intro hm
            rcases List.mem_cons.mp hm with h | h
            · omega
            · exact absurd h List.not_mem_nil)
          (by omega) (by omega)
  refine step_seam_halt (P := bootProg lo hi ++ p ++ [doneRule lo hi, sweepRule hi])
    (S := [seedRule hi])
    (r := haltRule hi) (by simp [wrapProg, exitProg]) rfl hP ?_
  show rewriteFirst? [hi + 2, sep, bnd] []
      (List.replicate y stick ++ (hi + 2) :: sep :: bnd :: [])
      = some (List.replicate y stick)
  have h0 := rewriteFirst?_triple_hit (M := hi + 2) (a := sep) (b := bnd) []
    (L := List.replicate y stick) (R := [])
    (not_mem_replicate_stick y (by omega)) List.not_mem_nil (by omega) (by omega)
  rw [h0, List.append_nil, List.append_nil]

end Steps

/-! ## Phase runs -/

section Phases

variable {lo hi : ℕ} {p : Program ℕ}

/-- The boot phase: from the bare unary input to the calling convention. -/
theorem boot_reaches (hd3 : dataBound ≤ lo) (hw : lo + 2 ≤ hi) (hpin : LhsPinned lo hi p)
    (n : ℕ) :
    Reaches (wrapProg lo hi p) (List.replicate n stick) (cword lo [n] []) := by
  refine Reaches.head (step_seed hd3 hw hpin n) (Reaches.head (step_boot hw n) ?_)
  have hwalk : ∀ j k, Reaches (wrapProg lo hi p)
      (lo :: (List.replicate k stick ++ (hi + 1) :: List.replicate j stick))
      (lo :: (List.replicate (k + j) stick ++ [hi + 1])) := by
    intro j
    induction j with
    | zero => intro k; exact .refl _
    | succ j ih =>
      intro k
      refine .head (step_walk hw k j) ?_
      have h := ih (k + 1)
      rw [show k + 1 + j = k + (j + 1) by omega] at h
      exact h
  have h0 := hwalk n 0
  rw [Nat.zero_add] at h0
  exact (h0.trans (Reaches.single (step_frame hw n)))

/-- The exit phase: from the block's done word to the halted unary answer. -/
theorem exit_outputs (hd3 : dataBound ≤ lo) (hw : lo + 2 ≤ hi) (hpin : LhsPinned lo hi p)
    (hdf : DoneFree (lo + 1) p) (y : ℕ) :
    Outputs (wrapProg lo hi p) (cword (lo + 1) [y] []) (List.replicate y stick) := by
  have hsweep : ∀ j k, Reaches (wrapProg lo hi p)
      (List.replicate k stick ++ (hi + 2) :: (List.replicate j stick ++ [sep, bnd]))
      (List.replicate (k + j) stick ++ (hi + 2) :: ([] ++ [sep, bnd])) := by
    intro j
    induction j with
    | zero => intro k; exact .refl _
    | succ j ih =>
      intro k
      refine .head (step_sweep hd3 hw hpin k j) ?_
      have h := ih (k + 1)
      rw [show k + 1 + j = k + (j + 1) by omega] at h
      exact h
  refine outputs_of_reaches (Reaches.head (step_done hd3 hw hpin hdf y) ?_)
    (outputs_of_step_halt (step_halt_wrap hd3 hw hpin y))
  have h0 := hsweep y 0
  rw [Nat.zero_add] at h0
  exact h0

/-- The block phase embeds: a run of the block is a run of the wrapper. -/
theorem block_reaches (hd3 : dataBound ≤ lo) (hw : lo + 2 ≤ hi) (hlet : LettersIn lo hi p)
    {n : ℕ} {v : Word ℕ} (h : Reaches p (cword lo [n] []) v) :
    Reaches (wrapProg lo hi p) (cword lo [n] []) v := by
  have hdb : dataBound = 3 := rfl
  refine reaches_embed_interval (lo' := hi) (hi' := hi + 2) bootProg_pinned (by omega)
    hlet (Or.inr (le_refl hi)) ?_ h
  exact cword_avoids (by omega) (by omega) (fun x hx => absurd hx List.not_mem_nil)

/-- Divergence: if the block is never stuck on any word reachable from the
calling convention, the wrapper produces no output at all. -/
theorem wrap_diverges (hd3 : dataBound ≤ lo) (hw : lo + 2 ≤ hi) (hlet : LettersIn lo hi p)
    (hpin : LhsPinned lo hi p) (hnt : NonTerminal p) (n : ℕ)
    (hprog : ∀ w, Reaches p (cword lo [n] []) w → Applies p w) :
    ∀ out, ¬ Outputs (wrapProg lo hi p) (List.replicate n stick) out := by
  have hdb : dataBound = 3 := rfl
  have hst : stick = 0 := rfl
  intro out
  refine not_outputs_of_progressing (Q := fun w =>
    w = List.replicate n stick ∨
    w = hi :: List.replicate n stick ∨
    (∃ k j, k + j = n ∧
      w = lo :: (List.replicate k stick ++ (hi + 1) :: List.replicate j stick)) ∨
    Reaches p (cword lo [n] []) w) ?_ (Or.inl rfl) out
  rintro w (rfl | rfl | ⟨k, j, hkj, rfl⟩ | hw')
  · exact ⟨_, step_seed hd3 hw hpin n, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, step_boot hw n, Or.inr (Or.inr (Or.inl ⟨0, n, by omega, rfl⟩))⟩
  · cases j with
    | zero =>
      have hk : k = n := by omega
      subst hk
      exact ⟨_, step_frame hw k, Or.inr (Or.inr (Or.inr (.refl _)))⟩
    | succ j' =>
      exact ⟨_, step_walk hw k j',
        Or.inr (Or.inr (Or.inl ⟨k + 1, j', by omega, rfl⟩))⟩
  · have happ := hprog w hw'
    cases hstep : step p w with
    | halt v =>
      obtain ⟨-, hna⟩ := eq_and_not_applies_of_step_halt hnt hstep
      exact absurd happ hna
    | next w' =>
      refine ⟨w', step_embed rfl ?_ hstep,
        Or.inr (Or.inr (Or.inr (hw'.trans (Reaches.single hstep))))⟩
      refine not_applies_of_lhsPinned (lo := hi) (hi := hi + 2) bootProg_pinned ?_
      intro x hx hxi
      rcases reaches_letters hlet hw' x hx with hx' | hx' | hx'
      · rcases mem_cword x hx' with rfl | rfl | rfl | rfl | h
        · omega
        · have : stick = 0 := rfl
          omega
        · have : sep = 1 := rfl
          omega
        · have : bnd = 2 := rfl
          omega
        · exact absurd h List.not_mem_nil
      · omega
      · omega

end Phases

/-! ## The wrapper specification -/

/-- **The wrapped block computes `f` on bare unary words** — with, on divergent
inputs, no output word of any shape (the textbook inapplicability convention).
The letter bound `B` feeds the alphabet truncation of the final assembly. -/
theorem exists_wrapped {f : List.Vector ℕ 1 →. ℕ} (h : MCompiled 1 f) :
    ∃ (Q : Program ℕ) (B : ℕ), 0 < B ∧
      (∀ r ∈ Q, (∀ x ∈ r.lhs, x < B) ∧ (∀ x ∈ r.rhs, x < B)) ∧
      (∀ n m : ℕ, m ∈ f (n ::ᵥ List.Vector.nil) ↔
        Outputs Q (List.replicate n stick) (List.replicate m stick)) ∧
      (∀ n : ℕ, ¬ (f (n ::ᵥ List.Vector.nil)).Dom →
        ∀ w : Word ℕ, ¬ Outputs Q (List.replicate n stick) w) := by
  obtain ⟨prog, lo, hi, hd3, hwid, hlet, hpin, hdf, hnt, hspec⟩ := h.exists_block
  have hdb : dataBound = 3 := rfl
  have hst : stick = 0 := rfl
  have hsp : sep = 1 := rfl
  have hbd : bnd = 2 := rfl
  -- the divergence lemma, instantiated
  have hdiverge : ∀ n : ℕ, ¬ (f (n ::ᵥ List.Vector.nil)).Dom →
      ∀ w : Word ℕ, ¬ Outputs (wrapProg lo hi prog) (List.replicate n stick) w := by
    intro n hdm
    refine wrap_diverges hd3 hwid hlet hpin hnt n ?_
    intro w hw
    by_contra hna
    exact hdm ((hspec (n ::ᵥ List.Vector.nil) [] frameok_nil).2.1 w hw hna)
  -- the convergent forward run
  have hval : ∀ n y : ℕ, y ∈ f (n ::ᵥ List.Vector.nil) →
      Outputs (wrapProg lo hi prog) (List.replicate n stick) (List.replicate y stick) := by
    intro n y hy
    have hrun : Reaches prog (cword lo [n] []) (cword (lo + 1) [y] []) :=
      (hspec (n ::ᵥ List.Vector.nil) [] frameok_nil).1 y hy
    exact outputs_of_reaches
      ((boot_reaches hd3 hwid hpin n).trans (block_reaches hd3 hwid hlet hrun))
      (exit_outputs hd3 hwid hpin hdf y)
  refine ⟨wrapProg lo hi prog, hi + 3, by omega, ?_, ?_, hdiverge⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [bootProg, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · constructor <;> intro x hx <;> simp [bootRule] at hx <;> omega
        · constructor <;> intro x hx <;> simp [walkRule] at hx <;>
            rcases hx with rfl | rfl <;> omega
        · constructor <;> intro x hx <;> simp [frameRule] at hx <;> omega
      · obtain ⟨h1, h2⟩ := hlet r hr
        constructor <;> intro x hx
        · rcases h1 x hx with h | h <;> omega
        · rcases h2 x hx with h | h <;> omega
    · simp only [exitProg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · constructor <;> intro x hx <;> simp [doneRule] at hx <;> omega
      · constructor <;> intro x hx <;> simp [sweepRule] at hx <;>
          rcases hx with rfl | rfl <;> omega
      · constructor <;> intro x hx
        · simp [haltRule] at hx
          rcases hx with rfl | rfl | rfl <;> omega
        · simp [haltRule] at hx
      · constructor <;> intro x hx
        · simp [seedRule] at hx
        · simp [seedRule] at hx
          omega
  · intro n m
    constructor
    · exact hval n m
    · intro hout
      by_cases hdm : (f (n ::ᵥ List.Vector.nil)).Dom
      · have hy := Part.get_mem hdm
        have h2 := hval n _ hy
        have he := outputs_unique hout h2
        have hm : m = (f (n ::ᵥ List.Vector.nil)).get hdm := by
          simpa using congrArg List.length he
        rw [hm]
        exact hy
      · exact absurd hout (hdiverge n hdm _)

/-! ## Kernel cross-checks -/

private def succBlock : Program ℕ := [⟨[3], [4, stick], false⟩]

example : run 11 (wrapProg 3 5 succBlock) (List.replicate 2 stick)
    = some (List.replicate 3 stick) := rfl

example : run 10 (wrapProg 3 5 succBlock) (List.replicate 2 stick) = none := rfl

example : run 7 (wrapProg 3 5 succBlock) (List.replicate 0 stick)
    = some (List.replicate 1 stick) := rfl

private def loopBlock : Program ℕ := [⟨[3], [3], false⟩]

example : run 60 (wrapProg 3 5 loopBlock) (List.replicate 1 stick) = none := rfl

end Detlovs

end ComputabilityEquivalence
