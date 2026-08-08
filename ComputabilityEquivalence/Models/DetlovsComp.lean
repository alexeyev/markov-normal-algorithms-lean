import ComputabilityEquivalence.Models.DetlovsWiden

-- Every binder in this file is written out.  With auto-bound implicits on, a
-- mistyped `Stage` field in a layout lemma silently becomes a fresh universally
-- quantified natural number, and a hypothesis meant to constrain one marker
-- turns into a claim about a variable nothing else mentions — which is to say,
-- into nothing at all.  Turning them off makes that a hard error instead.
set_option autoImplicit false

/-!
# Detlovs compiler: the composite program and its syntax

The preceding `Detlovs*` files built the parts.  This file *lays them out*: it names the
program the `comp` case emits and proves the four syntactic disciplines a
`Block` demands of it (`LettersIn`, `SoloProg`, `DoneFree`, `NonTerminal`),
plus the `LhsMarkedIn` window each embedded gadget will need from its own
prefix when the run lemmas arrive (`Models/DetlovsCompRun.lean`).

Nothing here mentions `Reaches`.  That is deliberate: the disciplines are
decidable predicates on a rule list, so they can be settled before any
dynamics are proved, and the audit at the end of the file settles them on
concrete numerals by `decide`.

## The shape of a stage

`comp f g` on `n` callees runs the `g i` one after another, accumulating
their results, and then hands the accumulated vector to `f`.  The input
vector has to survive all `n` calls, so the working word carries **two
regions**:

```
    M :: enc(acc) ++ bnd :: enc(v) ++ bnd :: suffix
```

with `acc` the results collected so far (most recent first) and `v` the
original argument vector, kept intact.  Stage `k` turns the word marked
`M (k+1)` into the word marked `M k` in four moves:

1. `fetchProg b a` copies `v` to the front and re-marks — this is what makes
   the argument vector reusable, and it is the only gadget that grows the
   word.  Its exit marker is the callee's *entry* marker `a`, so the fetch
   hands control straight to the callee with the word already in the callee's
   calling convention `cword a v …`.
2. the relocated callee `s.prog`, running on its own interval `[a, c)`.
   It finishes on `a + 1`, its done marker.
3. a **relay** `⟨[a+1], [j], false⟩`.  This rule is keyed *inside* the
   callee's interval, which is exactly why `exists_stuck_nested`
   (`Models/DetlovsReflect.lean`), the version with a free suffix, is the transport lemma the `comp` case
   needs, and why `reaches_reflect_nested` is not usable here.
4. `joinProg j m` merges the fresh result onto the front of `acc` and exits
   on the next stage's entry marker `m`.

So a stage's markers are consumed in the order `b < a < c ≤ j < m`, and the
stage's rules are keyed in the half-open window `[b, m)` — the exit marker
itself belongs to whatever comes next.  Laying stages out end to end, with
each stage's exit marker being the next one's entry marker, makes every
disjointness side condition a `≤`-chain and never requires an interval to be
computed in advance.  `HasBlock.exists_above` (`Models/DetlovsRelocate.lean`)
is what supplies a callee at a fresh interval above any bound, so the layout
really can be built greedily upward.

## What a stage needs from its callee

A `Block` carries four syntactic fields.  A stage needs only **three** of
them: `letters`, `solo` and `nonTerminal`.  The fourth, `doneFree (a+1)`, is
about the *callee's* done marker and is not what the composite needs — the
composite needs `DoneFree (lo+1)` for its own done marker, and that follows
from `letters` alone, since `lo + 1` lies below the callee's whole interval
and so cannot occur in the callee at all (`doneFree_of_lettersIn`).  That
asymmetry is why `StageCallee` has three fields and not four.

## The two gaps this file fills first

`doneFree_of_lettersIn` and `lhsMarkedIn_of_lhsPinned` are both one-liners,
and neither existed: every earlier user of `DoneFree` was proving it about a
*literal* rule list, where `decide` or a `cons` chain settles it, and every
earlier user of `LhsMarkedIn` was building it from a `ctrlOf` computation
(`lhsMarkedIn_of_ctrl`) rather than from an opaque callee's `SoloProg`.  A
composite is the first client that has to read both disciplines off a block
it cannot inspect.
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-! ## Two gaps in the discipline API

Both of these read one discipline off another for a program whose rules are
*not* available for inspection — the situation a composite is in with respect
to its callees, and the situation no earlier layer was in. -/

/-- **Letters below the interval cannot be trigger letters.**  A program
confined to `[a, c)` plus data cannot mention any control letter below `a`,
so every such letter is automatically absent from every left side.  This is
how the composite gets `DoneFree (lo + 1)` for a callee it cannot see
inside: `lo + 1 < a`. -/
theorem doneFree_of_lettersIn {a c d : ℕ} {p : Program ℕ}
    (h : LettersIn a c p) (hd : dataBound ≤ d) (hda : d < a) : DoneFree d p := by
  intro r hr hmem
  rcases (h r hr).1 d hmem with h' | h' <;> omega

/-- **A block pinned to its own interval is marked in that interval, read as
a window of a larger one.**  `LhsPinned a c` and `LhsMarkedIn lo hi a c`
say the same thing when `[a, c) ⊆ [lo, hi)`; the second is the form the
gadget run lemmas want for their prefixes. -/
theorem lhsMarkedIn_of_lhsPinned {lo hi a c : ℕ} {p : Program ℕ}
    (h : LhsPinned a c p) (h1 : lo ≤ a) (h2 : c ≤ hi) :
    LhsMarkedIn lo hi a c p := by
  intro r hr
  obtain ⟨x, hx, hx1, hx2⟩ := h r hr
  exact ⟨x, hx, ⟨by omega, by omega⟩, ⟨hx1, hx2⟩⟩

/-! ## One stage -/

/-- **A relay.**  Retire the marker `d`, raise `M'`, change nothing else.
The `comp` case uses two: one from a callee's done marker to the join
gadget's entry, and one from `f`'s done marker to the composite's own. -/
def relayRule (d M' : ℕ) : Rule ℕ := ⟨[d], [M'], false⟩

/-- **The markers and the program one composition stage owns.**  Pure data —
no invariants — so that the layout constraints (`StageOK`) and the callee's
disciplines (`StageCallee`) can be carried separately and instantiated at
numerals in the audit. -/
structure Stage where
  /-- The relocated callee's program. -/
  prog : Program ℕ
  /-- Stage entry marker; also the fetch gadget's base, window `[b, b+8)`. -/
  b : ℕ
  /-- The callee's control interval starts here; also the fetch gadget's exit
  marker, so the fetch hands over in the callee's calling convention. -/
  a : ℕ
  /-- The callee's control interval ends here. -/
  c : ℕ
  /-- The join gadget's base, window `[j, j+3)`. -/
  j : ℕ
  /-- Stage exit marker — the *next* stage's entry marker, hence outside this
  stage's window `[b, m)`. -/
  m : ℕ

/-- **The program of one stage**: fetch, callee, relay, join, in that order.
Program order is significant — `step` takes the first applicable rule — and
this order is also increasing in the markers, which is what lets each
gadget's prefix certificate be read off by `lhsMarkedIn_mono`. -/
def compStage (s : Stage) : Program ℕ :=
  fetchProg s.b s.a ++
    (s.prog ++ (relayRule (s.a + 1) s.j :: joinProg s.j s.m))

/-- **The layout of one stage inside the composite interval `[lo, hi)`.**
Every constraint is a `≤` between two consecutive markers, so a greedy
upward allocation discharges all six by `omega`.  `lo + 2 ≤ b` reserves the
composite's own entry marker `lo` and done marker `lo + 1`. -/
structure StageOK (lo hi : ℕ) (s : Stage) : Prop where
  /-- The composite's entry and done markers sit below the stage. -/
  lo_b : lo + 2 ≤ s.b
  /-- The fetch gadget's eight markers fit below the callee. -/
  b_a : s.b + 8 ≤ s.a
  /-- The callee's interval is wide enough to hold entry and done markers. -/
  a_c : s.a + 2 ≤ s.c
  /-- The join gadget sits above the callee. -/
  c_j : s.c ≤ s.j
  /-- The join gadget's three markers fit below the exit marker. -/
  j_m : s.j + 3 ≤ s.m
  /-- The exit marker is still a control letter of the composite. -/
  m_hi : s.m < hi

/-- **What a stage needs from its callee.**  Three of a `Block`'s four
syntactic fields; see the module docstring for why `doneFree` is not among
them. -/
structure StageCallee (s : Stage) : Prop where
  /-- The callee's letters are data or its own control interval. -/
  letters : LettersIn s.a s.c s.prog
  /-- Exactly one control letter on each left side, at most one on each right
  side — the discipline `soloProg_mono` transports outward. -/
  solo : SoloProg s.a s.c s.prog
  /-- No terminal rules, so the callee cannot halt the composite by fiat. -/
  nonTerminal : NonTerminal s.prog

/-- A stage's markers are strictly increasing.  Stated once so the chain
lemmas can `omega` with a single fact rather than six. -/
theorem StageOK.b_lt_m {lo hi : ℕ} {s : Stage} (hs : StageOK lo hi s) :
    s.b < s.m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  omega

/-! ## The four disciplines of one stage

Each proof is the same three-part `append`: the fetch gadget's own lemma,
the callee's discipline transported outward, and the relay plus the join
gadget's own lemma. -/

theorem lettersIn_compStage {lo hi : ℕ} {s : Stage} (hd : dataBound ≤ lo)
    (hs : StageOK lo hi s) (hc : StageCallee s) :
    LettersIn lo hi (compStage s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  refine lettersIn_append
    (lettersIn_fetchProg hd (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))
    (lettersIn_append (lettersIn_mono hc.letters (by omega) (by omega))
      (lettersIn_cons ⟨?_, ?_⟩
        (lettersIn_joinProg hd (by omega) (by omega)
          (Or.inr ⟨by omega, by omega⟩))))
  · show ∀ x ∈ [s.a + 1], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Or.inr ⟨by omega, by omega⟩
  · show ∀ x ∈ [s.j], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Or.inr ⟨by omega, by omega⟩

/-- The one place `soloProg_mono` (`Models/DetlovsWiden.lean`) is used for real: the callee counts
its control letters against `[a, c)`, the composite against `[lo, hi)`, and
the counts agree only because the callee's `LettersIn` certificate says it
never writes a letter of `[lo, hi) \ [a, c)`. -/
theorem soloProg_compStage {lo hi : ℕ} {s : Stage} (hd : dataBound ≤ lo)
    (hs : StageOK lo hi s) (hc : StageCallee s) :
    SoloProg lo hi (compStage s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  refine soloProg_append (soloProg_fetchProg hd (by omega) (by omega))
    (soloProg_append
      (soloProg_mono (lo := s.a) (hi := s.c) (lo' := lo) (hi' := hi)
        hc.solo hc.letters hd (by omega) (by omega))
      (soloProg_cons ⟨?_, ?_⟩ (soloProg_joinProg hd (by omega) (by omega))))
  · show (ctrlOf lo hi [s.a + 1]).length = 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]
    rfl
  · show (ctrlOf lo hi [s.j]).length ≤ 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]
    simp

/-- The composite's done marker `lo + 1` lies below every stage marker, so no
rule of a stage can fire once it is raised.  For the callee this is
`doneFree_of_lettersIn` — the callee's *own* `doneFree` field is about a
different marker and is not used. -/
theorem doneFree_compStage {lo hi : ℕ} {s : Stage} (hd : dataBound ≤ lo)
    (hs : StageOK lo hi s) (hc : StageCallee s) :
    DoneFree (lo + 1) (compStage s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  refine doneFree_append (doneFree_fetchProg (by omega) (Or.inl (by omega)))
    (doneFree_append
      (doneFree_of_lettersIn hc.letters (by omega) (by omega))
      (doneFree_cons ?_ (doneFree_joinProg (by omega) (Or.inl (by omega)))))
  show lo + 1 ∉ [s.a + 1]
  simp only [List.mem_singleton]
  omega

theorem nonTerminal_compStage {s : Stage} (hc : StageCallee s) :
    NonTerminal (compStage s) :=
  nonTerminal_append (nonTerminal_fetchProg s.b s.a)
    (nonTerminal_append hc.nonTerminal
      (nonTerminal_cons rfl (nonTerminal_joinProg s.j s.m)))

/-- **A stage is keyed in its own half-open window.**  This is the fact the
run lemmas of `Models/DetlovsCompRun.lean` need about *other* stages: everything a stage can fire on
lies in `[b, m)`, so a stage whose window does not contain the running marker
is dormant (`pinnedAway_of_lhsMarkedIn`). -/
theorem lhsMarkedIn_compStage {lo hi : ℕ} {s : Stage} (hd : dataBound ≤ lo)
    (hs : StageOK lo hi s) (hc : StageCallee s) :
    LhsMarkedIn lo hi s.b s.m (compStage s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  refine lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_fetchProg hd (by omega) (by omega))
      (le_refl _) (by omega))
    (lhsMarkedIn_append
      (lhsMarkedIn_mono
        (lhsMarkedIn_of_lhsPinned (lhsPinned_of_soloProg hc.solo)
          (by omega) (by omega))
        (by omega) (by omega))
      (lhsMarkedIn_cons
        ⟨s.a + 1, ?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        (lhsMarkedIn_mono (lhsMarkedIn_joinProg hd (by omega) (by omega))
          (by omega) (by omega))))
  simp [relayRule]

/-- **Extending a prefix certificate by one stage.**  The run lemmas of `Models/DetlovsCompRun.lean`
walk the composite left to right, carrying `LhsMarkedIn lo hi lo b P` for the
part of the program already passed; this is the step that advances it. -/
theorem lhsMarkedIn_prefix_stage {lo hi : ℕ} {s : Stage} {P : Program ℕ}
    (hd : dataBound ≤ lo) (hs : StageOK lo hi s) (hc : StageCallee s)
    (hP : LhsMarkedIn lo hi lo s.b P) :
    LhsMarkedIn lo hi lo s.m (P ++ compStage s) :=
  lhsMarkedIn_append (lhsMarkedIn_mono hP (le_refl _) (le_of_lt hs.b_lt_m))
    (lhsMarkedIn_mono (lhsMarkedIn_compStage hd hs hc)
      (by have := hs.lo_b; omega) (le_refl _))

/-! ## The chain of stages

Stages are laid out end to end: each one's exit marker is the next one's
entry marker.  `ChainOK` is an inductive predicate rather than a recursive
`def` so that `induction` on it gives the four discipline proofs directly,
with no equation-lemma unfolding and no reverting of side hypotheses.  It
carries the callees' disciplines too, so a well-formed chain is a single
hypothesis. -/

/-- The program of a list of stages, concatenated in run order. -/
def stagesProg : List Stage → Program ℕ
  | [] => []
  | s :: L => compStage s ++ stagesProg L

/-- **`ChainOK lo hi b L e`**: the stages of `L`, laid out inside `[lo, hi)`,
run from entry marker `b` to exit marker `e`.  The empty chain does nothing,
so its entry and exit markers coincide — which is exactly the `n = 0`
degeneration of `comp`. -/
inductive ChainOK (lo hi : ℕ) : ℕ → List Stage → ℕ → Prop
  | nil (b : ℕ) : ChainOK lo hi b [] b
  | cons {e : ℕ} {s : Stage} {L : List Stage} (hs : StageOK lo hi s)
      (hc : StageCallee s) (hL : ChainOK lo hi s.m L e) :
      ChainOK lo hi s.b (s :: L) e

/-- A chain never moves downward: its exit marker is at or above its entry
marker, with equality only for the empty chain. -/
theorem ChainOK.le {lo hi b e : ℕ} {L : List Stage} (h : ChainOK lo hi b L e) :
    b ≤ e := by
  induction h with
  | nil b => exact le_refl b
  | cons hs _ _ ih => exact le_trans hs.b_lt_m.le ih

theorem lettersIn_stagesProg {lo hi b e : ℕ} {L : List Stage}
    (hd : dataBound ≤ lo) (hC : ChainOK lo hi b L e) :
    LettersIn lo hi (stagesProg L) := by
  induction hC with
  | nil b => exact lettersIn_nil
  | cons hs hc _ ih =>
      exact lettersIn_append (lettersIn_compStage hd hs hc) ih

theorem soloProg_stagesProg {lo hi b e : ℕ} {L : List Stage}
    (hd : dataBound ≤ lo) (hC : ChainOK lo hi b L e) :
    SoloProg lo hi (stagesProg L) := by
  induction hC with
  | nil b => exact soloProg_nil
  | cons hs hc _ ih =>
      exact soloProg_append (soloProg_compStage hd hs hc) ih

theorem doneFree_stagesProg {lo hi b e : ℕ} {L : List Stage}
    (hd : dataBound ≤ lo) (hC : ChainOK lo hi b L e) :
    DoneFree (lo + 1) (stagesProg L) := by
  induction hC with
  | nil b => exact doneFree_nil
  | cons hs hc _ ih =>
      exact doneFree_append (doneFree_compStage hd hs hc) ih

theorem nonTerminal_stagesProg {lo hi b e : ℕ} {L : List Stage}
    (hC : ChainOK lo hi b L e) : NonTerminal (stagesProg L) := by
  induction hC with
  | nil b => exact nonTerminal_nil
  | cons _ hc _ ih => exact nonTerminal_append (nonTerminal_compStage hc) ih

/-- **The whole chain is keyed between its entry and exit markers.**  Each
stage contributes its own window `[s.b, s.m)`, and those windows tile
`[b, e)` because consecutive stages share a marker. -/
theorem lhsMarkedIn_stagesProg {lo hi b e : ℕ} {L : List Stage}
    (hd : dataBound ≤ lo) (hC : ChainOK lo hi b L e) :
    LhsMarkedIn lo hi b e (stagesProg L) := by
  induction hC with
  | nil b => exact lhsMarkedIn_nil
  | cons hs hc hL ih =>
      exact lhsMarkedIn_append
        (lhsMarkedIn_mono (lhsMarkedIn_compStage hd hs hc) (le_refl _) hL.le)
        (lhsMarkedIn_mono ih hs.b_lt_m.le (le_refl _))

/-! ## The composite program

```
    openRule ∷ stagesProg L ++ dropProg d fa ++ fp ++ [relay]
```

The prologue opens the second region; the stages run the callees in order,
accumulating results; the drop gadget throws away the now-spent argument
vector, leaving the accumulated vector alone in the block calling
convention; `f` runs on it; the epilogue relay retires `f`'s done marker in
favour of the composite's own.

The one place a reader should pause is the prologue.  Its right side is
`[M, bnd]` — one control letter and one boundary letter — and it turns

```
    lo :: enc(v) ++ bnd :: suffix        (the block calling convention)
```

into

```
    M :: bnd :: enc(v) ++ bnd :: suffix
```

which *is* the two-region stage invariant `M :: enc(acc) ++ bnd :: enc(v) ++
bnd :: suffix` with `acc = []`, because `encList stick sep [] = []`.  No
gadget is needed to open the accumulator: the empty list has empty encoding,
so a single rule suffices, and the identification is by `rfl` rather than by
a rewrite.

### The stage list runs backwards

`join_reaches` (`Models/DetlovsRegions.lean`) concludes at
`M' :: (enc (l₁ ++ l₂) ++ R)` with `l₁` the *freshly computed* region and
`l₂` the accumulator, so a stage replaces `acc` by `y :: acc`: the
accumulator grows on the **left**.  Starting from `acc = []`, after stages
`s₀, …, s_{k-1}` have run in program order the accumulator holds their
results in the reverse of that order.

The consequence for the assembly (`Models/DetlovsCompAssemble.lean`) is that `L` must list the callees **in reverse
index order** — `s₀` runs `g (n-1)`, and the last stage runs `g 0` — so that
the vector handed to `f` is `⟨y₀, …, y_{n-1}⟩` and not its reverse.  Nothing
in this file depends on that (the disciplines are indifferent to which
callee a stage carries); it is recorded here because it is a property of the
*gadget*, established above, and the assembly layer is the wrong place to
rediscover it. -/

/-- **The prologue.**  Opens the empty accumulator region ahead of the
argument vector; see the section docstring for why one rule is enough. -/
def openRule (lo M : ℕ) : Rule ℕ := ⟨[lo], [M, bnd], false⟩

/-- **The program the `comp` case emits.**  `L` are the callee stages, `M` is
the first stage's entry marker, `d` the last stage's exit marker and the drop
gadget's base, `fa` the outer function's interval start, `fp` its relocated
program. -/
def compProg (lo M d fa : ℕ) (L : List Stage) (fp : Program ℕ) : Program ℕ :=
  openRule lo M ::
    (stagesProg L ++ (dropProg d fa ++ (fp ++ [relayRule (fa + 1) (lo + 1)])))

/-- **The layout of the whole composite inside `[lo, hi)`.**  As with
`StageOK`, every numeric constraint relates two adjacent markers, so a greedy
allocation discharges all of them by `omega`; and as with `StageCallee`, the
outer function contributes exactly three syntactic disciplines. -/
structure CompOK (lo hi M d fa fc : ℕ) (L : List Stage) (fp : Program ℕ) :
    Prop where
  /-- The composite's own interval starts above the data letters. -/
  base : dataBound ≤ lo
  /-- Entry marker `lo` and done marker `lo + 1` sit below everything else. -/
  entry : lo + 2 ≤ M
  /-- The stages run from `M` to `d`. -/
  chain : ChainOK lo hi M L d
  /-- The drop gadget's four markers fit below the outer function. -/
  d_fa : d + 4 ≤ fa
  /-- The outer function's interval is wide enough for entry and done. -/
  fa_fc : fa + 2 ≤ fc
  /-- …and lies inside the composite's. -/
  fc_hi : fc ≤ hi
  /-- The outer function's letters are data or its own interval. -/
  fLetters : LettersIn fa fc fp
  /-- …exactly one control letter on each left side. -/
  fSolo : SoloProg fa fc fp
  /-- …and no terminal rules. -/
  fNonTerminal : NonTerminal fp

namespace CompOK

/-- The chain does not move downward, so `M ≤ d`.  Named because every
arithmetic side condition below needs it and `ChainOK.le` is the only
non-projection fact `omega` cannot see. -/
theorem m_le_d {lo hi M d fa fc : ℕ} {L : List Stage} {fp : Program ℕ}
    (h : CompOK lo hi M d fa fc L fp) : M ≤ d := h.chain.le

end CompOK

/-! ### The four disciplines of the composite

Each proof opens by naming the six numeric facts plus the two letter
identities `bnd = 2`, `dataBound = 3`, after which every side condition is
`omega`.  The identities are needed because `omega` treats an opaque `def`
returning `ℕ` as an atom (it cannot know `bnd < dataBound`). -/

theorem lettersIn_compProg {lo hi M d fa fc : ℕ} {L : List Stage}
    {fp : Program ℕ} (h : CompOK lo hi M d fa fc L fp) :
    LettersIn lo hi (compProg lo M d fa L fp) := by
  have hd : dataBound ≤ lo := h.base
  have h1 : lo + 2 ≤ M := h.entry
  have h2 : M ≤ d := h.m_le_d
  have h3 : d + 4 ≤ fa := h.d_fa
  have h4 : fa + 2 ≤ fc := h.fa_fc
  have h5 : fc ≤ hi := h.fc_hi
  have hdb3 : dataBound = 3 := rfl
  have hbn2 : bnd = 2 := rfl
  refine lettersIn_cons ⟨?_, ?_⟩
    (lettersIn_append (lettersIn_stagesProg hd h.chain)
      (lettersIn_append
        (lettersIn_dropProg hd (by omega) (by omega)
          (Or.inr ⟨by omega, by omega⟩))
        (lettersIn_append (lettersIn_mono h.fLetters (by omega) (by omega))
          (lettersIn_cons ⟨?_, ?_⟩ lettersIn_nil))))
  · show ∀ x ∈ [lo], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Or.inr ⟨by omega, by omega⟩
  · show ∀ x ∈ [M, bnd], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · show ∀ x ∈ [fa + 1], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Or.inr ⟨by omega, by omega⟩
  · show ∀ x ∈ [lo + 1], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Or.inr ⟨by omega, by omega⟩

theorem soloProg_compProg {lo hi M d fa fc : ℕ} {L : List Stage}
    {fp : Program ℕ} (h : CompOK lo hi M d fa fc L fp) :
    SoloProg lo hi (compProg lo M d fa L fp) := by
  have hd : dataBound ≤ lo := h.base
  have h1 : lo + 2 ≤ M := h.entry
  have h2 : M ≤ d := h.m_le_d
  have h3 : d + 4 ≤ fa := h.d_fa
  have h4 : fa + 2 ≤ fc := h.fa_fc
  have h5 : fc ≤ hi := h.fc_hi
  have hdb3 : dataBound = 3 := rfl
  have hbn2 : bnd = 2 := rfl
  refine soloProg_cons ⟨?_, ?_⟩
    (soloProg_append (soloProg_stagesProg hd h.chain)
      (soloProg_append (soloProg_dropProg hd (by omega) (by omega))
        (soloProg_append
          (soloProg_mono (lo := fa) (hi := fc) (lo' := lo) (hi' := hi)
            h.fSolo h.fLetters hd (by omega) (by omega))
          (soloProg_cons ⟨?_, ?_⟩ soloProg_nil))))
  · show (ctrlOf lo hi [lo]).length = 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]
    rfl
  · show (ctrlOf lo hi [M, bnd]).length ≤ 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ (by omega)]
    simp
  · show (ctrlOf lo hi [fa + 1]).length = 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]
    rfl
  · show (ctrlOf lo hi [lo + 1]).length ≤ 1
    rw [ctrlOf_singleton_mem ⟨by omega, by omega⟩]
    simp

/-- The done marker `lo + 1` is written only by the epilogue relay, and read
by nothing.  Note the asymmetry `DoneFree` exploits: the epilogue *writes*
`lo + 1` on its right side, which is fine, because the discipline constrains
left sides only. -/
theorem doneFree_compProg {lo hi M d fa fc : ℕ} {L : List Stage}
    {fp : Program ℕ} (h : CompOK lo hi M d fa fc L fp) :
    DoneFree (lo + 1) (compProg lo M d fa L fp) := by
  have hd : dataBound ≤ lo := h.base
  have h1 : lo + 2 ≤ M := h.entry
  have h2 : M ≤ d := h.m_le_d
  have h3 : d + 4 ≤ fa := h.d_fa
  have h4 : fa + 2 ≤ fc := h.fa_fc
  have h5 : fc ≤ hi := h.fc_hi
  have hdb3 : dataBound = 3 := rfl
  refine doneFree_cons ?_
    (doneFree_append (doneFree_stagesProg hd h.chain)
      (doneFree_append (doneFree_dropProg (by omega) (Or.inl (by omega)))
        (doneFree_append
          (doneFree_of_lettersIn h.fLetters (by omega) (by omega))
          (doneFree_cons ?_ doneFree_nil))))
  · show lo + 1 ∉ [lo]
    simp only [List.mem_singleton]
    omega
  · show lo + 1 ∉ [fa + 1]
    simp only [List.mem_singleton]
    omega

theorem nonTerminal_compProg {lo hi M d fa fc : ℕ} {L : List Stage}
    {fp : Program ℕ} (h : CompOK lo hi M d fa fc L fp) :
    NonTerminal (compProg lo M d fa L fp) :=
  nonTerminal_cons rfl
    (nonTerminal_append (nonTerminal_stagesProg h.chain)
      (nonTerminal_append (nonTerminal_dropProg d fa)
        (nonTerminal_append h.fNonTerminal
          (nonTerminal_cons rfl nonTerminal_nil))))

/-! ### Prefix certificates

What the run lemmas of `Models/DetlovsCompRun.lean` ask of the program *to the left* of each
gadget: that it cannot fire while the gadget's own marker is up.  The
currency is `LhsMarkedIn lo hi lo b P` — "everything `P` triggers on lies
below `b`" — which `pinnedAway_of_lhsMarkedIn` turns into dormancy at any
marker `b` or above. -/

theorem lhsMarkedIn_openRule {lo hi M : ℕ} (h1 : lo < hi) (h2 : lo < M) :
    LhsMarkedIn lo hi lo M [openRule lo M] :=
  lhsMarkedIn_cons ⟨lo, by simp [openRule], ⟨le_refl _, h1⟩, ⟨le_refl _, h2⟩⟩
    lhsMarkedIn_nil

/-- The prefix the drop gadget sees: prologue plus every stage. -/
theorem lhsMarkedIn_compProg_head {lo hi M d fa fc : ℕ} {L : List Stage}
    {fp : Program ℕ} (h : CompOK lo hi M d fa fc L fp) :
    LhsMarkedIn lo hi lo d (openRule lo M :: stagesProg L) := by
  have hd : dataBound ≤ lo := h.base
  have h1 : lo + 2 ≤ M := h.entry
  have h2 : M ≤ d := h.m_le_d
  have h3 : d + 4 ≤ fa := h.d_fa
  have h4 : fa + 2 ≤ fc := h.fa_fc
  have h5 : fc ≤ hi := h.fc_hi
  exact lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_openRule (by omega) (by omega))
      (le_refl _) (by omega))
    (lhsMarkedIn_mono (lhsMarkedIn_stagesProg hd h.chain) (by omega)
      (le_refl _))

/-- The prefix the outer function and the epilogue see: everything up to and
including the drop gadget. -/
theorem lhsMarkedIn_compProg_upto {lo hi M d fa fc : ℕ} {L : List Stage}
    {fp : Program ℕ} (h : CompOK lo hi M d fa fc L fp) :
    LhsMarkedIn lo hi lo fa
      (openRule lo M :: stagesProg L ++ dropProg d fa) := by
  have hd : dataBound ≤ lo := h.base
  have h1 : lo + 2 ≤ M := h.entry
  have h2 : M ≤ d := h.m_le_d
  have h3 : d + 4 ≤ fa := h.d_fa
  have h4 : fa + 2 ≤ fc := h.fa_fc
  have h5 : fc ≤ hi := h.fc_hi
  exact lhsMarkedIn_append
    (lhsMarkedIn_mono (lhsMarkedIn_compProg_head h) (le_refl _) (by omega))
    (lhsMarkedIn_mono (lhsMarkedIn_dropProg hd (by omega) (by omega))
      (by omega) (by omega))

/-! # Audit

Every lemma above is *applied* to a concrete layout, and every conclusion so
obtained is then also settled by `decide` on the same numerals — so the
lemmas are exercised, and independently checked against the kernel's own
evaluation of the emitted rule list rather than being taken on trust.  After
that each hypothesis is dropped in turn and the resulting failure exhibited.

The layout: the composite owns `[3, 40)` with entry `3` and done `4`; the
first callee `[13, 15)`, the second `[26, 28)`, the outer function
`[35, 37)`.  `dataBound = 3`, so `3` is the least usable marker.

The stand-in callees are not real blocks — they compute nothing.  They do not
need to be: every statement in this file is a statement about a rule list, and
a stand-in with the right three disciplines constrains the composite's
syntax exactly as a real block would.  The dynamics live in `Models/DetlovsCompRun.lean`. -/

private def exCallee : Program ℕ := [⟨[13, 0], [0, 14], false⟩]
private def exCallee2 : Program ℕ := [⟨[26, 0], [0, 27], false⟩]
private def exF : Program ℕ := [⟨[35, 0], [0, 36], false⟩]

private def exStage : Stage :=
  { prog := exCallee, b := 5, a := 13, c := 15, j := 15, m := 18 }
private def exStage2 : Stage :=
  { prog := exCallee2, b := 18, a := 26, c := 28, j := 28, m := 31 }

example : LettersIn 13 15 exCallee := by decide
example : SoloProg 13 15 exCallee := by decide
example : NonTerminal exCallee := by decide

/-! ## The prologue identity

The section docstring above claims that `openRule`'s right side lands the
word in the stage invariant with an empty accumulator, and that the
identification is `rfl`.  Here it is, first schematically and then on
numerals: `cword 3 [1, 0] [9]` is `[3, 0, 1, 1, 2, 9]` — entry marker,
`enc [1, 0] = [0, 1, 1]`, boundary, tail — and one rewrite turns it into the
two-region word.  `run` is fuel-first, so `run 2` covers one rewrite plus the
halt check and `run 1` does not (GOTCHA: `run (k+1)` witnesses `k` rewrites). -/

example (M : ℕ) (v : List ℕ) (suffix : Word ℕ) :
    M :: bnd :: (encList stick sep v ++ bnd :: suffix) =
      M :: (encList stick sep [] ++ bnd ::
        (encList stick sep v ++ bnd :: suffix)) := rfl

example : cword 3 [1, 0] [9] = [3, 0, 1, 1, 2, 9] := rfl
example : run 2 [openRule 3 5] (cword 3 [1, 0] [9]) =
    some [5, 2, 0, 1, 1, 2, 9] := rfl
example : run 1 [openRule 3 5] (cword 3 [1, 0] [9]) = none := rfl

/-! ## One stage, both ways -/

private theorem exOK : StageOK 3 40 exStage :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem exCal : StageCallee exStage :=
  ⟨by decide, by decide, by decide⟩

private theorem exOK2 : StageOK 3 40 exStage2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem exCal2 : StageCallee exStage2 :=
  ⟨by decide, by decide, by decide⟩

example : LettersIn 3 40 (compStage exStage) :=
  lettersIn_compStage (by decide) exOK exCal
example : SoloProg 3 40 (compStage exStage) :=
  soloProg_compStage (by decide) exOK exCal
example : DoneFree 4 (compStage exStage) :=
  doneFree_compStage (lo := 3) (hi := 40) (by decide) exOK exCal
example : NonTerminal (compStage exStage) := nonTerminal_compStage exCal
example : LhsMarkedIn 3 40 5 18 (compStage exStage) :=
  lhsMarkedIn_compStage (by decide) exOK exCal

example : LettersIn 3 40 (compStage exStage) := by decide
example : SoloProg 3 40 (compStage exStage) := by decide
example : DoneFree 4 (compStage exStage) := by decide
example : NonTerminal (compStage exStage) := by decide
example : LhsMarkedIn 3 40 5 18 (compStage exStage) := by decide

/-! ## A two-stage chain

Two stages, so `ChainOK.cons` recurses and `ChainOK.le` has something to
transit: `5 ≤ 31` is not a projection of any single stage's layout. -/

private theorem exChain : ChainOK 3 40 5 [exStage, exStage2] 31 :=
  ChainOK.cons exOK exCal (ChainOK.cons exOK2 exCal2 (ChainOK.nil 31))

example : (5 : ℕ) ≤ 31 := exChain.le

example : LettersIn 3 40 (stagesProg [exStage, exStage2]) :=
  lettersIn_stagesProg (by decide) exChain
example : SoloProg 3 40 (stagesProg [exStage, exStage2]) :=
  soloProg_stagesProg (by decide) exChain
example : DoneFree 4 (stagesProg [exStage, exStage2]) :=
  doneFree_stagesProg (lo := 3) (hi := 40) (by decide) exChain
example : NonTerminal (stagesProg [exStage, exStage2]) :=
  nonTerminal_stagesProg exChain
example : LhsMarkedIn 3 40 5 31 (stagesProg [exStage, exStage2]) :=
  lhsMarkedIn_stagesProg (by decide) exChain

example : LettersIn 3 40 (stagesProg [exStage, exStage2]) := by decide
example : SoloProg 3 40 (stagesProg [exStage, exStage2]) := by decide
example : DoneFree 4 (stagesProg [exStage, exStage2]) := by decide
example : LhsMarkedIn 3 40 5 31 (stagesProg [exStage, exStage2]) := by decide

/-! ## The whole composite -/

private theorem exComp : CompOK 3 40 5 31 35 37 [exStage, exStage2] exF :=
  ⟨by decide, by decide, exChain, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

example : LettersIn 3 40 (compProg 3 5 31 35 [exStage, exStage2] exF) :=
  lettersIn_compProg exComp
example : SoloProg 3 40 (compProg 3 5 31 35 [exStage, exStage2] exF) :=
  soloProg_compProg exComp
example : DoneFree 4 (compProg 3 5 31 35 [exStage, exStage2] exF) :=
  doneFree_compProg exComp
example : NonTerminal (compProg 3 5 31 35 [exStage, exStage2] exF) :=
  nonTerminal_compProg exComp

example : LettersIn 3 40 (compProg 3 5 31 35 [exStage, exStage2] exF) := by
  decide
example : SoloProg 3 40 (compProg 3 5 31 35 [exStage, exStage2] exF) := by
  decide
example : DoneFree 4 (compProg 3 5 31 35 [exStage, exStage2] exF) := by
  decide
example : NonTerminal (compProg 3 5 31 35 [exStage, exStage2] exF) := by
  decide

example : LhsMarkedIn 3 40 3 5 [openRule 3 5] :=
  lhsMarkedIn_openRule (by decide) (by decide)
example : LhsMarkedIn 3 40 3 31
    (openRule 3 5 :: stagesProg [exStage, exStage2]) :=
  lhsMarkedIn_compProg_head exComp
example : LhsMarkedIn 3 40 3 35
    (openRule 3 5 :: stagesProg [exStage, exStage2] ++ dropProg 31 35) :=
  lhsMarkedIn_compProg_upto exComp

example : LhsMarkedIn 3 40 3 31
    (openRule 3 5 :: stagesProg [exStage, exStage2]) := by decide
example : LhsMarkedIn 3 40 3 35
    (openRule 3 5 :: stagesProg [exStage, exStage2] ++ dropProg 31 35) := by
  decide

/-! ## No callees at all

`comp` with `n = 0` is not a special case in the code and should not be one
in the audit either: `ChainOK lo hi M [] d` forces `d = M`, `stagesProg []`
is the empty program, and what remains is prologue, drop, `f`, epilogue. -/

private def nF9 : Program ℕ := [⟨[9, 0], [0, 10], false⟩]

example : stagesProg [] = ([] : Program ℕ) := rfl

private theorem nilChain : ChainOK 3 40 5 [] 5 := ChainOK.nil 5

private theorem emptyComp : CompOK 3 40 5 5 9 11 [] nF9 :=
  ⟨by decide, by decide, nilChain, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

example : LettersIn 3 40 (compProg 3 5 5 9 [] nF9) :=
  lettersIn_compProg emptyComp
example : SoloProg 3 40 (compProg 3 5 5 9 [] nF9) := soloProg_compProg emptyComp
example : DoneFree 4 (compProg 3 5 5 9 [] nF9) := doneFree_compProg emptyComp
example : NonTerminal (compProg 3 5 5 9 [] nF9) :=
  nonTerminal_compProg emptyComp

example : LettersIn 3 40 (compProg 3 5 5 9 [] nF9) := by decide
example : SoloProg 3 40 (compProg 3 5 5 9 [] nF9) := by decide
example : DoneFree 4 (compProg 3 5 5 9 [] nF9) := by decide

/-! ## Every `StageOK` field, dropped

Six fields, six controls.  Each fixture keeps the other five and breaks one,
and each break shows up in a discipline of `compStage` — which is the point:
none of the six is decoration, and none of them is only about the dynamics.

The mechanism differs by field.  `lo_b` protects the composite's *done*
marker, so its failure shows in `DoneFree`.  The other five all end up, by
one route or another, as an escape from `[lo, hi)`: `b_a` is what makes
`b + 8 ≤ hi` derivable, `a_c` bounds the relay's marker `a + 1`, `c_j`
bounds the callee's own interval, `j_m` makes `j + 3 ≤ hi` derivable, and
`m_hi` bounds the exit marker.  So five of the six failures are `LettersIn`
failures — different letters, escaping for different reasons. -/

private def nCalleeHigh : Program ℕ := [⟨[34, 0], [0, 35], false⟩]
private def nCalleeWide : Program ℕ := [⟨[13, 0], [0, 50], false⟩]
private def nCalleeTwo : Program ℕ := [⟨[13, 14], [0, 0], false⟩]
private def nCalleeTerm : Program ℕ := [⟨[13, 0], [0, 14], true⟩]

/-- `lo_b`: the stage opens on the composite's done marker, so the fetch
gadget is keyed there and `DoneFree 4` fails. -/
private def nsLoB : Stage :=
  { prog := exCallee, b := 4, a := 13, c := 15, j := 15, m := 18 }

example : ¬ (3 + 2 ≤ nsLoB.b) := by decide
example : nsLoB.b + 8 ≤ nsLoB.a := by decide
example : StageCallee nsLoB := ⟨by decide, by decide, by decide⟩
example : ¬ DoneFree 4 (compStage nsLoB) := by decide

/-- `b_a`: the callee is placed *below* the fetch gadget's own window, which
leaves no room above `b`; `fetchProg 35 34` runs its eight markers past
`hi = 40`. -/
private def nsBA : Stage :=
  { prog := nCalleeHigh, b := 35, a := 34, c := 36, j := 36, m := 39 }

example : ¬ (nsBA.b + 8 ≤ nsBA.a) := by decide
example : 3 + 2 ≤ nsBA.b := by decide
example : nsBA.a + 2 ≤ nsBA.c := by decide
example : nsBA.m < 40 := by decide
example : StageCallee nsBA := ⟨by decide, by decide, by decide⟩
example : ¬ LettersIn 3 40 (compStage nsBA) := by decide

/-- `a_c`: an inverted callee interval.  The callee here is the *empty*
program, which satisfies all three `StageCallee` fields vacuously — this is
the only way to exhibit `a_c` alone, since a non-empty `SoloProg a c` forces
`a < c`.  The relay `⟨[a+1], [j], false⟩` is then keyed at `40`, outside. -/
private def nsAC : Stage :=
  { prog := [], b := 5, a := 39, c := 15, j := 15, m := 18 }

example : ¬ (nsAC.a + 2 ≤ nsAC.c) := by decide
example : StageCallee nsAC := ⟨by decide, by decide, by decide⟩
example : ¬ LettersIn 3 40 (compStage nsAC) := by decide

/-- `c_j`: the callee's interval runs past the join gadget, so the letter
certificate it carries no longer confines it to `[lo, hi)`. -/
private def nsCJ : Stage :=
  { prog := nCalleeWide, b := 5, a := 13, c := 100, j := 15, m := 18 }

example : ¬ (nsCJ.c ≤ nsCJ.j) := by decide
example : StageCallee nsCJ := ⟨by decide, by decide, by decide⟩
example : ¬ LettersIn 3 40 (compStage nsCJ) := by decide

/-- `j_m`: the exit marker is inside the join gadget's own three-marker
window, so the gadget's top marker `40` escapes even though `m < hi`. -/
private def nsJM : Stage :=
  { prog := exCallee, b := 5, a := 13, c := 15, j := 38, m := 39 }

example : ¬ (nsJM.j + 3 ≤ nsJM.m) := by decide
example : nsJM.m < 40 := by decide
example : StageCallee nsJM := ⟨by decide, by decide, by decide⟩
example : ¬ LettersIn 3 40 (compStage nsJM) := by decide

/-- `m_hi`: the exit marker itself is outside, and the join gadget writes
it. -/
private def nsMHi : Stage :=
  { prog := exCallee, b := 5, a := 13, c := 15, j := 15, m := 45 }

example : ¬ (nsMHi.m < 40) := by decide
example : nsMHi.j + 3 ≤ nsMHi.m := by decide
example : StageCallee nsMHi := ⟨by decide, by decide, by decide⟩
example : ¬ LettersIn 3 40 (compStage nsMHi) := by decide

/-! ## Every `StageCallee` field, dropped

Three fields, three controls, and each breaks exactly the discipline it
carries — which is the content of the claim that a stage needs three of a
`Block`'s four syntactic fields and no more.  Note in particular the first:
`nCalleeWide` *is* `SoloProg 13 15`, because `50` is not a control letter of
`[13, 15)` and so is invisible to a `ctrlOf` count.  Only `LettersIn` sees
it.  That is why `soloProg_mono` needs a letter certificate. -/

private def nsLet : Stage :=
  { prog := nCalleeWide, b := 5, a := 13, c := 15, j := 15, m := 18 }
private def nsSolo : Stage :=
  { prog := nCalleeTwo, b := 5, a := 13, c := 15, j := 15, m := 18 }
private def nsTerm : Stage :=
  { prog := nCalleeTerm, b := 5, a := 13, c := 15, j := 15, m := 18 }

example : StageOK 3 40 nsLet :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
example : ¬ LettersIn 13 15 nCalleeWide := by decide
example : SoloProg 13 15 nCalleeWide := by decide
example : NonTerminal nCalleeWide := by decide
example : ¬ LettersIn 3 40 (compStage nsLet) := by decide

example : LettersIn 13 15 nCalleeTwo := by decide
example : ¬ SoloProg 13 15 nCalleeTwo := by decide
example : NonTerminal nCalleeTwo := by decide
example : ¬ SoloProg 3 40 (compStage nsSolo) := by decide

example : LettersIn 13 15 nCalleeTerm := by decide
example : SoloProg 13 15 nCalleeTerm := by decide
example : ¬ NonTerminal nCalleeTerm := by decide
example : ¬ NonTerminal (compStage nsTerm) := by decide

/-! ## Every `CompOK` field, dropped

Nine fields, nine controls.  Six of them use the empty stage list, because
with `L = []` the chain constraint collapses to `d = M` and the remaining
fields can be varied one at a time without having to re-lay a stage. -/

private def nF8 : Program ℕ := [⟨[8, 0], [0, 9], false⟩]
private def nF38 : Program ℕ := [⟨[38, 0], [0, 39], false⟩]
private def nF39 : Program ℕ := [⟨[39, 0], [0, 39], false⟩]
private def nFEsc : Program ℕ := [⟨[35, 0], [0, 50], false⟩]
private def nFTwo : Program ℕ := [⟨[35, 36], [0, 0], false⟩]
private def nFTerm : Program ℕ := [⟨[35, 0], [0, 36], true⟩]

/-! `base`: at `lo = 1` the separator `sep = 1` becomes a control letter of
the composite's own interval, and the prologue's right side `[M, bnd]` — one
marker and one boundary — starts counting as two. -/

example : ¬ (dataBound ≤ 1) := by decide
example : ¬ SoloProg 1 40 (compProg 1 5 5 9 [] nF9) := by decide

/-! `entry`: the first marker coincides with the composite's done marker, so
whatever is keyed there — here the drop gadget, since `L = []` — reads it. -/

example : ¬ (3 + 2 ≤ 4) := by decide
example : ¬ DoneFree 4 (compProg 3 4 4 8 [] nF8) := by decide

/-! `d_fa`: no room for the drop gadget's four markers below `f`. -/

example : ¬ (38 + 4 ≤ 38) := by decide
example : LettersIn 38 40 nF38 := by decide
example : SoloProg 38 40 nF38 := by decide
example : ¬ LettersIn 3 40 (compProg 3 38 38 38 [] nF38) := by decide

/-! `fa_fc`: `f`'s interval is one marker wide, so `f`'s done marker
`fa + 1` — which the epilogue relay is keyed on — is outside. -/

example : ¬ (39 + 2 ≤ 40) := by decide
example : LettersIn 39 40 nF39 := by decide
example : SoloProg 39 40 nF39 := by decide
example : ¬ LettersIn 3 40 (compProg 3 35 35 39 [] nF39) := by decide

/-! `fc_hi`: `f`'s interval is not inside the composite's, so `f`'s own
letter certificate lets it write outside. -/

example : ¬ (60 ≤ 40) := by decide
example : LettersIn 35 60 nFEsc := by decide
example : SoloProg 35 60 nFEsc := by decide
example : ¬ LettersIn 3 40 (compProg 3 5 31 35 [exStage, exStage2] nFEsc) := by
  decide

/-! `fLetters`: the same escaping program, now with `fc = 37` so that
`fc_hi` holds and it is the letter certificate that fails instead.  The
broken conclusion is the one directly above — same program, same escape,
different hypothesis withdrawn. -/

example : ¬ LettersIn 35 37 nFEsc := by decide
example : SoloProg 35 37 nFEsc := by decide

/-! `fSolo`: two control letters on a left side. -/

example : LettersIn 35 37 nFTwo := by decide
example : ¬ SoloProg 35 37 nFTwo := by decide
example : ¬ SoloProg 3 40 (compProg 3 5 31 35 [exStage, exStage2] nFTwo) := by
  decide

/-! `fNonTerminal`: a terminal rule inside `f` would stop the composite
early. -/

example : ¬ NonTerminal nFTerm := by decide
example : ¬ NonTerminal (compProg 3 5 31 35 [exStage, exStage2] nFTerm) := by
  decide

/-! `chain`: a stage list whose single stage is laid out badly.  `StageOK` is
a structure of `Prop`s and so carries no `Decidable` instance (GOTCHA:
`Inert` is in the same position); the refutation goes through the field. -/

example : ¬ StageOK 3 40 nsMHi := fun h => absurd h.m_hi (by decide)
example : ¬ LettersIn 3 40 (compProg 3 5 45 49 [nsMHi] nF9) := by decide

end Detlovs

end ComputabilityEquivalence
