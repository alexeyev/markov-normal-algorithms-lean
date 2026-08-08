import ComputabilityEquivalence.Models.DetlovsCompRun

-- Same rationale as `DetlovsComp.lean`: with auto-bound implicits on, a
-- mistyped index in a chain statement quietly becomes a fresh variable and
-- the induction stops saying anything.  Off, it is a hard error.
set_option autoImplicit false
set_option maxRecDepth 10000

/-!
# Detlovs compiler: the chain runs

`Models/DetlovsCompRun.lean` ran one stage; this file runs the whole row of them, in both the
direction the `val` clause needs and the direction the `dom` clause needs.

## `BlockChain`: `ChainOK`'s dynamic twin

`ChainOK` (`Models/DetlovsComp.lean`) carries what the *syntax* of a chain needs: each stage's
layout and its callee's three decidable disciplines.  The dynamics need
more — each stage's callee must actually compute something — so
`BlockChain lo hi n b L gs e` pairs every stage of `L` with a full `Block`
for the corresponding function in `gs`.  `BlockChain.toChainOK` forgets the
dynamics again (via `StageCallee.of_block`), so a chain built once serves
both the discipline lemmas of `Models/DetlovsComp.lean` and the run lemmas here.

## The two directions

**Forward** (`chain_reaches`): given a value `y_k ∈ g_k v` for every callee
— packaged as `List.Forall₂ (fun y g => y ∈ g v) ys gs` — the chain carries

```
cword b acc (enc v ++ bnd :: U)   ⟶*   cword e (ys.reverse ++ acc) (…)
```

The reversal is the one-stage consing, iterated: each stage pushes its result on
the *left* of the accumulator, so the first stage's result ends up deepest.
The assembly feeds `f` the accumulator as its argument tuple, which is why the
stage list there is laid out in reverse index order.

**Stuck** (`chain_stuck`): if the composite reached a word `w` where *no*
rule applies, then every callee converged — the lemma hands back the `ys`
with its `Forall₂` certificate, together with the run from the chain's exit
word to `w`, which is exactly where the assembly's epilogue (drop, then `f`'s own
block) picks up.

The per-stage step is `stage_dom_of_stuck`: trace the fetch forward
(`fetch_reaches_cword`), cut the stuck run at the callee's entry word
(`reaches_to_stuck`), reflect the stuck composite into a stuck callee
(`exists_stuck_nested`, the free-suffix transport built in `Models/DetlovsReflect.lean` for exactly
this call site), and hand the stuck callee word to the block's `dom` clause.
Convergence in hand, `stage_reaches` replays the stage *forward* to its exit
word, `reaches_to_stuck` cuts the stuck run there, and the induction
continues one stage to the right.

## Runs are linear

Both cuts ride on a small fact this file adds: if `u` reaches both `x` and
a stuck `w`, then `x` reaches `w` (`reaches_to_stuck`).  It is immediate
from `reaches_reaches` — deterministic runs out of one word form a line —
plus the observation that a stuck word reaches nothing but itself
(`reaches_eq_of_not_applies`).  Both are stated for an arbitrary alphabet;
they belong to the frame layer in spirit and sit here only to keep the
build shallow.
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-! ## Runs are linear: the tail of a stuck run -/

/-- A word with no applicable rule reaches nothing but itself. -/
theorem reaches_eq_of_not_applies {α : Type} [DecidableEq α] {p : Program α}
    {w x : Word α} (h : Reaches p w x) (hna : ¬ Applies p w) : x = w := by
  cases h with
  | refl _ => rfl
  | head hs _ => exact absurd (applies_of_step_next hs) hna

/-- **Cutting a stuck run.**  If `u` reaches `x`, and `u` also reaches a
word `w` where no rule applies, then the run to `w` passed through `x`.
This is what turns each forward gadget lemma into a wayline of the stuck
run in the `dom` direction. -/
theorem reaches_to_stuck {α : Type} [DecidableEq α] {p : Program α}
    {u x w : Word α} (hx : Reaches p u x) (hw : Reaches p u w)
    (hna : ¬ Applies p w) : Reaches p x w := by
  rcases reaches_reaches hx hw with h | h
  · exact h
  · rw [reaches_eq_of_not_applies h hna]
    exact .refl _

/-! ## A chain of stages with their blocks -/

/-- **`BlockChain lo hi n b L gs e`**: the stages of `L`, laid out inside
`[lo, hi)` from entry marker `b` to exit marker `e` exactly as in
`ChainOK`, each carrying a `Block` for the corresponding function of `gs`.
The lists are forced to have the same length by the constructors. -/
inductive BlockChain (lo hi n : ℕ) :
    ℕ → List Stage → List (List.Vector ℕ n →. ℕ) → ℕ → Prop
  | nil (b : ℕ) : BlockChain lo hi n b [] [] b
  | cons {s : Stage} {L : List Stage} {g : List.Vector ℕ n →. ℕ}
      {gs : List (List.Vector ℕ n →. ℕ)} {e : ℕ}
      (hs : StageOK lo hi s) (B : Block n g s.prog s.a s.c)
      (h : BlockChain lo hi n s.m L gs e) :
      BlockChain lo hi n s.b (s :: L) (g :: gs) e

/-- Forgetting the dynamics: a `BlockChain` is a `ChainOK`, so the `Models/DetlovsComp.lean`
discipline lemmas apply to any chain the run lemmas apply to. -/
theorem BlockChain.toChainOK {lo hi n b e : ℕ} {L : List Stage}
    {gs : List (List.Vector ℕ n →. ℕ)}
    (h : BlockChain lo hi n b L gs e) : ChainOK lo hi b L e := by
  induction h with
  | nil b => exact ChainOK.nil b
  | cons hs B _ ih => exact ChainOK.cons hs (StageCallee.of_block B) ih

/-! ## The forward chain run -/

/-- **The chain runs, given a value for every callee.**  Each stage conses
its callee's value onto the accumulator, so the chain appends the *reversal*
of `ys`.  The prefix certificate moves right by `lhsMarkedIn_prefix_stage`
as the induction walks the chain. -/
theorem chain_reaches {Q P S : Program ℕ} {lo hi n b e : ℕ} {L : List Stage}
    {gs : List (List.Vector ℕ n →. ℕ)}
    (hQ : Q = P ++ stagesProg L ++ S) (hd : dataBound ≤ lo)
    (hC : BlockChain lo hi n b L gs e) (hP : LhsMarkedIn lo hi lo b P)
    (acc : List ℕ) (v : List.Vector ℕ n) {U : Word ℕ} (hU : FrameOK lo hi U)
    {ys : List ℕ} (hys : List.Forall₂ (fun y g => y ∈ g v) ys gs) :
    Reaches Q (cword b acc (encList stick sep v.toList ++ bnd :: U))
      (cword e (ys.reverse ++ acc)
        (encList stick sep v.toList ++ bnd :: U)) := by
  induction hC generalizing P acc ys with
  | nil b =>
    cases hys
    exact .refl _
  | @cons s L g gs e hs B hchain ih =>
    cases hys with
    | @cons y _ ys' _ hy hys' =>
      have hQ1 : Q = P ++ compStage s ++ (stagesProg L ++ S) := by
        rw [hQ]; simp [stagesProg]
      have h1 := stage_reaches hQ1 hd hs B hP acc v hU hy
      have hQ2 : Q = (P ++ compStage s) ++ stagesProg L ++ S := by
        rw [hQ]; simp [stagesProg]
      have hP2 : LhsMarkedIn lo hi lo s.m (P ++ compStage s) :=
        lhsMarkedIn_prefix_stage hd hs (StageCallee.of_block B) hP
      have h2 := ih hQ2 hP2 (y :: acc) hys'
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact h1.trans h2

/-! ## The stuck chain -/

/-- **A stuck composite means this stage's callee converged.**  The fetch
is traced forward and the stuck run cut at the callee's entry word; from
there `exists_stuck_nested` reflects the composite's stuckness into the
callee, whose `dom` clause answers.  Everything after the callee — its own
relay, the join, the later stages, the epilogue — sits in the free suffix
and costs nothing. -/
theorem stage_dom_of_stuck {Q P S : Program ℕ} {lo hi : ℕ} {s : Stage}
    {n : ℕ} {g : List.Vector ℕ n →. ℕ}
    (hQ : Q = P ++ compStage s ++ S) (hd : dataBound ≤ lo)
    (hs : StageOK lo hi s) (B : Block n g s.prog s.a s.c)
    (hP : LhsMarkedIn lo hi lo s.b P)
    (acc : List ℕ) (v : List.Vector ℕ n) {U : Word ℕ} (hU : FrameOK lo hi U)
    {w : Word ℕ}
    (hw : Reaches Q (cword s.b acc (encList stick sep v.toList ++ bnd :: U)) w)
    (hna : ¬ Applies Q w) : (g v).Dom := by
  have h1 := hs.lo_b
  have h2 := hs.b_a
  have h3 := hs.a_c
  have h4 := hs.c_j
  have h5 := hs.j_m
  have h6 := hs.m_hi
  have hFv : FrameOK lo hi (encList stick sep v.toList ++ bnd :: U) :=
    frameOK_encList hd v.toList hU
  have hFrame : FrameOK lo hi
      (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U)) :=
    frameOK_encList hd acc hFv
  have hFrame' : FrameOK s.a s.c
      (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U)) :=
    frameOK_mono (by omega) (by omega) hFrame
  have hQf : Q = P ++ fetchProg s.b s.a ++
      ((s.prog ++ (relayRule (s.a + 1) s.j :: joinProg s.j s.m)) ++ S) := by
    rw [hQ, compStage]; simp
  have hfetch : Reaches Q
      (cword s.b acc (encList stick sep v.toList ++ bnd :: U))
      (cword s.a v.toList (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) :=
    fetch_reaches_cword hQf hd (by omega) (by omega) hP acc v.toList hU
  have hcw : Reaches Q
      (cword s.a v.toList (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) w :=
    reaches_to_stuck hfetch hw hna
  have hQc : Q = (P ++ fetchProg s.b s.a) ++ s.prog ++
      ((relayRule (s.a + 1) s.j :: joinProg s.j s.m) ++ S) := by
    rw [hQ, compStage]; simp
  have hKP : KeyedOutside lo hi s.a s.c P :=
    keyedOutside_of_lhsMarkedIn hP (Or.inl (by omega))
  have hKf : KeyedOutside lo hi s.a s.c (fetchProg s.b s.a) :=
    keyedOutside_of_lhsMarkedIn (lhsMarkedIn_fetchProg hd (by omega) (by omega))
      (Or.inl (by omega))
  have hKPf : KeyedOutside lo hi s.a s.c (P ++ fetchProg s.b s.a) :=
    keyedOutside_append hKP hKf
  have hConf : Confined lo hi s.a s.c
      (cword s.a v.toList (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) :=
    confined_cword hd ⟨le_refl _, by omega⟩ hFrame
  obtain ⟨x, hx, hnax⟩ :=
    exists_stuck_nested hQc hd hKPf B.letters hConf hcw hna
  exact B.dom v _ hFrame' x hx hnax

/-- **A stuck composite means the whole chain converged.**  Walking the
chain left to right: this stage's callee converged
(`stage_dom_of_stuck`), so the stage runs forward to its exit word
(`stage_reaches` at the converged value), the stuck run cuts there
(`reaches_to_stuck`), and the tail continues.  What comes back is the
forward hypothesis of `chain_reaches` — the `ys` with its `Forall₂`
certificate — plus the stuck run's tail out of the chain's exit word,
where the epilogue takes over. -/
theorem chain_stuck {Q P S : Program ℕ} {lo hi n b e : ℕ} {L : List Stage}
    {gs : List (List.Vector ℕ n →. ℕ)}
    (hQ : Q = P ++ stagesProg L ++ S) (hd : dataBound ≤ lo)
    (hC : BlockChain lo hi n b L gs e) (hP : LhsMarkedIn lo hi lo b P)
    (acc : List ℕ) (v : List.Vector ℕ n) {U : Word ℕ} (hU : FrameOK lo hi U)
    {w : Word ℕ}
    (hw : Reaches Q (cword b acc (encList stick sep v.toList ++ bnd :: U)) w)
    (hna : ¬ Applies Q w) :
    ∃ ys : List ℕ, List.Forall₂ (fun y g => y ∈ g v) ys gs ∧
      Reaches Q (cword e (ys.reverse ++ acc)
        (encList stick sep v.toList ++ bnd :: U)) w := by
  induction hC generalizing P acc with
  | nil b => exact ⟨[], List.Forall₂.nil, hw⟩
  | @cons s L g gs e hs B hchain ih =>
    have hQ1 : Q = P ++ compStage s ++ (stagesProg L ++ S) := by
      rw [hQ]; simp [stagesProg]
    have hDom : (g v).Dom :=
      stage_dom_of_stuck hQ1 hd hs B hP acc v hU hw hna
    have hy : (g v).get hDom ∈ g v := Part.get_mem hDom
    have h1 := stage_reaches hQ1 hd hs B hP acc v hU hy
    have hw2 := reaches_to_stuck h1 hw hna
    have hQ2 : Q = (P ++ compStage s) ++ stagesProg L ++ S := by
      rw [hQ]; simp [stagesProg]
    have hP2 : LhsMarkedIn lo hi lo s.m (P ++ compStage s) :=
      lhsMarkedIn_prefix_stage hd hs (StageCallee.of_block B) hP
    obtain ⟨ys', hys', hrest⟩ :=
      ih hQ2 hP2 ((g v).get hDom :: acc) hw2
    refine ⟨(g v).get hDom :: ys', List.Forall₂.cons hy hys', ?_⟩
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact hrest

end Detlovs

end ComputabilityEquivalence
