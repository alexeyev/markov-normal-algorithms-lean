import ComputabilityEquivalence.Models.DetlovsCompAssemble

-- Same rationale as `DetlovsComp.lean`: with auto-bound implicits on, a
-- mistyped loop marker quietly becomes a fresh variable and the induction
-- stops saying anything.  Off, it is a hard error.
set_option autoImplicit false
set_option maxRecDepth 10000

/-!
# Detlovs compiler: the `prec` loop runs

The design (validated end to end by `scripts/prec_smoke.py`
before any Lean): `prec f g` is compiled as **a stage chain in a loop**.
The working word carries a single state region

```
    state = j :: k :: IH :: w      (j remaining, k done, k + j = x)
```

and `precProg` has three phases sharing the loop-head marker `Mt`:

* **prologue** — `openRule lo pM ::` a chain computing
  `(x :: w) ↦ (x :: 0 :: f w :: w)` componentwise, then `dropProg pd Mt`
  retires the spent input and its exit marker *is* the loop entry;
* **loop body** — `decRule Mt Md = ⟨[Mt, stick], [Md, bnd], false⟩`
  decrements the head entry *and* opens the chain's empty accumulator in
  one rewrite (the `openRule` trick keyed two letters deep); a chain
  computes the next state `(j :: k+1 :: g(k,IH,w) :: w)` componentwise;
  `dropProg bd Mt` retires the old state — **the back-jump is just the
  drop's exit marker**;
* **exit** — the twin `popRule Mt Mx = ⟨[Mt, sep], [Mx, bnd], false⟩`
  pops the spent zero, a one-stage chain extracts `IH`, and
  `dropProg xd (lo + 1)` lands the block's done word.

`prec_loop` is the induction on the head entry `j`, with invariant word
`cword Mt (j :: k :: IH :: w) U` — garbage-free, since every iteration's
drop retires exactly the spent state.  Its interface is *semantic*: the
caller supplies, per state, the chain's value list together with the fact
that it reverses onto the next state (`hys`/`hxs`); all vector and
`mOfFn` plumbing stays in the assembly layer.  `loopVal` is the
mathematical content of the loop and `loopVal_eq` folds it back onto
`Nat.rec`, which is what `Nat.Primrec'.prec` speaks.

At the two seam rules the callee chains are dormant for the usual window
reasons, but the *other loop rule* is dormant for a new one: both are
keyed on `Mt` itself, so `PinnedAway` cannot retire them — what does is
the second lhs letter (`stick` vs `sep`), through
`rewriteFirst?_pair_miss`.  That is the whole content of the branch.
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-! ## The loop rules and the program -/

def decRule (Mt Md : ℕ) : Rule ℕ := ⟨[Mt, stick], [Md, bnd], false⟩

def popRule (Mt Mx : ℕ) : Rule ℕ := ⟨[Mt, sep], [Mx, bnd], false⟩

def precProg (lo pM pd Mt Md bd Mx xd : ℕ)
    (PL BL XL : List Stage) : Program ℕ :=
  openRule lo pM ::
    (stagesProg PL ++ (dropProg pd Mt ++ (decRule Mt Md ::
      (stagesProg BL ++ (dropProg bd Mt ++ (popRule Mt Mx ::
        (stagesProg XL ++ dropProg xd (lo + 1))))))))

/-! ## The loop's mathematical content -/

def loopVal (G : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, IH => IH
  | j + 1, k, IH => loopVal G j (k + 1) (G k IH)

theorem loopVal_eq (G : ℕ → ℕ → ℕ) (I : ℕ) :
    ∀ j k, loopVal G j k (Nat.rec I (fun y ih => G y ih) k) =
      Nat.rec I (fun y ih => G y ih) (k + j) := by
  intro j
  induction j with
  | zero => intro k; simp [loopVal]
  | succ j ih =>
    intro k
    have h1 : loopVal G (j + 1) k (Nat.rec I (fun y ih => G y ih) k) =
        loopVal G j (k + 1) (G k (Nat.rec I (fun y ih => G y ih) k)) := rfl
    have h2 : G k (Nat.rec I (fun y ih => G y ih) k) =
        Nat.rec I (fun y ih => G y ih) (k + 1) := rfl
    rw [h1, h2, ih (k + 1), show k + 1 + j = k + (j + 1) from by omega]

/-! ## The loop runs -/

theorem prec_loop {lo hi pM pd Mt Md bd Mx xd n : ℕ}
    {PL BL XL : List Stage}
    {gsB : List (List.Vector ℕ (n + 3) →. ℕ)}
    {gsX : List (List.Vector ℕ (n + 2) →. ℕ)}
    {w : List ℕ} (hw : w.length = n) {G : ℕ → ℕ → ℕ}
    (hd : dataBound ≤ lo) (hpM : lo + 2 ≤ pM)
    (hPC : ChainOK lo hi pM PL pd) (hMt : pd + 4 ≤ Mt) (hMd : Mt + 1 ≤ Md)
    (hBC : BlockChain lo hi (n + 3) Md BL gsB bd) (hMx : bd + 4 ≤ Mx)
    (hXC : BlockChain lo hi (n + 2) Mx XL gsX xd) (hxd : xd + 4 ≤ hi)
    (hys : ∀ j k IH : ℕ, ∀ s : List.Vector ℕ (n + 3),
      s.toList = j :: k :: IH :: w → ∃ ys : List ℕ,
      List.Forall₂ (fun y gg => y ∈ gg s) ys gsB ∧
      ys.reverse = j :: (k + 1) :: G k IH :: w)
    (hxs : ∀ k IH : ℕ, ∀ s : List.Vector ℕ (n + 2),
      s.toList = k :: IH :: w → ∃ ys : List ℕ,
      List.Forall₂ (fun y gg => y ∈ gg s) ys gsX ∧
      ys.reverse = [IH])
    {U : Word ℕ} (hU : FrameOK lo hi U) :
    ∀ j k IH : ℕ,
      Reaches (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
        (cword Mt (j :: k :: IH :: w) U)
        (cword (lo + 1) [loopVal G j k IH] U) := by
  have hpd : pM ≤ pd := hPC.le
  have hbd : Md ≤ bd := hBC.toChainOK.le
  have hxd' : Mx ≤ xd := hXC.toChainOK.le
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hstL : stick < lo := by omega
  have hspL : sep < lo := by omega
  have hbnL : bnd < lo := by omega
  -- the standing prefix certificates
  have hMopen : LhsMarkedIn lo hi lo pM [openRule lo pM] :=
    lhsMarkedIn_openRule (by omega) (by omega)
  have hMPL : LhsMarkedIn lo hi pM pd (stagesProg PL) :=
    lhsMarkedIn_stagesProg hd hPC
  have hMdropP : LhsMarkedIn lo hi pd (pd + 4) (dropProg pd Mt) :=
    lhsMarkedIn_dropProg hd (by omega) (by omega)
  have hMdec : LhsMarkedIn lo hi Mt (Mt + 1) [decRule Mt Md] :=
    lhsMarkedIn_cons ⟨Mt, by simp [decRule], ⟨by omega, by omega⟩,
      ⟨le_refl _, by omega⟩⟩ lhsMarkedIn_nil
  have hMBL : LhsMarkedIn lo hi Md bd (stagesProg BL) :=
    lhsMarkedIn_stagesProg hd hBC.toChainOK
  have hMdropB : LhsMarkedIn lo hi bd (bd + 4) (dropProg bd Mt) :=
    lhsMarkedIn_dropProg hd (by omega) (by omega)
  have hMpop : LhsMarkedIn lo hi Mt (Mt + 1) [popRule Mt Mx] :=
    lhsMarkedIn_cons ⟨Mt, by simp [popRule], ⟨by omega, by omega⟩,
      ⟨le_refl _, by omega⟩⟩ lhsMarkedIn_nil
  have hMXL : LhsMarkedIn lo hi Mx xd (stagesProg XL) :=
    lhsMarkedIn_stagesProg hd hXC.toChainOK
  -- the prefix up to the dec rule, marked below Mt
  have hMpre : LhsMarkedIn lo hi lo Mt
      (openRule lo pM :: stagesProg PL ++ dropProg pd Mt) :=
    lhsMarkedIn_append
      (lhsMarkedIn_append (lhsMarkedIn_mono hMopen (le_refl _) (by omega))
        (lhsMarkedIn_mono hMPL (by omega) (by omega)))
      (lhsMarkedIn_mono hMdropP (by omega) (by omega))
  intro j
  induction j with
  | zero =>
    intro k IH
    -- the state region and its frames
    have hFst : FrameOK lo hi (encList stick sep (k :: IH :: w) ++ bnd :: U) :=
      frameOK_encList hd (k :: IH :: w) hU
    have hIst : Inert lo hi (encList stick sep (k :: IH :: w) ++ bnd :: U) :=
      inert_of_frameOK hFst
    have hctrl : ctrlOf lo hi (cword Mt (0 :: k :: IH :: w) U) = [Mt] := by
      show ctrlOf lo hi ([] ++ Mt :: (sep ::
        (encList stick sep (k :: IH :: w) ++ bnd :: U))) = [Mt]
      exact ctrlOf_marker inert_nil
        (inert_cons (Or.inl hspL) hIst) (by omega) (by omega)
    -- the pop seam fires; everything earlier is dormant
    have hQpop : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
        ((openRule lo pM :: stagesProg PL ++ dropProg pd Mt) ++
          (decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt))) ++
          [popRule Mt Mx] ++ (stagesProg XL ++ dropProg xd (lo + 1)) := by
      simp [precProg]
    have hmissdec : rewriteFirst? (decRule Mt Md).lhs (decRule Mt Md).rhs
        (cword Mt (0 :: k :: IH :: w) U) = none := by
      show rewriteFirst? [Mt, stick] [Md, bnd] ([] ++ Mt :: sep ::
        (encList stick sep (k :: IH :: w) ++ bnd :: U)) = none
      exact rewriteFirst?_pair_miss _ List.not_mem_nil
        (not_mem_of_inert hIst (by omega) (by omega)) (by omega) (by omega)
    have hnapre : ¬ Applies
        ((openRule lo pM :: stagesProg PL ++ dropProg pd Mt) ++
          (decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt)))
        (cword Mt (0 :: k :: IH :: w) U) := by
      refine not_applies_append
        (p := openRule lo pM :: stagesProg PL ++ dropProg pd Mt)
        (q := decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt))
        (not_applies_of_pinnedAway
          (pinnedAway_of_lhsMarkedIn hMpre (by omega)) hctrl) ?_
      show ¬ Applies ([decRule Mt Md] ++ (stagesProg BL ++ dropProg bd Mt)) _
      refine not_applies_append (p := [decRule Mt Md])
        (q := stagesProg BL ++ dropProg bd Mt)
        (not_applies_singleton hmissdec)
        (not_applies_of_pinnedAway ?_ hctrl)
      exact pinnedAway_append
        (pinnedAway_of_lhsMarkedIn hMBL (by omega))
        (pinnedAway_of_lhsMarkedIn hMdropB (by omega))
    have hrwpop : rewriteFirst? (popRule Mt Mx).lhs (popRule Mt Mx).rhs
        (cword Mt (0 :: k :: IH :: w) U) =
        some (cword Mx [] (encList stick sep (k :: IH :: w) ++ bnd :: U)) := by
      show rewriteFirst? [Mt, sep] [Mx, bnd] ([] ++ Mt :: sep ::
        (encList stick sep (k :: IH :: w) ++ bnd :: U)) = _
      rw [rewriteFirst?_pair_hit _ List.not_mem_nil
        (not_mem_of_inert hIst (by omega) (by omega)) (by omega)]
      rfl
    have hstep0 : step (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
        (cword Mt (0 :: k :: IH :: w) U)
        = .next (cword Mx [] (encList stick sep (k :: IH :: w) ++ bnd :: U)) :=
      step_seam hQpop rfl hnapre hrwpop
    -- the exit chain
    have hQx : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt ++
          (decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt)) ++
          [popRule Mt Mx]) ++ stagesProg XL ++ dropProg xd (lo + 1) := by
      simp [precProg]
    have hMprex : LhsMarkedIn lo hi lo Mx
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt ++
          (decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt)) ++
          [popRule Mt Mx]) := by
      refine lhsMarkedIn_append (lhsMarkedIn_append
        (lhsMarkedIn_mono hMpre (le_refl _) (by omega)) ?_)
        (lhsMarkedIn_mono hMpop (by omega) (by omega))
      show LhsMarkedIn lo hi lo Mx
        ([decRule Mt Md] ++ (stagesProg BL ++ dropProg bd Mt))
      exact lhsMarkedIn_append
        (lhsMarkedIn_mono hMdec (by omega) (by omega))
        (lhsMarkedIn_append (lhsMarkedIn_mono hMBL (by omega) (by omega))
          (lhsMarkedIn_mono hMdropB (by omega) (by omega)))
    obtain ⟨ysX, hysX, hrevX⟩ := hxs k IH
      ⟨k :: IH :: w, by simp [hw]⟩ rfl
    have hchainX := chain_reaches hQx hd hXC hMprex [] ⟨k :: IH :: w, by
      simp [hw]⟩ hU hysX
    rw [List.append_nil, hrevX] at hchainX
    -- the final drop
    have hQd : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt ++
          (decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt)) ++
          [popRule Mt Mx] ++ stagesProg XL) ++ dropProg xd (lo + 1) ++ [] := by
      simp [precProg]
    have hMprexd : LhsMarkedIn lo hi lo xd
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt ++
          (decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt)) ++
          [popRule Mt Mx] ++ stagesProg XL) :=
      lhsMarkedIn_append (lhsMarkedIn_mono hMprex (le_refl _) (by omega))
        (lhsMarkedIn_mono hMXL (by omega) (le_refl _))
    have hdropX := drop_reaches hQd hd (by omega) (by omega) hMprexd
      [IH] (k :: IH :: w) (inert_of_frameOK hU)
    exact (Reaches.single hstep0).trans (hchainX.trans hdropX)
  | succ j ih =>
    intro k IH
    have hFst : FrameOK lo hi
        (encList stick sep (j :: k :: IH :: w) ++ bnd :: U) :=
      frameOK_encList hd (j :: k :: IH :: w) hU
    have hIst : Inert lo hi
        (encList stick sep (j :: k :: IH :: w) ++ bnd :: U) :=
      inert_of_frameOK hFst
    have hctrl : ctrlOf lo hi (cword Mt ((j + 1) :: k :: IH :: w) U) = [Mt] := by
      show ctrlOf lo hi ([] ++ Mt :: (stick ::
        (encList stick sep (j :: k :: IH :: w) ++ bnd :: U))) = [Mt]
      exact ctrlOf_marker inert_nil
        (inert_cons (Or.inl hstL) hIst) (by omega) (by omega)
    -- the dec seam fires; the prefix is dormant
    have hQdec : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt) ++
          [decRule Mt Md] ++
          (stagesProg BL ++ (dropProg bd Mt ++ (popRule Mt Mx ::
            (stagesProg XL ++ dropProg xd (lo + 1))))) := by
      simp [precProg]
    have hrwdec : rewriteFirst? (decRule Mt Md).lhs (decRule Mt Md).rhs
        (cword Mt ((j + 1) :: k :: IH :: w) U) =
        some (cword Md []
          (encList stick sep (j :: k :: IH :: w) ++ bnd :: U)) := by
      show rewriteFirst? [Mt, stick] [Md, bnd] ([] ++ Mt :: stick ::
        (encList stick sep (j :: k :: IH :: w) ++ bnd :: U)) = _
      rw [rewriteFirst?_pair_hit _ List.not_mem_nil
        (not_mem_of_inert hIst (by omega) (by omega)) (by omega)]
      rfl
    have hstep0 : step (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
        (cword Mt ((j + 1) :: k :: IH :: w) U)
        = .next (cword Md []
            (encList stick sep (j :: k :: IH :: w) ++ bnd :: U)) :=
      step_seam hQdec rfl
        (not_applies_of_pinnedAway
          (pinnedAway_of_lhsMarkedIn hMpre (by omega)) hctrl) hrwdec
    -- the body chain
    have hQb : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt ++
          [decRule Mt Md]) ++ stagesProg BL ++
          (dropProg bd Mt ++ (popRule Mt Mx ::
            (stagesProg XL ++ dropProg xd (lo + 1)))) := by
      simp [precProg]
    have hMpreb : LhsMarkedIn lo hi lo Md
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt ++
          [decRule Mt Md]) :=
      lhsMarkedIn_append (lhsMarkedIn_mono hMpre (le_refl _) (by omega))
        (lhsMarkedIn_mono hMdec (by omega) (by omega))
    obtain ⟨ysB, hysB, hrevB⟩ := hys j k IH
      ⟨j :: k :: IH :: w, by simp [hw]⟩ rfl
    have hchainB := chain_reaches hQb hd hBC hMpreb []
      ⟨j :: k :: IH :: w, by simp [hw]⟩ hU hysB
    rw [List.append_nil, hrevB] at hchainB
    -- the back drop
    have hQdb : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt ++
          [decRule Mt Md] ++ stagesProg BL) ++ dropProg bd Mt ++
          (popRule Mt Mx :: (stagesProg XL ++ dropProg xd (lo + 1))) := by
      simp [precProg]
    have hMprebd : LhsMarkedIn lo hi lo bd
        (openRule lo pM :: stagesProg PL ++ dropProg pd Mt ++
          [decRule Mt Md] ++ stagesProg BL) :=
      lhsMarkedIn_append (lhsMarkedIn_mono hMpreb (le_refl _) (by omega))
        (lhsMarkedIn_mono hMBL (by omega) (le_refl _))
    have hdropB := drop_reaches hQdb hd (by omega) (by omega) hMprebd
      (j :: (k + 1) :: G k IH :: w) (j :: k :: IH :: w)
      (inert_of_frameOK hU)
    -- close the loop
    have hrec := ih (k + 1) (G k IH)
    exact (Reaches.single hstep0).trans (hchainB.trans (hdropB.trans hrec))

/-! ## The prologue runs -/

theorem prec_prologue {lo hi pM pd Mt Md bd Mx xd q : ℕ}
    {PL BL XL : List Stage}
    {gsP : List (List.Vector ℕ q →. ℕ)}
    {inp : List ℕ} (hinp : inp.length = q)
    (hd : dataBound ≤ lo) (hpM : lo + 2 ≤ pM)
    (hPC : BlockChain lo hi q pM PL gsP pd) (hMt : pd + 4 ≤ Mt)
    (hMthi : Mt < hi) {st : List ℕ}
    (hps : ∀ s : List.Vector ℕ q, s.toList = inp →
      ∃ ys : List ℕ, List.Forall₂ (fun y gg => y ∈ gg s) ys gsP ∧
      ys.reverse = st)
    {U : Word ℕ} (hU : FrameOK lo hi U) :
    Reaches (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
      (cword lo inp U) (cword Mt st U) := by
  have hpd : pM ≤ pd := hPC.toChainOK.le
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hFin : FrameOK lo hi (encList stick sep inp ++ bnd :: U) :=
    frameOK_encList hd inp hU
  -- the opening rule
  have hQ0 : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
      [] ++ [openRule lo pM] ++
        (stagesProg PL ++ (dropProg pd Mt ++ (decRule Mt Md ::
          (stagesProg BL ++ (dropProg bd Mt ++ (popRule Mt Mx ::
            (stagesProg XL ++ dropProg xd (lo + 1)))))))) := rfl
  have hrw0 : rewriteFirst? (openRule lo pM).lhs (openRule lo pM).rhs
      (cword lo inp U) =
      some (cword pM [] (encList stick sep inp ++ bnd :: U)) := by
    show rewriteFirst? [lo] [pM, bnd]
      ([] ++ lo :: (encList stick sep inp ++ bnd :: U)) = _
    rw [rewriteFirst?_single_hit _ List.not_mem_nil
      (not_mem_of_inert (inert_of_frameOK hFin) (le_refl _) (by omega))]
    rfl
  have hstep0 : step (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
      (cword lo inp U)
      = .next (cword pM [] (encList stick sep inp ++ bnd :: U)) :=
    step_seam hQ0 rfl not_applies_nil hrw0
  -- the prologue chain
  have hQp : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
      [openRule lo pM] ++ stagesProg PL ++
        (dropProg pd Mt ++ (decRule Mt Md ::
          (stagesProg BL ++ (dropProg bd Mt ++ (popRule Mt Mx ::
            (stagesProg XL ++ dropProg xd (lo + 1))))))) := by
    simp [precProg]
  have hMopen : LhsMarkedIn lo hi lo pM [openRule lo pM] :=
    lhsMarkedIn_openRule (by omega) (by omega)
  obtain ⟨ysP, hysP, hrevP⟩ := hps ⟨inp, hinp⟩ rfl
  have hchainP := chain_reaches hQp hd hPC hMopen [] ⟨inp, hinp⟩ hU hysP
  rw [List.append_nil, hrevP] at hchainP
  -- the drop onto the loop head
  have hQd : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
      (openRule lo pM :: stagesProg PL) ++ dropProg pd Mt ++
        (decRule Mt Md :: (stagesProg BL ++ (dropProg bd Mt ++
          (popRule Mt Mx :: (stagesProg XL ++ dropProg xd (lo + 1)))))) := by
    simp [precProg]
  have hMpre : LhsMarkedIn lo hi lo pd (openRule lo pM :: stagesProg PL) :=
    lhsMarkedIn_append (lhsMarkedIn_mono hMopen (le_refl _) (by omega))
      (lhsMarkedIn_mono (lhsMarkedIn_stagesProg hd hPC.toChainOK)
        (by omega) (le_refl _))
  have hdropP := drop_reaches hQd hd (by omega) (by omega) hMpre
    st inp (inert_of_frameOK hU)
  exact (Reaches.single hstep0).trans (hchainP.trans hdropP)

/-!
## The assembly

The component families (`precPVal`/`precBVal`/`precXVal`, `Part.some`-wrapped
as `precPF`/`precBF`/`precXF`) spell out, index by index, what the three
chains compute: the prologue maps the input `(x :: w)` to the initial state
`(x :: 0 :: f w :: w)`, the body maps a state to the next state, the exit
extracts `IH`.  Every component is an existing block — a projection, the
zero composite, or a `comp` composite normalised to `Part.some` shape by
`hasBlock_comp_some` (the `mOfFn`-of-`some` collapse, `Compiled.of_eq`-style).

`PrecOK` carries the layout, and the four disciplines of `precProg` are read
off it exactly as `compProg`'s were (`Models/DetlovsComp.lean`) — the only new rules are the
prologue opener and the two loop rules, each a one-line `ctrlOf` computation.

`hasBlock_prec` then allocates the three chains greedily
(`exists_blockChain`), instantiates `hi` at the top of the exit drop, and
discharges the loop's semantic interface: per state, the chain's value list
is the next state read through the `mOfFn` bridge, with every `get` fact
falling to `rfl` because the state vector is destructured first.  The `dom`
clause is `trivial` — `Nat.Primrec'` functions are total, exactly as the
route doc promised.
-/

/-! ## Component-block helpers -/

theorem hasBlock_zeroConst {m : ℕ} : HasBlock m (fun _ => Part.some 0) := by
  have h : HasBlock m fun v : List.Vector ℕ m =>
      (List.Vector.mOfFn fun i : Fin 0 =>
        (i.elim0 : List.Vector ℕ m →. ℕ) v) >>=
        (fun _ : List.Vector ℕ 0 => Part.some 0) :=
    hasBlock_comp hasBlock_zero fun i => i.elim0
  refine h.of_eq fun v => ?_
  rw [show (List.Vector.mOfFn fun i : Fin 0 =>
    (i.elim0 : List.Vector ℕ m →. ℕ) v) = Part.some List.Vector.nil from rfl]
  simp [Part.bind_eq_bind, Part.bind_some]

theorem hasBlock_comp_some {m n : ℕ} {gf : List.Vector ℕ n → ℕ}
    (hf : HasBlock n (fun v => Part.some (gf v))) (ix : Fin n → Fin m) :
    HasBlock m (fun s =>
      Part.some (gf (List.Vector.ofFn fun i => s.get (ix i)))) := by
  have h := hasBlock_comp hf (fun i => hasBlock_get (ix i))
  refine h.of_eq fun v => ?_
  simp only [Vector.mOfFn_part_some, Part.bind_eq_bind, Part.bind_some]

/-! ## The component families -/

def precPVal {n : ℕ} (f : List.Vector ℕ n → ℕ) :
    Fin (n + 3) → List.Vector ℕ (n + 1) → ℕ := fun m =>
  match m with
  | ⟨0, _⟩ => fun s => s.get ⟨0, by omega⟩
  | ⟨1, _⟩ => fun _ => 0
  | ⟨2, _⟩ => fun s =>
      f (List.Vector.ofFn fun i => s.get ⟨(i : ℕ) + 1, by omega⟩)
  | ⟨t + 3, ht⟩ => fun s => s.get ⟨t + 1, by omega⟩

def precBVal {n : ℕ} (g : List.Vector ℕ (n + 2) → ℕ) :
    Fin (n + 3) → List.Vector ℕ (n + 3) → ℕ := fun m =>
  match m with
  | ⟨0, _⟩ => fun s => s.get ⟨0, by omega⟩
  | ⟨1, _⟩ => fun s => s.get ⟨1, by omega⟩ + 1
  | ⟨2, _⟩ => fun s =>
      g (List.Vector.ofFn fun i => s.get ⟨(i : ℕ) + 1, by omega⟩)
  | ⟨t + 3, ht⟩ => fun s => s.get ⟨t + 3, by omega⟩

def precXVal {n : ℕ} : Fin 1 → List.Vector ℕ (n + 2) → ℕ :=
  fun _ s => s.get ⟨1, by omega⟩

/-- The prologue component family, `Part.some`-wrapped. -/
def precPF {n : ℕ} (f : List.Vector ℕ n → ℕ) :
    Fin (n + 3) → List.Vector ℕ (n + 1) →. ℕ :=
  fun m s => Part.some (precPVal f m s)

/-- The body component family, `Part.some`-wrapped. -/
def precBF {n : ℕ} (g : List.Vector ℕ (n + 2) → ℕ) :
    Fin (n + 3) → List.Vector ℕ (n + 3) →. ℕ :=
  fun m s => Part.some (precBVal g m s)

/-- The exit component family, `Part.some`-wrapped. -/
def precXF {n : ℕ} : Fin 1 → List.Vector ℕ (n + 2) →. ℕ :=
  fun m s => Part.some (precXVal m s)

theorem hasBlock_precPVal {n : ℕ} {f : List.Vector ℕ n → ℕ}
    (hf : HasBlock n (fun v => Part.some (f v))) (m : Fin (n + 3)) :
    HasBlock (n + 1) (fun s => Part.some (precPVal f m s)) := by
  rcases m with ⟨(_ | _ | _ | t), hm⟩
  · exact hasBlock_get ⟨0, by omega⟩
  · exact hasBlock_zeroConst
  · exact hasBlock_comp_some hf (fun i => ⟨(i : ℕ) + 1, by omega⟩)
  · exact hasBlock_get ⟨t + 1, by omega⟩

theorem hasBlock_precBVal {n : ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hg : HasBlock (n + 2) (fun v => Part.some (g v))) (m : Fin (n + 3)) :
    HasBlock (n + 3) (fun s => Part.some (precBVal g m s)) := by
  rcases m with ⟨(_ | _ | _ | t), hm⟩
  · exact hasBlock_get ⟨0, by omega⟩
  · exact hasBlock_comp_some hasBlock_succ (fun _ => ⟨1, by omega⟩)
  · exact hasBlock_comp_some hg (fun i => ⟨(i : ℕ) + 1, by omega⟩)
  · exact hasBlock_get ⟨t + 3, by omega⟩

theorem hasBlock_precXVal {n : ℕ} (m : Fin 1) :
    HasBlock (n + 2) (fun s => Part.some (precXVal (n := n) m s)) :=
  hasBlock_get ⟨1, by omega⟩

/-! ## The disciplines of `precProg` -/

structure PrecOK (lo hi pM pd Mt Md bd Mx xd : ℕ)
    (PL BL XL : List Stage) : Prop where
  base : dataBound ≤ lo
  entry : lo + 2 ≤ pM
  pchain : ChainOK lo hi pM PL pd
  pd_Mt : pd + 4 ≤ Mt
  Mt_Md : Mt + 1 ≤ Md
  bchain : ChainOK lo hi Md BL bd
  bd_Mx : bd + 4 ≤ Mx
  xchain : ChainOK lo hi Mx XL xd
  xd_hi : xd + 4 ≤ hi

namespace PrecOK

variable {lo hi pM pd Mt Md bd Mx xd : ℕ} {PL BL XL : List Stage}

theorem pM_pd (h : PrecOK lo hi pM pd Mt Md bd Mx xd PL BL XL) : pM ≤ pd :=
  h.pchain.le

theorem Md_bd (h : PrecOK lo hi pM pd Mt Md bd Mx xd PL BL XL) : Md ≤ bd :=
  h.bchain.le

theorem Mx_xd (h : PrecOK lo hi pM pd Mt Md bd Mx xd PL BL XL) : Mx ≤ xd :=
  h.xchain.le

end PrecOK

theorem lettersIn_precProg {lo hi pM pd Mt Md bd Mx xd : ℕ}
    {PL BL XL : List Stage} (h : PrecOK lo hi pM pd Mt Md bd Mx xd PL BL XL) :
    LettersIn lo hi (precProg lo pM pd Mt Md bd Mx xd PL BL XL) := by
  have hd : dataBound ≤ lo := h.base
  have h1 := h.entry
  have h2 := h.pM_pd
  have h3 := h.pd_Mt
  have h4 := h.Mt_Md
  have h5 := h.Md_bd
  have h6 := h.bd_Mx
  have h7 := h.Mx_xd
  have h8 := h.xd_hi
  have hdb3 : dataBound = 3 := rfl
  have hbn2 : bnd = 2 := rfl
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  refine lettersIn_cons ⟨?_, ?_⟩
    (lettersIn_append (lettersIn_stagesProg hd h.pchain)
      (lettersIn_append
        (lettersIn_dropProg hd (by omega) (by omega)
          (Or.inr ⟨by omega, by omega⟩))
        (lettersIn_cons ⟨?_, ?_⟩
          (lettersIn_append (lettersIn_stagesProg hd h.bchain)
            (lettersIn_append
              (lettersIn_dropProg hd (by omega) (by omega)
                (Or.inr ⟨by omega, by omega⟩))
              (lettersIn_cons ⟨?_, ?_⟩
                (lettersIn_append (lettersIn_stagesProg hd h.xchain)
                  (lettersIn_dropProg hd (by omega) (by omega)
                    (Or.inr ⟨by omega, by omega⟩)))))))))
  · show ∀ x ∈ [lo], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Or.inr ⟨le_refl _, by omega⟩
  · show ∀ x ∈ [pM, bnd], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · show ∀ x ∈ [Mt, stick], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · show ∀ x ∈ [Md, bnd], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · show ∀ x ∈ [Mt, sep], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  · show ∀ x ∈ [Mx, bnd], x < dataBound ∨ (lo ≤ x ∧ x < hi)
    intro x hx
    rcases mem_pair hx with rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)

theorem soloProg_precProg {lo hi pM pd Mt Md bd Mx xd : ℕ}
    {PL BL XL : List Stage} (h : PrecOK lo hi pM pd Mt Md bd Mx xd PL BL XL) :
    SoloProg lo hi (precProg lo pM pd Mt Md bd Mx xd PL BL XL) := by
  have hd : dataBound ≤ lo := h.base
  have h1 := h.entry
  have h2 := h.pM_pd
  have h3 := h.pd_Mt
  have h4 := h.Mt_Md
  have h5 := h.Md_bd
  have h6 := h.bd_Mx
  have h7 := h.Mx_xd
  have h8 := h.xd_hi
  have hdb3 : dataBound = 3 := rfl
  have hbn2 : bnd = 2 := rfl
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  refine soloProg_cons ⟨?_, ?_⟩
    (soloProg_append (soloProg_stagesProg hd h.pchain)
      (soloProg_append (soloProg_dropProg hd (by omega) (by omega))
        (soloProg_cons ⟨?_, ?_⟩
          (soloProg_append (soloProg_stagesProg hd h.bchain)
            (soloProg_append (soloProg_dropProg hd (by omega) (by omega))
              (soloProg_cons ⟨?_, ?_⟩
                (soloProg_append (soloProg_stagesProg hd h.xchain)
                  (soloProg_dropProg hd (by omega) (by omega)))))))))
  · show (ctrlOf lo hi [lo]).length = 1
    rw [ctrlOf_singleton_mem ⟨le_refl _, by omega⟩]
    rfl
  · show (ctrlOf lo hi [pM, bnd]).length ≤ 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ (by omega)]
    simp
  · show (ctrlOf lo hi [Mt, stick]).length = 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ (by omega)]
    rfl
  · show (ctrlOf lo hi [Md, bnd]).length ≤ 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ (by omega)]
    simp
  · show (ctrlOf lo hi [Mt, sep]).length = 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ (by omega)]
    rfl
  · show (ctrlOf lo hi [Mx, bnd]).length ≤ 1
    rw [ctrlOf_pair_left ⟨by omega, by omega⟩ (by omega)]
    simp

theorem doneFree_precProg {lo hi pM pd Mt Md bd Mx xd : ℕ}
    {PL BL XL : List Stage} (h : PrecOK lo hi pM pd Mt Md bd Mx xd PL BL XL) :
    DoneFree (lo + 1) (precProg lo pM pd Mt Md bd Mx xd PL BL XL) := by
  have hd : dataBound ≤ lo := h.base
  have h1 := h.entry
  have h2 := h.pM_pd
  have h3 := h.pd_Mt
  have h4 := h.Mt_Md
  have h5 := h.Md_bd
  have h6 := h.bd_Mx
  have h7 := h.Mx_xd
  have h8 := h.xd_hi
  have hdb3 : dataBound = 3 := rfl
  have hbn2 : bnd = 2 := rfl
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  refine doneFree_cons ?_
    (doneFree_append (doneFree_stagesProg hd h.pchain)
      (doneFree_append (doneFree_dropProg (by omega) (Or.inl (by omega)))
        (doneFree_cons ?_
          (doneFree_append (doneFree_stagesProg hd h.bchain)
            (doneFree_append (doneFree_dropProg (by omega) (Or.inl (by omega)))
              (doneFree_cons ?_
                (doneFree_append (doneFree_stagesProg hd h.xchain)
                  (doneFree_dropProg (by omega) (Or.inl (by omega))))))))))
  · show lo + 1 ∉ [lo]
    intro hx
    have := List.mem_singleton.mp hx
    omega
  · show lo + 1 ∉ [Mt, stick]
    intro hx
    rcases mem_pair hx with h' | h' <;> omega
  · show lo + 1 ∉ [Mt, sep]
    intro hx
    rcases mem_pair hx with h' | h' <;> omega

theorem nonTerminal_precProg {lo hi pM pd Mt Md bd Mx xd : ℕ}
    {PL BL XL : List Stage} (h : PrecOK lo hi pM pd Mt Md bd Mx xd PL BL XL) :
    NonTerminal (precProg lo pM pd Mt Md bd Mx xd PL BL XL) :=
  nonTerminal_cons rfl
    (nonTerminal_append (nonTerminal_stagesProg h.pchain)
      (nonTerminal_append (nonTerminal_dropProg _ _)
        (nonTerminal_cons rfl
          (nonTerminal_append (nonTerminal_stagesProg h.bchain)
            (nonTerminal_append (nonTerminal_dropProg _ _)
              (nonTerminal_cons rfl
                (nonTerminal_append (nonTerminal_stagesProg h.xchain)
                  (nonTerminal_dropProg _ _))))))))

/-! ## The `prec` case -/

theorem hasBlock_prec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : HasBlock n fun v => Part.some (f v))
    (hg : HasBlock (n + 2) fun v => Part.some (g v)) :
    HasBlock (n + 1) fun v : List.Vector ℕ (n + 1) =>
      Part.some (v.head.rec (f v.tail)
        fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) := by
  obtain ⟨PL, pd, hpd5, hPBC⟩ := exists_blockChain 3
    ((List.ofFn (precPF f)).reverse)
    (fun gg hgg => by
      rw [List.mem_reverse] at hgg
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hgg
      exact hasBlock_precPVal hf m)
    5 (by omega)
  obtain ⟨BL, bd, hbdMd, hBBC⟩ := exists_blockChain 3
    ((List.ofFn (precBF g)).reverse)
    (fun gg hgg => by
      rw [List.mem_reverse] at hgg
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hgg
      exact hasBlock_precBVal hg m)
    (pd + 5) (by omega)
  obtain ⟨XL, xd, hxdMx, hXBC⟩ := exists_blockChain 3
    ((List.ofFn (precXF (n := n))).reverse)
    (fun gg hgg => by
      rw [List.mem_reverse] at hgg
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hgg
      exact hasBlock_precXVal m)
    (bd + 4) (by omega)
  have hPB := hPBC (xd + 4) (by omega)
  have hBB := hBBC (xd + 4) (by omega)
  have hXB := hXBC (xd + 4) (by omega)
  have hOK : PrecOK 3 (xd + 4) 5 pd (pd + 4) (pd + 5) bd (bd + 4) xd
      PL BL XL :=
    ⟨by decide, by decide, hPB.toChainOK, le_refl _, le_refl _,
     hBB.toChainOK, le_refl _, hXB.toChainOK, le_refl _⟩
  refine ⟨precProg 3 5 pd (pd + 4) (pd + 5) bd (bd + 4) xd PL BL XL,
    3, xd + 4, ?_⟩
  refine { base := by decide, width := by omega,
           letters := lettersIn_precProg hOK,
           solo := soloProg_precProg hOK,
           doneFree := doneFree_precProg hOK,
           nonTerminal := nonTerminal_precProg hOK,
           val := ?_, dom := ?_ }
  · -- the `val` clause
    intro v suffix hsuf y hy
    rw [Part.mem_some_iff] at hy
    subst hy
    obtain ⟨ls, hl⟩ := v
    rcases ls with _ | ⟨x, wl⟩
    · exact absurd hl (by simp)
    have hwl : wl.length = n := by simpa using hl
    -- the prologue values: (x :: wl) ↦ (x :: 0 :: f wl :: wl)
    have hps : ∀ s : List.Vector ℕ (n + 1), s.toList = x :: wl →
        ∃ ys : List ℕ,
        List.Forall₂ (fun y gg => y ∈ gg s) ys
          ((List.ofFn (precPF f)).reverse) ∧
        ys.reverse = x :: 0 :: f ⟨wl, hwl⟩ :: wl := by
      intro s hs
      obtain ⟨ss, hsl⟩ := s
      have hss : ss = x :: wl := hs
      subst hss
      refine ⟨(x :: 0 :: f ⟨wl, hwl⟩ :: wl).reverse, ?_,
        by rw [List.reverse_reverse]⟩
      rw [List.forall₂_reverse_iff]
      have hv : List.Vector.ofFn (fun i : Fin n =>
          List.Vector.get (⟨x :: wl, hsl⟩ : List.Vector ℕ (n + 1))
            ⟨(i : ℕ) + 1, by omega⟩) = ⟨wl, hwl⟩ :=
        List.Vector.ext fun i => by rw [List.Vector.get_ofFn]; rfl
      have hmem : (⟨x :: 0 :: f ⟨wl, hwl⟩ :: wl, by simp [hwl]⟩ :
          List.Vector ℕ (n + 3)) ∈
          List.Vector.mOfFn (fun m =>
            precPF f m (⟨x :: wl, hsl⟩ : List.Vector ℕ (n + 1))) := by
        simp only [precPF, Vector.mOfFn_part_some]
        refine Part.mem_some_iff.mpr (Eq.symm (List.Vector.ext fun m => ?_))
        rw [List.Vector.get_ofFn]
        rcases m with ⟨(_ | _ | _ | t), hm⟩
        · rfl
        · rfl
        · exact congrArg f hv
        · rfl
      exact forall₂_of_mem_mOfFn hmem
    -- the body values: (j :: k :: IH :: wl) ↦ (j :: k+1 :: g … :: wl)
    have hys : ∀ j k IH : ℕ, ∀ s : List.Vector ℕ (n + 3),
        s.toList = j :: k :: IH :: wl → ∃ ys : List ℕ,
        List.Forall₂ (fun y gg => y ∈ gg s) ys
          ((List.ofFn (precBF g)).reverse) ∧
        ys.reverse = j :: (k + 1) ::
          (fun k IH => g ⟨k :: IH :: wl, by simp [hwl]⟩) k IH :: wl := by
      intro j k IH s hs
      obtain ⟨ss, hsl⟩ := s
      have hss : ss = j :: k :: IH :: wl := hs
      subst hss
      refine ⟨(j :: (k + 1) ::
        g ⟨k :: IH :: wl, by simp [hwl]⟩ :: wl).reverse, ?_,
        by rw [List.reverse_reverse]⟩
      rw [List.forall₂_reverse_iff]
      have hv : List.Vector.ofFn (fun i : Fin (n + 2) =>
          List.Vector.get (⟨j :: k :: IH :: wl, hsl⟩ :
            List.Vector ℕ (n + 3)) ⟨(i : ℕ) + 1, by omega⟩) =
          ⟨k :: IH :: wl, by simp [hwl]⟩ :=
        List.Vector.ext fun i => by rw [List.Vector.get_ofFn]; rfl
      have hmem : (⟨j :: (k + 1) ::
          g ⟨k :: IH :: wl, by simp [hwl]⟩ :: wl, by simp [hwl]⟩ :
          List.Vector ℕ (n + 3)) ∈
          List.Vector.mOfFn (fun m =>
            precBF g m (⟨j :: k :: IH :: wl, hsl⟩ : List.Vector ℕ (n + 3))) := by
        simp only [precBF, Vector.mOfFn_part_some]
        refine Part.mem_some_iff.mpr (Eq.symm (List.Vector.ext fun m => ?_))
        rw [List.Vector.get_ofFn]
        rcases m with ⟨(_ | _ | _ | t), hm⟩
        · rfl
        · rfl
        · exact congrArg g hv
        · rfl
      exact forall₂_of_mem_mOfFn hmem
    -- the exit values: (k :: IH :: wl) ↦ IH
    have hxs : ∀ k IH : ℕ, ∀ s : List.Vector ℕ (n + 2),
        s.toList = k :: IH :: wl → ∃ ys : List ℕ,
        List.Forall₂ (fun y gg => y ∈ gg s) ys
          ((List.ofFn (precXF (n := n))).reverse) ∧
        ys.reverse = [IH] := by
      intro k IH s hs
      obtain ⟨ss, hsl⟩ := s
      have hss : ss = k :: IH :: wl := hs
      subst hss
      exact ⟨[IH], List.Forall₂.cons (Part.mem_some_iff.mpr rfl)
        List.Forall₂.nil, rfl⟩
    have hpro := prec_prologue (Mt := pd + 4) (Md := pd + 5) (bd := bd)
      (Mx := bd + 4) (xd := xd) (BL := BL) (XL := XL)
      (show (x :: wl).length = n + 1 by simp [hwl]) (by decide)
      (by decide) hPB (le_refl _) (by omega) hps hsuf
    have hloop := prec_loop hwl (by decide) (by decide) hPB.toChainOK
      (le_refl _) (le_refl _) hBB (le_refl _) hXB (le_refl _)
      hys hxs hsuf x 0 (f ⟨wl, hwl⟩)
    have hbr := loopVal_eq (fun k IH => g ⟨k :: IH :: wl, by simp [hwl]⟩)
      (f ⟨wl, hwl⟩) x 0
    rw [Nat.zero_add] at hbr
    show Reaches _ (cword 3 (x :: wl) suffix)
      (cword 4 [Nat.rec (f ⟨wl, hwl⟩)
        (fun y ih => g ⟨y :: ih :: wl, by simp [hwl]⟩) x] suffix)
    rw [← hbr]
    exact hpro.trans hloop
  · -- the `dom` clause: the compiled function is total
    intro v suffix hsuf w hw hna
    trivial

/-- **Every primitive recursive function has a block.**  The `Nat.Primrec'`
sub-induction of the eventual `Nat.Partrec'` compiler: `zero` is the
arity-`n` constant composite, `succ` and `get` are the `Models/DetlovsLeaves.lean` leaves,
`comp` is the `hasBlock_comp` composite pushed through the `mOfFn`-of-`some` collapse to
Mathlib's total `ofFn` form, and `prec` is the loop.  Every branch closes
with a bare `exact` against the constructor's own statement. -/
theorem hasBlock_prim : ∀ {n : ℕ} {f : List.Vector ℕ n → ℕ},
    Nat.Primrec' f → HasBlock n (fun v => Part.some (f v)) := by
  intro n f h
  induction h with
  | zero => exact hasBlock_zeroConst
  | succ => exact hasBlock_succ
  | get i => exact hasBlock_get i
  | comp g _ _ ihf ihg =>
    have h2 := hasBlock_comp ihf ihg
    refine h2.of_eq fun v => ?_
    simp only [Vector.mOfFn_part_some, Part.bind_eq_bind, Part.bind_some]
  | prec _ _ ihf ihg => exact hasBlock_prec ihf ihg

end Detlovs
end ComputabilityEquivalence
