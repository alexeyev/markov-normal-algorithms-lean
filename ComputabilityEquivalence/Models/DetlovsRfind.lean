import ComputabilityEquivalence.Models.DetlovsPrec

-- Same rationale as `DetlovsComp.lean`: with auto-bound implicits on, a
-- mistyped loop marker quietly becomes a fresh variable and the induction
-- stops saying anything.  Off, it is a hard error.
set_option autoImplicit false
set_option maxRecDepth 10000

/-!
# Detlovs compiler: the `rfind` loop runs

The rfind program is **`precProg`'s shape with different chains**, over the state

```
    state = t :: k :: w      (t = the test value f (k ::ᵥ w), at the head)
```

so `decRule`/`popRule`/`precProg` and all four of its disciplines are
reused verbatim.  This file proves the three run lemmas that differ from
`prec`:

* `rfind_iter` — one iteration, **split as first step plus rest**: the dec
  rule garbage-decrements the spent test while opening the accumulator,
  the body chain recomputes `(T (k+1) :: k+1 :: w)` and the back drop
  re-enters the loop.  The split shape is what both directions consume.
* `rfind_loop_val` — the convergent loop, by induction on the distance
  `c` to the least zero: while `T k ≠ 0` the head is a successor and the
  dec rule fires; at `T (k + c) = 0` the pop rule fires and the exit
  chain extracts `k + c`.
* `rfind_no_stuck` — the divergent half, **forwards**, by descent on
  `ReachesN`: if every test value is nonzero, then from any word that
  still has a loop word ahead of it, a stuck word is unreachable — a
  stuck word reaches only itself, but the dec rule *applies* at every
  loop word.  Each machine step either walks one step towards the loop
  word ahead (run linearity) or is the dec step itself, which puts the
  next loop word ahead; either way the counted distance to the stuck
  word drops by one, and at distance zero the contradiction is direct.
  The callee `f` is never opened.
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-! ## One rfind iteration -/

theorem rfind_iter {lo hi pM pd Mt Md bd Mx xd n : ℕ}
    {PL BL XL : List Stage}
    {gsB : List (List.Vector ℕ (n + 2) →. ℕ)}
    {w : List ℕ} (hw : w.length = n) {T : ℕ → ℕ}
    (hd : dataBound ≤ lo) (hpM : lo + 2 ≤ pM)
    (hPC : ChainOK lo hi pM PL pd) (hMt : pd + 4 ≤ Mt) (hMd : Mt + 1 ≤ Md)
    (hBC : BlockChain lo hi (n + 2) Md BL gsB bd) (hMx : bd + 4 ≤ Mx)
    (hXC : ChainOK lo hi Mx XL xd) (hxd : xd + 4 ≤ hi)
    (hys : ∀ t k : ℕ, ∀ s : List.Vector ℕ (n + 2),
      s.toList = t :: k :: w → ∃ ys : List ℕ,
      List.Forall₂ (fun y gg => y ∈ gg s) ys gsB ∧
      ys.reverse = T (k + 1) :: (k + 1) :: w)
    {U : Word ℕ} (hU : FrameOK lo hi U) (m k : ℕ) :
    step (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
      (cword Mt ((m + 1) :: k :: w) U) =
      .next (cword Md [] (encList stick sep (m :: k :: w) ++ bnd :: U)) ∧
    Reaches (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
      (cword Md [] (encList stick sep (m :: k :: w) ++ bnd :: U))
      (cword Mt (T (k + 1) :: (k + 1) :: w) U) := by
  have hpd : pM ≤ pd := hPC.le
  have hbd : Md ≤ bd := hBC.toChainOK.le
  have hxd' : Mx ≤ xd := hXC.le
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hstL : stick < lo := by omega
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
  have hMpre : LhsMarkedIn lo hi lo Mt
      (openRule lo pM :: stagesProg PL ++ dropProg pd Mt) :=
    lhsMarkedIn_append
      (lhsMarkedIn_append (lhsMarkedIn_mono hMopen (le_refl _) (by omega))
        (lhsMarkedIn_mono hMPL (by omega) (by omega)))
      (lhsMarkedIn_mono hMdropP (by omega) (by omega))
  have hFst : FrameOK lo hi
      (encList stick sep (m :: k :: w) ++ bnd :: U) :=
    frameOK_encList hd (m :: k :: w) hU
  have hIst : Inert lo hi (encList stick sep (m :: k :: w) ++ bnd :: U) :=
    inert_of_frameOK hFst
  have hctrl : ctrlOf lo hi (cword Mt ((m + 1) :: k :: w) U) = [Mt] := by
    show ctrlOf lo hi ([] ++ Mt :: (stick ::
      (encList stick sep (m :: k :: w) ++ bnd :: U))) = [Mt]
    exact ctrlOf_marker inert_nil
      (inert_cons (Or.inl hstL) hIst) (by omega) (by omega)
  have hQdec : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
      (openRule lo pM :: stagesProg PL ++ dropProg pd Mt) ++
        [decRule Mt Md] ++
        (stagesProg BL ++ (dropProg bd Mt ++ (popRule Mt Mx ::
          (stagesProg XL ++ dropProg xd (lo + 1))))) := by
    simp [precProg]
  have hrwdec : rewriteFirst? (decRule Mt Md).lhs (decRule Mt Md).rhs
      (cword Mt ((m + 1) :: k :: w) U) =
      some (cword Md []
        (encList stick sep (m :: k :: w) ++ bnd :: U)) := by
    show rewriteFirst? [Mt, stick] [Md, bnd] ([] ++ Mt :: stick ::
      (encList stick sep (m :: k :: w) ++ bnd :: U)) = _
    rw [rewriteFirst?_pair_hit _ List.not_mem_nil
      (not_mem_of_inert hIst (by omega) (by omega)) (by omega)]
    rfl
  refine ⟨step_seam hQdec rfl
    (not_applies_of_pinnedAway
      (pinnedAway_of_lhsMarkedIn hMpre (by omega)) hctrl) hrwdec, ?_⟩
  -- the body chain and the back drop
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
  obtain ⟨ysB, hysB, hrevB⟩ := hys m k
    ⟨m :: k :: w, by simp [hw]⟩ rfl
  have hchainB := chain_reaches hQb hd hBC hMpreb []
    ⟨m :: k :: w, by simp [hw]⟩ hU hysB
  rw [List.append_nil, hrevB] at hchainB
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
    (T (k + 1) :: (k + 1) :: w) (m :: k :: w)
    (inert_of_frameOK hU)
  exact hchainB.trans hdropB

/-! ## The convergent loop -/

theorem rfind_loop_val {lo hi pM pd Mt Md bd Mx xd n : ℕ}
    {PL BL XL : List Stage}
    {gsB : List (List.Vector ℕ (n + 2) →. ℕ)}
    {gsX : List (List.Vector ℕ (n + 1) →. ℕ)}
    {w : List ℕ} (hw : w.length = n) {T : ℕ → ℕ}
    (hd : dataBound ≤ lo) (hpM : lo + 2 ≤ pM)
    (hPC : ChainOK lo hi pM PL pd) (hMt : pd + 4 ≤ Mt) (hMd : Mt + 1 ≤ Md)
    (hBC : BlockChain lo hi (n + 2) Md BL gsB bd) (hMx : bd + 4 ≤ Mx)
    (hXC : BlockChain lo hi (n + 1) Mx XL gsX xd) (hxd : xd + 4 ≤ hi)
    (hys : ∀ t k : ℕ, ∀ s : List.Vector ℕ (n + 2),
      s.toList = t :: k :: w → ∃ ys : List ℕ,
      List.Forall₂ (fun y gg => y ∈ gg s) ys gsB ∧
      ys.reverse = T (k + 1) :: (k + 1) :: w)
    (hxs : ∀ k : ℕ, ∀ s : List.Vector ℕ (n + 1),
      s.toList = k :: w → ∃ ys : List ℕ,
      List.Forall₂ (fun y gg => y ∈ gg s) ys gsX ∧
      ys.reverse = [k])
    {U : Word ℕ} (hU : FrameOK lo hi U) :
    ∀ c k : ℕ, T (k + c) = 0 → (∀ j, k ≤ j → j < k + c → T j ≠ 0) →
      Reaches (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
        (cword Mt (T k :: k :: w) U)
        (cword (lo + 1) [k + c] U) := by
  have hpd : pM ≤ pd := hPC.le
  have hbd : Md ≤ bd := hBC.toChainOK.le
  have hxd' : Mx ≤ xd := hXC.toChainOK.le
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hspL : sep < lo := by omega
  have hbnL : bnd < lo := by omega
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
  have hMpre : LhsMarkedIn lo hi lo Mt
      (openRule lo pM :: stagesProg PL ++ dropProg pd Mt) :=
    lhsMarkedIn_append
      (lhsMarkedIn_append (lhsMarkedIn_mono hMopen (le_refl _) (by omega))
        (lhsMarkedIn_mono hMPL (by omega) (by omega)))
      (lhsMarkedIn_mono hMdropP (by omega) (by omega))
  intro c
  induction c with
  | zero =>
    intro k hz _
    -- T k = 0: the pop seam, the exit chain, the final drop
    have hz' : T k = 0 := by simpa using hz
    rw [hz']
    have hFst : FrameOK lo hi (encList stick sep (k :: w) ++ bnd :: U) :=
      frameOK_encList hd (k :: w) hU
    have hIst : Inert lo hi (encList stick sep (k :: w) ++ bnd :: U) :=
      inert_of_frameOK hFst
    have hctrl : ctrlOf lo hi (cword Mt (0 :: k :: w) U) = [Mt] := by
      show ctrlOf lo hi ([] ++ Mt :: (sep ::
        (encList stick sep (k :: w) ++ bnd :: U))) = [Mt]
      exact ctrlOf_marker inert_nil
        (inert_cons (Or.inl hspL) hIst) (by omega) (by omega)
    have hQpop : precProg lo pM pd Mt Md bd Mx xd PL BL XL =
        ((openRule lo pM :: stagesProg PL ++ dropProg pd Mt) ++
          (decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt))) ++
          [popRule Mt Mx] ++ (stagesProg XL ++ dropProg xd (lo + 1)) := by
      simp [precProg]
    have hmissdec : rewriteFirst? (decRule Mt Md).lhs (decRule Mt Md).rhs
        (cword Mt (0 :: k :: w) U) = none := by
      show rewriteFirst? [Mt, stick] [Md, bnd] ([] ++ Mt :: sep ::
        (encList stick sep (k :: w) ++ bnd :: U)) = none
      exact rewriteFirst?_pair_miss _ List.not_mem_nil
        (not_mem_of_inert hIst (by omega) (by omega)) (by omega) (by omega)
    have hnapre : ¬ Applies
        ((openRule lo pM :: stagesProg PL ++ dropProg pd Mt) ++
          (decRule Mt Md :: (stagesProg BL ++ dropProg bd Mt)))
        (cword Mt (0 :: k :: w) U) := by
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
        (cword Mt (0 :: k :: w) U) =
        some (cword Mx [] (encList stick sep (k :: w) ++ bnd :: U)) := by
      show rewriteFirst? [Mt, sep] [Mx, bnd] ([] ++ Mt :: sep ::
        (encList stick sep (k :: w) ++ bnd :: U)) = _
      rw [rewriteFirst?_pair_hit _ List.not_mem_nil
        (not_mem_of_inert hIst (by omega) (by omega)) (by omega)]
      rfl
    have hstep0 : step (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
        (cword Mt (0 :: k :: w) U)
        = .next (cword Mx [] (encList stick sep (k :: w) ++ bnd :: U)) :=
      step_seam hQpop rfl hnapre hrwpop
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
    obtain ⟨ysX, hysX, hrevX⟩ := hxs k ⟨k :: w, by simp [hw]⟩ rfl
    have hchainX := chain_reaches hQx hd hXC hMprex []
      ⟨k :: w, by simp [hw]⟩ hU hysX
    rw [List.append_nil, hrevX] at hchainX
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
      [k] (k :: w) (inert_of_frameOK hU)
    exact (Reaches.single hstep0).trans (hchainX.trans hdropX)
  | succ c ih =>
    intro k hz hnz
    have hnzk : T k ≠ 0 := hnz k (le_refl _) (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnzk
    rw [hm]
    obtain ⟨hstep, hrest⟩ := rfind_iter hw hd hpM hPC hMt hMd hBC hMx
      hXC.toChainOK hxd hys hU m k
    have hz' : T (k + 1 + c) = 0 := by
      rw [show k + 1 + c = k + (c + 1) from by omega]; exact hz
    have hnz' : ∀ j, k + 1 ≤ j → j < k + 1 + c → T j ≠ 0 := by
      intro j h1 h2
      exact hnz j (by omega) (by omega)
    have hrec := ih (k + 1) hz' hnz'
    have : Reaches (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
        (cword Mt ((m + 1) :: k :: w) U) (cword (lo + 1) [k + 1 + c] U) :=
      (Reaches.single hstep).trans (hrest.trans hrec)
    rw [show k + (c + 1) = k + 1 + c from by omega]
    exact this

/-! ## The divergence descent -/

theorem rfind_no_stuck {lo hi pM pd Mt Md bd Mx xd n : ℕ}
    {PL BL XL : List Stage}
    {gsB : List (List.Vector ℕ (n + 2) →. ℕ)}
    {w : List ℕ} (hw : w.length = n) {T : ℕ → ℕ}
    (hd : dataBound ≤ lo) (hpM : lo + 2 ≤ pM)
    (hPC : ChainOK lo hi pM PL pd) (hMt : pd + 4 ≤ Mt) (hMd : Mt + 1 ≤ Md)
    (hBC : BlockChain lo hi (n + 2) Md BL gsB bd) (hMx : bd + 4 ≤ Mx)
    (hXC : ChainOK lo hi Mx XL xd) (hxd : xd + 4 ≤ hi)
    (hys : ∀ t k : ℕ, ∀ s : List.Vector ℕ (n + 2),
      s.toList = t :: k :: w → ∃ ys : List ℕ,
      List.Forall₂ (fun y gg => y ∈ gg s) ys gsB ∧
      ys.reverse = T (k + 1) :: (k + 1) :: w)
    {U : Word ℕ} (hU : FrameOK lo hi U)
    (hnz : ∀ k, T k ≠ 0) :
    ∀ N : ℕ, ∀ u v : Word ℕ,
      ReachesN (precProg lo pM pd Mt Md bd Mx xd PL BL XL) N u v →
      ¬ Applies (precProg lo pM pd Mt Md bd Mx xd PL BL XL) v →
      (∃ k, Reaches (precProg lo pM pd Mt Md bd Mx xd PL BL XL) u
        (cword Mt (T k :: k :: w) U)) → False := by
  have hpd : pM ≤ pd := hPC.le
  have hbd : Md ≤ bd := hBC.toChainOK.le
  have hxd' : Mx ≤ xd := hXC.le
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have happ : ∀ k, Applies (precProg lo pM pd Mt Md bd Mx xd PL BL XL)
      (cword Mt (T k :: k :: w) U) := by
    intro k
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hnz k)
    rw [hm]
    have hIst : Inert lo hi (encList stick sep (m :: k :: w) ++ bnd :: U) :=
      inert_of_frameOK (frameOK_encList hd (m :: k :: w) hU)
    refine ⟨decRule Mt Md, by simp [precProg, decRule],
      cword Md [] (encList stick sep (m :: k :: w) ++ bnd :: U), ?_⟩
    show rewriteFirst? [Mt, stick] [Md, bnd] ([] ++ Mt :: stick ::
      (encList stick sep (m :: k :: w) ++ bnd :: U)) = _
    rw [rewriteFirst?_pair_hit _ List.not_mem_nil
      (not_mem_of_inert hIst (by omega) (by omega)) (by omega)]
    rfl
  intro N
  induction N with
  | zero =>
    intro u v h hna hk
    cases h
    obtain ⟨k, hk⟩ := hk
    have := reaches_eq_of_not_applies hk hna
    exact hna (this ▸ happ k)
  | succ N ih =>
    intro u v h hna hk
    cases h with
    | succ hs h' =>
      obtain ⟨k, hk⟩ := hk
      cases hk with
      | refl =>
        obtain ⟨hstep, hrest⟩ := rfind_iter hw hd hpM hPC hMt hMd hBC hMx
          hXC hxd hys hU _ k
        rw [show T k = (T k - 1) + 1 from by
          have := hnz k; omega] at hs
        rw [hstep] at hs
        cases StepResult.next.inj hs
        exact ih _ v h' hna ⟨k + 1, hrest⟩
      | head hs2 hk' =>
        rw [hs] at hs2
        cases StepResult.next.inj hs2
        exact ih _ v h' hna ⟨k, hk'⟩

/-!
## The assembly, and the whole compiler

`hasBlock_comp_vals` generalizes the `mOfFn`-of-`some` collapse to
arbitrary total callees, which is what the test component
`f (k+1 ::ᵥ w)` needs (its first argument is `succ ∘ get 1`, not a
projection).  The families `rfPVal`/`rfBVal`/`rfXVal` spell the three
chains out; `hasBlock_rfind` allocates exactly as `hasBlock_prec` did and
discharges the two directions through `Nat.mem_rfind` (convergent — the
loop walks to the least zero) and `Nat.rfind_dom` (divergent — the
`ReachesN` descent).  `hasBlock_partrec'` closes the constructor
induction: `prim` is the `Nat.Primrec'` sub-induction, `comp` is `hasBlock_comp`'s
composite verbatim, `rfind` is this file.
-/

/-! ## The generalized composite normalizer -/

theorem hasBlock_comp_vals {m q : ℕ} {gf : List.Vector ℕ q → ℕ}
    {gs : Fin q → List.Vector ℕ m → ℕ}
    (hf : HasBlock q fun v => Part.some (gf v))
    (hgs : ∀ i, HasBlock m fun s => Part.some (gs i s)) :
    HasBlock m fun s => Part.some (gf (List.Vector.ofFn fun i => gs i s)) := by
  have h : HasBlock m fun v : List.Vector ℕ m =>
      (List.Vector.mOfFn fun i =>
        (fun s => Part.some (gs i s) : List.Vector ℕ m →. ℕ) v) >>=
        (fun v => Part.some (gf v)) :=
    hasBlock_comp hf (fun i => hgs i)
  refine h.of_eq fun v => ?_
  simp only [Vector.mOfFn_part_some, Part.bind_eq_bind, Part.bind_some]

/-! ## The rfind component families -/

def rfPArg {n : ℕ} : Fin (n + 1) → List.Vector ℕ n → ℕ := fun i =>
  match i with
  | ⟨0, _⟩ => fun _ => 0
  | ⟨t + 1, ht⟩ => fun s => s.get ⟨t, by omega⟩

def rfPVal {n : ℕ} (f : List.Vector ℕ (n + 1) → ℕ) :
    Fin (n + 2) → List.Vector ℕ n → ℕ := fun m =>
  match m with
  | ⟨0, _⟩ => fun s => f (List.Vector.ofFn fun i => rfPArg i s)
  | ⟨1, _⟩ => fun _ => 0
  | ⟨t + 2, ht⟩ => fun s => s.get ⟨t, by omega⟩

def rfBArg {n : ℕ} : Fin (n + 1) → List.Vector ℕ (n + 2) → ℕ := fun i =>
  match i with
  | ⟨0, _⟩ => fun s => s.get ⟨1, by omega⟩ + 1
  | ⟨t + 1, ht⟩ => fun s => s.get ⟨t + 2, by omega⟩

def rfBVal {n : ℕ} (f : List.Vector ℕ (n + 1) → ℕ) :
    Fin (n + 2) → List.Vector ℕ (n + 2) → ℕ := fun m =>
  match m with
  | ⟨0, _⟩ => fun s => f (List.Vector.ofFn fun i => rfBArg i s)
  | ⟨1, _⟩ => fun s => s.get ⟨1, by omega⟩ + 1
  | ⟨t + 2, ht⟩ => fun s => s.get ⟨t + 2, by omega⟩

def rfXVal {n : ℕ} : Fin 1 → List.Vector ℕ (n + 1) → ℕ :=
  fun _ s => s.get ⟨0, by omega⟩

def rfPF {n : ℕ} (f : List.Vector ℕ (n + 1) → ℕ) :
    Fin (n + 2) → List.Vector ℕ n →. ℕ :=
  fun m s => Part.some (rfPVal f m s)

def rfBF {n : ℕ} (f : List.Vector ℕ (n + 1) → ℕ) :
    Fin (n + 2) → List.Vector ℕ (n + 2) →. ℕ :=
  fun m s => Part.some (rfBVal f m s)

def rfXF {n : ℕ} : Fin 1 → List.Vector ℕ (n + 1) →. ℕ :=
  fun m s => Part.some (rfXVal m s)

theorem hasBlock_rfPVal {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : HasBlock (n + 1) fun v => Part.some (f v)) (m : Fin (n + 2)) :
    HasBlock n (fun s => Part.some (rfPVal f m s)) := by
  rcases m with ⟨(_ | _ | t), hm⟩
  · refine hasBlock_comp_vals hf fun i => ?_
    rcases i with ⟨(_ | t), hi⟩
    · exact hasBlock_zeroConst
    · exact hasBlock_get ⟨t, by omega⟩
  · exact hasBlock_zeroConst
  · exact hasBlock_get ⟨t, by omega⟩

theorem hasBlock_rfBVal {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : HasBlock (n + 1) fun v => Part.some (f v)) (m : Fin (n + 2)) :
    HasBlock (n + 2) (fun s => Part.some (rfBVal f m s)) := by
  rcases m with ⟨(_ | _ | t), hm⟩
  · refine hasBlock_comp_vals hf fun i => ?_
    rcases i with ⟨(_ | t), hi⟩
    · exact hasBlock_comp_some hasBlock_succ (fun _ => ⟨1, by omega⟩)
    · exact hasBlock_get ⟨t + 2, by omega⟩
  · exact hasBlock_comp_some hasBlock_succ (fun _ => ⟨1, by omega⟩)
  · exact hasBlock_get ⟨t + 2, by omega⟩

theorem hasBlock_rfXVal {n : ℕ} (m : Fin 1) :
    HasBlock (n + 1) (fun s => Part.some (rfXVal (n := n) m s)) :=
  hasBlock_get ⟨0, by omega⟩

/-! ## The `rfind` case -/

theorem hasBlock_rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : HasBlock (n + 1) fun v => Part.some (f v)) :
    HasBlock n fun v : List.Vector ℕ n =>
      Nat.rfind fun k => Part.some (f (k ::ᵥ v) = 0) := by
  obtain ⟨PL, pd, hpd5, hPBC⟩ := exists_blockChain 3
    ((List.ofFn (rfPF f)).reverse)
    (fun gg hgg => by
      rw [List.mem_reverse] at hgg
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hgg
      exact hasBlock_rfPVal hf m)
    5 (by omega)
  obtain ⟨BL, bd, hbdMd, hBBC⟩ := exists_blockChain 3
    ((List.ofFn (rfBF f)).reverse)
    (fun gg hgg => by
      rw [List.mem_reverse] at hgg
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hgg
      exact hasBlock_rfBVal hf m)
    (pd + 5) (by omega)
  obtain ⟨XL, xd, hxdMx, hXBC⟩ := exists_blockChain 3
    ((List.ofFn (rfXF (n := n))).reverse)
    (fun gg hgg => by
      rw [List.mem_reverse] at hgg
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hgg
      exact hasBlock_rfXVal m)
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
    obtain ⟨wl, hwl'⟩ := v
    have hwl : wl.length = n := hwl'
    rw [Nat.mem_rfind] at hy
    obtain ⟨hy0, hymin⟩ := hy
    rw [Part.mem_some_iff] at hy0
    have hT0 : f (y ::ᵥ ⟨wl, hwl⟩) = 0 := by
      have := of_decide_eq_true hy0.symm
      exact this
    have hTm : ∀ j, j < y → f (j ::ᵥ ⟨wl, hwl⟩) ≠ 0 := by
      intro j hj hj0
      have := hymin hj
      rw [Part.mem_some_iff] at this
      exact absurd (of_decide_eq_false this.symm) (not_not_intro hj0)
    -- the dischargers
    have hps : ∀ s : List.Vector ℕ n, s.toList = wl →
        ∃ ys : List ℕ,
        List.Forall₂ (fun y gg => y ∈ gg s) ys
          ((List.ofFn (rfPF f)).reverse) ∧
        ys.reverse = f ((0 : ℕ) ::ᵥ ⟨wl, hwl⟩) :: 0 :: wl := by
      intro s hs
      obtain ⟨ss, hsl⟩ := s
      have hss : ss = wl := hs
      subst hss
      refine ⟨(f ((0 : ℕ) ::ᵥ ⟨ss, hwl⟩) :: 0 :: ss).reverse, ?_,
        by rw [List.reverse_reverse]⟩
      rw [List.forall₂_reverse_iff]
      have hv : List.Vector.ofFn (fun i => rfPArg i
          (⟨ss, hsl⟩ : List.Vector ℕ n)) = (0 : ℕ) ::ᵥ ⟨ss, hwl⟩ :=
        List.Vector.ext fun i => by
          rw [List.Vector.get_ofFn]
          rcases i with ⟨(_ | t), hi⟩ <;> rfl
      have hmem : (⟨f ((0 : ℕ) ::ᵥ ⟨ss, hwl⟩) :: 0 :: ss, by simp [hwl]⟩ :
          List.Vector ℕ (n + 2)) ∈
          List.Vector.mOfFn (fun m =>
            rfPF f m (⟨ss, hsl⟩ : List.Vector ℕ n)) := by
        simp only [rfPF, Vector.mOfFn_part_some]
        refine Part.mem_some_iff.mpr (Eq.symm (List.Vector.ext fun m => ?_))
        rw [List.Vector.get_ofFn]
        rcases m with ⟨(_ | _ | t), hm⟩
        · exact congrArg f hv
        · rfl
        · rfl
      exact forall₂_of_mem_mOfFn hmem
    have hys : ∀ t k : ℕ, ∀ s : List.Vector ℕ (n + 2),
        s.toList = t :: k :: wl → ∃ ys : List ℕ,
        List.Forall₂ (fun y gg => y ∈ gg s) ys
          ((List.ofFn (rfBF f)).reverse) ∧
        ys.reverse = f ((k + 1) ::ᵥ ⟨wl, hwl⟩) :: (k + 1) :: wl := by
      intro t k s hs
      obtain ⟨ss, hsl⟩ := s
      have hss : ss = t :: k :: wl := hs
      subst hss
      refine ⟨(f ((k + 1) ::ᵥ ⟨wl, hwl⟩) :: (k + 1) :: wl).reverse, ?_,
        by rw [List.reverse_reverse]⟩
      rw [List.forall₂_reverse_iff]
      have hv : List.Vector.ofFn (fun i => rfBArg i
          (⟨t :: k :: wl, hsl⟩ : List.Vector ℕ (n + 2))) =
          (k + 1) ::ᵥ ⟨wl, hwl⟩ :=
        List.Vector.ext fun i => by
          rw [List.Vector.get_ofFn]
          rcases i with ⟨(_ | t'), hi⟩ <;> rfl
      have hmem : (⟨f ((k + 1) ::ᵥ ⟨wl, hwl⟩) :: (k + 1) :: wl,
          by simp [hwl]⟩ : List.Vector ℕ (n + 2)) ∈
          List.Vector.mOfFn (fun m =>
            rfBF f m (⟨t :: k :: wl, hsl⟩ : List.Vector ℕ (n + 2))) := by
        simp only [rfBF, Vector.mOfFn_part_some]
        refine Part.mem_some_iff.mpr (Eq.symm (List.Vector.ext fun m => ?_))
        rw [List.Vector.get_ofFn]
        rcases m with ⟨(_ | _ | t'), hm⟩
        · exact congrArg f hv
        · rfl
        · rfl
      exact forall₂_of_mem_mOfFn hmem
    have hxs : ∀ k : ℕ, ∀ s : List.Vector ℕ (n + 1),
        s.toList = k :: wl → ∃ ys : List ℕ,
        List.Forall₂ (fun y gg => y ∈ gg s) ys
          ((List.ofFn (rfXF (n := n))).reverse) ∧
        ys.reverse = [k] := by
      intro k s hs
      obtain ⟨ss, hsl⟩ := s
      have hss : ss = k :: wl := hs
      subst hss
      exact ⟨[k], List.Forall₂.cons (Part.mem_some_iff.mpr rfl)
        List.Forall₂.nil, rfl⟩
    have hpro := prec_prologue (Mt := pd + 4) (Md := pd + 5) (bd := bd)
      (Mx := bd + 4) (xd := xd) (BL := BL) (XL := XL)
      (show wl.length = n from hwl) (by decide)
      (by decide) hPB (le_refl _) (by omega) hps hsuf
    have hloop := rfind_loop_val (T := fun k => f (k ::ᵥ ⟨wl, hwl⟩)) hwl
      (by decide) (by decide) hPB.toChainOK (le_refl _) (le_refl _)
      hBB (le_refl _) hXB (le_refl _) hys hxs hsuf y 0
      (by simpa using hT0) (fun j _ hj => hTm j (by omega))
    have := hpro.trans hloop
    rw [Nat.zero_add] at this
    exact this
  · -- the `dom` clause
    intro v suffix hsuf w hw hnaw
    obtain ⟨wl, hwl'⟩ := v
    have hwl : wl.length = n := hwl'
    by_contra hnd
    have hnz : ∀ k, f (k ::ᵥ ⟨wl, hwl⟩) ≠ 0 := by
      intro k hk0
      refine hnd (Nat.rfind_dom.mpr ⟨k, ?_, fun {_} _ => trivial⟩)
      rw [Part.mem_some_iff]
      exact (decide_eq_true hk0).symm
    -- reach the first loop word, cut the stuck run there, descend
    have hps : ∀ s : List.Vector ℕ n, s.toList = wl →
        ∃ ys : List ℕ,
        List.Forall₂ (fun y gg => y ∈ gg s) ys
          ((List.ofFn (rfPF f)).reverse) ∧
        ys.reverse = f ((0 : ℕ) ::ᵥ ⟨wl, hwl⟩) :: 0 :: wl := by
      intro s hs
      obtain ⟨ss, hsl⟩ := s
      have hss : ss = wl := hs
      subst hss
      refine ⟨(f ((0 : ℕ) ::ᵥ ⟨ss, hwl⟩) :: 0 :: ss).reverse, ?_,
        by rw [List.reverse_reverse]⟩
      rw [List.forall₂_reverse_iff]
      have hv : List.Vector.ofFn (fun i => rfPArg i
          (⟨ss, hsl⟩ : List.Vector ℕ n)) = (0 : ℕ) ::ᵥ ⟨ss, hwl⟩ :=
        List.Vector.ext fun i => by
          rw [List.Vector.get_ofFn]
          rcases i with ⟨(_ | t), hi⟩ <;> rfl
      have hmem : (⟨f ((0 : ℕ) ::ᵥ ⟨ss, hwl⟩) :: 0 :: ss, by simp [hwl]⟩ :
          List.Vector ℕ (n + 2)) ∈
          List.Vector.mOfFn (fun m =>
            rfPF f m (⟨ss, hsl⟩ : List.Vector ℕ n)) := by
        simp only [rfPF, Vector.mOfFn_part_some]
        refine Part.mem_some_iff.mpr (Eq.symm (List.Vector.ext fun m => ?_))
        rw [List.Vector.get_ofFn]
        rcases m with ⟨(_ | _ | t), hm⟩
        · exact congrArg f hv
        · rfl
        · rfl
      exact forall₂_of_mem_mOfFn hmem
    have hys : ∀ t k : ℕ, ∀ s : List.Vector ℕ (n + 2),
        s.toList = t :: k :: wl → ∃ ys : List ℕ,
        List.Forall₂ (fun y gg => y ∈ gg s) ys
          ((List.ofFn (rfBF f)).reverse) ∧
        ys.reverse = f ((k + 1) ::ᵥ ⟨wl, hwl⟩) :: (k + 1) :: wl := by
      intro t k s hs
      obtain ⟨ss, hsl⟩ := s
      have hss : ss = t :: k :: wl := hs
      subst hss
      refine ⟨(f ((k + 1) ::ᵥ ⟨wl, hwl⟩) :: (k + 1) :: wl).reverse, ?_,
        by rw [List.reverse_reverse]⟩
      rw [List.forall₂_reverse_iff]
      have hv : List.Vector.ofFn (fun i => rfBArg i
          (⟨t :: k :: wl, hsl⟩ : List.Vector ℕ (n + 2))) =
          (k + 1) ::ᵥ ⟨wl, hwl⟩ :=
        List.Vector.ext fun i => by
          rw [List.Vector.get_ofFn]
          rcases i with ⟨(_ | t'), hi⟩ <;> rfl
      have hmem : (⟨f ((k + 1) ::ᵥ ⟨wl, hwl⟩) :: (k + 1) :: wl,
          by simp [hwl]⟩ : List.Vector ℕ (n + 2)) ∈
          List.Vector.mOfFn (fun m =>
            rfBF f m (⟨t :: k :: wl, hsl⟩ : List.Vector ℕ (n + 2))) := by
        simp only [rfBF, Vector.mOfFn_part_some]
        refine Part.mem_some_iff.mpr (Eq.symm (List.Vector.ext fun m => ?_))
        rw [List.Vector.get_ofFn]
        rcases m with ⟨(_ | _ | t'), hm⟩
        · exact congrArg f hv
        · rfl
        · rfl
      exact forall₂_of_mem_mOfFn hmem
    have hpro := prec_prologue (Mt := pd + 4) (Md := pd + 5) (bd := bd)
      (Mx := bd + 4) (xd := xd) (BL := BL) (XL := XL)
      (show wl.length = n from hwl) (by decide)
      (by decide) hPB (le_refl _) (by omega) hps hsuf
    have hw1 := reaches_to_stuck hpro hw hnaw
    obtain ⟨N, hN⟩ := ReachesN.ofReaches hw1
    exact rfind_no_stuck (T := fun k => f (k ::ᵥ ⟨wl, hwl⟩)) hwl
      (by decide) (by decide) hPB.toChainOK (le_refl _) (le_refl _)
      hBB (le_refl _) hXB.toChainOK (le_refl _) hys hsuf hnz
      N _ w hN hnaw ⟨0, Reaches.refl _⟩

/-! ## The whole compiler: every `Nat.Partrec'` function has a block -/

theorem hasBlock_partrec' : ∀ {n : ℕ} {f : List.Vector ℕ n →. ℕ},
    Nat.Partrec' f → HasBlock n f := by
  intro n f h
  induction h with
  | prim hp => exact hasBlock_prim hp
  | comp g _ _ ihf ihg => exact hasBlock_comp ihf ihg
  | rfind _ ih => exact hasBlock_rfind ih

end Detlovs
end ComputabilityEquivalence
