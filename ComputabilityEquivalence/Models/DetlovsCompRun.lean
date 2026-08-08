import ComputabilityEquivalence.Models.DetlovsComp

-- Same rationale as `DetlovsComp.lean`: with auto-bound implicits on, a
-- mistyped stage field in a `Reaches` statement quietly becomes a fresh
-- variable and the lemma stops saying anything.  Off, it is a hard error.
set_option autoImplicit false
set_option maxRecDepth 10000

/-!
# Detlovs compiler: one stage runs

`Models/DetlovsComp.lean` laid the composite out and proved its syntax; this file makes a single
stage *move*.  The one theorem that matters, `stage_reaches`, turns the
stage's entry word into its exit word,

```
cword b acc (enc v ++ bnd :: U)   ⟶*   cword m (y :: acc) (enc v ++ bnd :: U)
```

whenever `y ∈ g v` for the stage's callee — embedded in any composite
`Q = P ++ compStage s ++ S` whose prefix `P` is keyed strictly below the
stage (`LhsMarkedIn lo hi lo s.b P`, the same certificate every gadget run
lemma takes).  Nothing at all is asked of `S`: in the forward direction every
intermediate word has an applicable rule inside the stage itself, so the
first-applicable-rule search never reads past it.

The proof is the four moves of the stage docstring in `DetlovsComp.lean`,
each already a lemma:

1. **fetch** — `fetch_reaches_cword` (`Models/DetlovsWiden.lean`), landing on `cword a v.toList`
   with the old accumulator parked one region back;
2. **callee** — the block's own `val` clause, transported into the composite
   by `reaches_embed_nested` (`Models/DetlovsReflect.lean`): the prefix `P ++ fetchProg b a` is
   `KeyedOutside` the callee's interval, and the callee's word is `Confined`
   to it;
3. **relay** — a single `step_seam` on `⟨[a + 1], [j], false⟩`;
4. **join** — `join_reaches` (`Models/DetlovsReflect.lean`), merging `[y]` onto `acc` and exiting on
   `m`.  `[y] ++ acc` is definitionally `y :: acc`, which is where the
   accumulator's most-recent-first order comes from: the assembly (`Models/DetlovsCompAssemble.lean`) must lay the
   callees out so that the *last* one to run is the one whose result `f`
   expects at the head.

## The relay is where the block's `doneFree` earns its keep

`Models/DetlovsComp.lean` observed that a stage's *disciplines* need only three of the callee's
four syntactic fields.  The fourth, `DoneFree (a + 1)`, is consumed here and
nowhere else.  At the relay word the control letter is `a + 1` — *inside*
the callee's own interval `[a, c)` — so `LhsPinned`, which only locates some
control letter of each left side in `[a, c)`, cannot rule the callee out of
the first-applicable-rule search the way it rules out every gadget keyed in
a disjoint window.  What makes the callee dormant is that no left side
mentions `a + 1` itself: its rules all fire on the *entry* half of the
interval and `a + 1` is its done marker.  `pinnedAway_of_lhsPinned_doneFree`
packages exactly that step.

Hence also `StageCallee.of_block`: when the assembly builds stages from blocks,
the three-field `StageCallee` is read off the block for the syntax layer,
but `stage_reaches` itself takes the whole `Block` — the dynamics need `val`
and `doneFree` too.
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-- The three-field syntax certificate of `Models/DetlovsComp.lean`, read off a block that sits
exactly on the stage's callee interval `[s.a, s.c)`. -/
theorem StageCallee.of_block {n : ℕ} {g : List.Vector ℕ n →. ℕ} {s : Stage}
    (B : Block n g s.prog s.a s.c) : StageCallee s :=
  ⟨B.letters, B.solo, B.nonTerminal⟩

/-- **Pinned inside `[a, c)` and done-free at `d` is pinned away from `d`.**
The relay seam's dormancy fact: `LhsPinned` puts a control letter of every
left side in `[a, c) ⊆ [lo, hi)`, and `DoneFree d` says that letter cannot
be `d` — because `d` is not on the left side at all. -/
theorem pinnedAway_of_lhsPinned_doneFree {lo hi a c d : ℕ} {p : Program ℕ}
    (hpin : LhsPinned a c p) (hdf : DoneFree d p) (h1 : lo ≤ a) (h2 : c ≤ hi) :
    PinnedAway lo hi d p := by
  intro r hr
  obtain ⟨x, hx, hx1, hx2⟩ := hpin r hr
  exact ⟨x, hx, ⟨by omega, by omega⟩, fun he => hdf r hr (he ▸ hx)⟩

/-- **One stage runs.**  In any composite `Q = P ++ compStage s ++ S` whose
prefix is keyed below the stage, the stage carries `cword s.b` with
accumulator `acc` to `cword s.m` with accumulator `y :: acc`, for any value
`y ∈ g v` of the callee's function — fetch, callee, relay, join.  The suffix
`S` is unconstrained. -/
theorem stage_reaches {Q P S : Program ℕ} {lo hi : ℕ} {s : Stage}
    {n : ℕ} {g : List.Vector ℕ n →. ℕ}
    (hQ : Q = P ++ compStage s ++ S) (hd : dataBound ≤ lo)
    (hs : StageOK lo hi s) (B : Block n g s.prog s.a s.c)
    (hP : LhsMarkedIn lo hi lo s.b P)
    (acc : List ℕ) (v : List.Vector ℕ n) {U : Word ℕ} (hU : FrameOK lo hi U)
    {y : ℕ} (hy : y ∈ g v) :
    Reaches Q (cword s.b acc (encList stick sep v.toList ++ bnd :: U))
      (cword s.m (y :: acc) (encList stick sep v.toList ++ bnd :: U)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hstL : stick < lo := by omega
  have hspL : sep < lo := by omega
  have hbnL : bnd < lo := by omega
  -- the two frames: the caller's tail with the tuple parked in front, and
  -- the callee's own frame with the accumulator parked in front of that.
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
  -- move 1: the fetch gadget
  have hQf : Q = P ++ fetchProg s.b s.a ++
      ((s.prog ++ (relayRule (s.a + 1) s.j :: joinProg s.j s.m)) ++ S) := by
    rw [hQ, compStage]; simp
  have hfetch : Reaches Q
      (cword s.b acc (encList stick sep v.toList ++ bnd :: U))
      (cword s.a v.toList (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) :=
    fetch_reaches_cword hQf hd (by omega) (by omega) hP acc v.toList hU
  -- move 2: the callee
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
  have hcallee : Reaches Q
      (cword s.a v.toList (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U)))
      (cword (s.a + 1) [y] (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) := by
    rw [hQc]
    exact reaches_embed_nested hd hKPf B.letters hConf (B.val v _ hFrame' y hy)
  -- move 3: the relay
  have hQr : Q = (P ++ fetchProg s.b s.a ++ s.prog) ++
      [relayRule (s.a + 1) s.j] ++ (joinProg s.j s.m ++ S) := by
    rw [hQ, compStage]; simp
  have hPA_P : PinnedAway lo hi (s.a + 1) P :=
    pinnedAway_of_lhsMarkedIn hP (by omega)
  have hPA_f : PinnedAway lo hi (s.a + 1) (fetchProg s.b s.a) :=
    pinnedAway_of_lhsMarkedIn
      (lhsMarkedIn_fetchProg hd (by omega) (by omega)) (by omega)
  have hPA_c : PinnedAway lo hi (s.a + 1) s.prog :=
    pinnedAway_of_lhsPinned_doneFree (lhsPinned_of_soloProg B.solo) B.doneFree
      (by omega) (by omega)
  have hPA : PinnedAway lo hi (s.a + 1) (P ++ fetchProg s.b s.a ++ s.prog) :=
    pinnedAway_append (pinnedAway_append hPA_P hPA_f) hPA_c
  have hInertTail : Inert lo hi (encList stick sep [y] ++ bnd ::
      (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) :=
    inert_append (inert_encList hstL hspL [y])
      (inert_cons (Or.inl hbnL) (inert_of_frameOK hFrame))
  have hctrl : ctrlOf lo hi
      (cword (s.a + 1) [y] (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) = [s.a + 1] := by
    show ctrlOf lo hi ([] ++ (s.a + 1) :: (encList stick sep [y] ++ bnd ::
      (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U)))) = [s.a + 1]
    exact ctrlOf_marker inert_nil hInertTail (by omega) (by omega)
  have hrw : rewriteFirst? [s.a + 1] [s.j]
      (cword (s.a + 1) [y] (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) =
      some (cword s.j [y] (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) := by
    show rewriteFirst? [s.a + 1] [s.j] ([] ++ (s.a + 1) :: (encList stick sep [y] ++
      bnd :: (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U)))) = _
    rw [rewriteFirst?_single_hit _ List.not_mem_nil
      (not_mem_of_inert hInertTail (by omega) (by omega))]
    rfl
  have hstep : step Q
      (cword (s.a + 1) [y] (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U)))
      = .next (cword s.j [y] (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U))) :=
    step_seam hQr rfl (not_applies_of_pinnedAway hPA hctrl) hrw
  -- move 4: the join gadget
  have hQj : Q =
      (P ++ fetchProg s.b s.a ++ s.prog ++ [relayRule (s.a + 1) s.j]) ++
        joinProg s.j s.m ++ S := by
    rw [hQ, compStage]; simp
  have hMrelay : LhsMarkedIn lo hi lo s.j [relayRule (s.a + 1) s.j] :=
    lhsMarkedIn_cons ⟨s.a + 1, by simp [relayRule], ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩⟩ lhsMarkedIn_nil
  have hMj : LhsMarkedIn lo hi lo s.j
      (P ++ fetchProg s.b s.a ++ s.prog ++ [relayRule (s.a + 1) s.j]) :=
    lhsMarkedIn_append
      (lhsMarkedIn_append
        (lhsMarkedIn_append (lhsMarkedIn_mono hP (le_refl _) (by omega))
          (lhsMarkedIn_mono (lhsMarkedIn_fetchProg hd (by omega) (by omega))
            (by omega) (by omega)))
        (lhsMarkedIn_mono
          (lhsMarkedIn_of_lhsPinned (lhsPinned_of_soloProg B.solo)
            (by omega) (by omega))
          (by omega) (by omega)))
      hMrelay
  have hInertR : Inert lo hi (bnd :: (encList stick sep v.toList ++ bnd :: U)) :=
    inert_cons (Or.inl hbnL) (inert_of_frameOK hFv)
  have hjoin : Reaches Q
      (cword s.j [y] (encList stick sep acc ++ bnd ::
        (encList stick sep v.toList ++ bnd :: U)))
      (cword s.m (y :: acc) (encList stick sep v.toList ++ bnd :: U)) :=
    join_reaches hQj hd (by omega) (by omega) hMj [y] acc hInertR
  exact hfetch.trans (hcallee.trans ((Reaches.single hstep).trans hjoin))

end Detlovs

end ComputabilityEquivalence
