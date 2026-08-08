import ComputabilityEquivalence.Models.DetlovsCompChain

-- Same rationale as `DetlovsComp.lean`: with auto-bound implicits on, a
-- mistyped marker in the assembly quietly becomes a fresh variable and the
-- final theorem stops saying anything.  Off, it is a hard error.
set_option autoImplicit false
set_option maxRecDepth 10000

/-!
# Detlovs compiler: the `comp` case assembled

The target of the composition development:

```
hasBlock_comp : HasBlock n f → (∀ i, HasBlock m (g i)) →
    HasBlock m fun v => (List.Vector.mOfFn fun i => g i v) >>= f
```

## `block_compProg`: the composite is a block

Everything dynamic was proved in `Models/DetlovsCompRun.lean` and
`Models/DetlovsCompChain.lean`; this file only strings the five
moves together, in both directions.

*Forward* (`val`): prologue (`openRule`, one `step_seam` — the empty
accumulator needs no gadget because `encList stick sep [] = []`), chain
(`chain_reaches`), drop (`drop_reaches` retires the spent argument vector),
the outer block's own `val` transported by `reaches_embed_nested`, and the
epilogue relay (one more `step_seam`, keyed on `fp`'s done marker — dormant
callers again by `pinnedAway_of_lhsPinned_doneFree`, exactly as at a stage
relay).

*Backward* (`dom`): cut the stuck run at the prologue's exit
(`reaches_to_stuck`), let `chain_stuck` force every callee to converge,
run the drop forward and cut again, reflect the stuck composite into `fp`
(`exists_stuck_nested`) and let the outer block's `dom` answer.

The two directions meet in the middle through the `mOfFn` bridge: the
chain speaks `List.Forall₂ (fun y gg => y ∈ gg v) ys gs` over the *reversed*
function list, while `Nat.Partrec'.comp` speaks `wv ∈ List.Vector.mOfFn
(fun i => g i v)`.  `forall₂_of_mem_mOfFn` and `exists_mem_mOfFn_of_forall₂`
convert — both by induction on the arity, mirroring `mem_mOfFn_iff` of
`Models/RegisterComp.lean` (the register spoke's copy of the same bridge;
duplicated rather than imported so the two spokes stay independent).

## `exists_blockChain`: the greedy layout

Stages are laid out exactly as `compProg`'s docstring
(`Models/DetlovsComp.lean`) describes: each callee is
re-sited above everything so far by `HasBlock.exists_above`, its stage
window closed off with `j := c` and `m := c + 3`, and the exit marker
becomes the next entry marker.  `hi` cannot be chosen until the last callee
has been placed, so the chain is produced under a `∀ hi, e < hi →` binder and
`hi` is instantiated — with the top of the outer function's interval — only
in `hasBlock_comp` itself.

The stage list is built in the *order of the function list* it is given;
`hasBlock_comp` passes `(List.ofFn g).reverse`, so the first stage to run
computes `g (n-1)` and the last computes `g 0` — which is what makes the
left-growing accumulator come out as `⟨y₀, …, y_{n-1}⟩` for `f` (see
"the stage list runs backwards" in `DetlovsComp.lean`).
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-! ## Small change -/

/-- The empty program applies to nothing — the `P := []` instance every
prologue seam uses. -/
theorem not_applies_nil {w : Word ℕ} : ¬ Applies ([] : Program ℕ) w :=
  fun ⟨_, hr, _, _⟩ => absurd hr List.not_mem_nil

/-! ## The `mOfFn` bridge -/

/-- **`mOfFn` membership, read entrywise along `List.ofFn`.**  The chain
lemmas consume a `Forall₂` between a value list and a function list; this
is how a `Nat.Partrec'.comp`-style hypothesis produces one. -/
theorem forall₂_of_mem_mOfFn {m : ℕ} {v : List.Vector ℕ m} :
    ∀ {n : ℕ} {g : Fin n → List.Vector ℕ m →. ℕ} {wv : List.Vector ℕ n},
    wv ∈ List.Vector.mOfFn (fun i => g i v) →
    List.Forall₂ (fun y gg => y ∈ gg v) wv.toList (List.ofFn g) := by
  intro n
  induction n with
  | zero =>
    intro g wv hw
    rw [show (List.Vector.mOfFn fun i => g i v) = Part.some List.Vector.nil
        from rfl, Part.mem_some_iff] at hw
    subst hw
    rw [List.ofFn_zero]
    exact List.Forall₂.nil
  | succ n ih =>
    intro g wv hw
    rw [show (List.Vector.mOfFn fun i => g i v) =
        ((g 0 v).bind fun a => (List.Vector.mOfFn fun j => g j.succ v).bind
          fun u => Part.some (a ::ᵥ u)) from rfl,
      Part.mem_bind_iff] at hw
    obtain ⟨a, ha, hw⟩ := hw
    rw [Part.mem_bind_iff] at hw
    obtain ⟨u, hu, hw⟩ := hw
    rw [Part.mem_some_iff] at hw
    subst hw
    rw [List.ofFn_succ, List.Vector.toList_cons]
    exact List.Forall₂.cons ha (ih hu)

/-- **A value list along `List.ofFn` is the trace of an `mOfFn` element.**
The converse bridge, for the `dom` direction: `chain_stuck` hands back a
bare list, and the composite's domain fact needs a vector in `mOfFn`. -/
theorem exists_mem_mOfFn_of_forall₂ {m : ℕ} {v : List.Vector ℕ m} :
    ∀ {n : ℕ} {g : Fin n → List.Vector ℕ m →. ℕ} {l : List ℕ},
    List.Forall₂ (fun y gg => y ∈ gg v) l (List.ofFn g) →
    ∃ wv : List.Vector ℕ n, wv.toList = l ∧
      wv ∈ List.Vector.mOfFn (fun i => g i v) := by
  intro n
  induction n with
  | zero =>
    intro g l hl
    rw [List.ofFn_zero] at hl
    cases hl
    refine ⟨List.Vector.nil, rfl, ?_⟩
    rw [show (List.Vector.mOfFn fun i => g i v) = Part.some List.Vector.nil
      from rfl]
    exact Part.mem_some _
  | succ n ih =>
    intro g l hl
    rw [List.ofFn_succ] at hl
    cases hl with
    | @cons a _ l' _ ha hl' =>
      obtain ⟨u, hu1, hu2⟩ := ih hl'
      refine ⟨a ::ᵥ u, ?_, ?_⟩
      · rw [List.Vector.toList_cons, hu1]
      · rw [show (List.Vector.mOfFn fun i => g i v) =
            ((g 0 v).bind fun b => (List.Vector.mOfFn fun j => g j.succ v).bind
              fun u => Part.some (b ::ᵥ u)) from rfl, Part.mem_bind_iff]
        exact ⟨a, ha, Part.mem_bind_iff.mpr ⟨u, hu2, Part.mem_some _⟩⟩

/-! ## The composite block -/

/-- **The composite program is a block for the composition.**  The chain is
handed over as a `BlockChain` against `(List.ofFn g).reverse` plus four
layout inequalities; everything else — including the outer function's
placement `dataBound ≤ fa` and width — is already inside `BF`. -/
theorem block_compProg {m n : ℕ} {g : Fin n → List.Vector ℕ m →. ℕ}
    {f : List.Vector ℕ n →. ℕ} {fp : Program ℕ}
    {lo hi M d fa fc : ℕ} {L : List Stage}
    {gs : List (List.Vector ℕ m →. ℕ)}
    (hd : dataBound ≤ lo) (hM : lo + 2 ≤ M)
    (hBC : BlockChain lo hi m M L gs d) (hgs : gs = (List.ofFn g).reverse)
    (hdfa : d + 4 ≤ fa) (BF : Block n f fp fa fc) (hhi : fc ≤ hi) :
    Block m (fun v => (List.Vector.mOfFn fun i => g i v) >>= f)
      (compProg lo M d fa L fp) lo hi := by
  subst hgs
  have hCO : CompOK lo hi M d fa fc L fp :=
    ⟨hd, hM, hBC.toChainOK, hdfa, BF.width, hhi,
      BF.letters, BF.solo, BF.nonTerminal⟩
  have hMd : M ≤ d := hBC.toChainOK.le
  have hfw : fa + 2 ≤ fc := BF.width
  have hst0 : stick = 0 := rfl
  have hsp1 : sep = 1 := rfl
  have hbn2 : bnd = 2 := rfl
  have hdb3 : dataBound = 3 := rfl
  have hd3 : (3 : ℕ) ≤ lo := hd
  have hstL : stick < lo := by omega
  have hspL : sep < lo := by omega
  have hbnL : bnd < lo := by omega
  -- the four program decompositions, one per seam
  have hQ0 : compProg lo M d fa L fp = [] ++ [openRule lo M] ++
      (stagesProg L ++ (dropProg d fa ++ (fp ++ [relayRule (fa + 1) (lo + 1)]))) :=
    rfl
  have hQ1 : compProg lo M d fa L fp = [openRule lo M] ++ stagesProg L ++
      (dropProg d fa ++ (fp ++ [relayRule (fa + 1) (lo + 1)])) := by
    simp [compProg]
  have hQ2 : compProg lo M d fa L fp =
      (openRule lo M :: stagesProg L) ++ dropProg d fa ++
        (fp ++ [relayRule (fa + 1) (lo + 1)]) := by
    simp [compProg]
  have hQ3 : compProg lo M d fa L fp =
      (openRule lo M :: stagesProg L ++ dropProg d fa) ++ fp ++
        [relayRule (fa + 1) (lo + 1)] := by
    simp [compProg]
  have hQ4 : compProg lo M d fa L fp =
      (openRule lo M :: stagesProg L ++ dropProg d fa ++ fp) ++
        [relayRule (fa + 1) (lo + 1)] ++ [] := by
    simp [compProg]
  -- the standing certificates
  have hPopen : LhsMarkedIn lo hi lo M [openRule lo M] :=
    lhsMarkedIn_openRule (by omega) (by omega)
  have hupto := lhsMarkedIn_compProg_upto hCO
  have hKpre : KeyedOutside lo hi fa fc
      (openRule lo M :: stagesProg L ++ dropProg d fa) :=
    keyedOutside_of_lhsMarkedIn hupto (Or.inl (le_refl _))
  have hPA : PinnedAway lo hi (fa + 1)
      (openRule lo M :: stagesProg L ++ dropProg d fa ++ fp) :=
    pinnedAway_append
      (pinnedAway_of_lhsMarkedIn hupto (by omega))
      (pinnedAway_of_lhsPinned_doneFree (lhsPinned_of_soloProg BF.solo)
        BF.doneFree (by omega) (by omega))
  refine { base := hd, width := by omega,
           letters := lettersIn_compProg hCO,
           solo := soloProg_compProg hCO,
           doneFree := doneFree_compProg hCO,
           nonTerminal := nonTerminal_compProg hCO,
           val := ?_, dom := ?_ }
  · -- the `val` clause
    intro v suffix hsuf y hy
    simp only [Part.bind_eq_bind, Part.mem_bind_iff] at hy
    obtain ⟨wv, hwv, hyf⟩ := hy
    have hFv : FrameOK lo hi (encList stick sep v.toList ++ bnd :: suffix) :=
      frameOK_encList hd v.toList hsuf
    -- move 0: the prologue opens the accumulator
    have hrw0 : rewriteFirst? [lo] [M, bnd] (cword lo v.toList suffix) =
        some (cword M [] (encList stick sep v.toList ++ bnd :: suffix)) := by
      show rewriteFirst? [lo] [M, bnd]
        ([] ++ lo :: (encList stick sep v.toList ++ bnd :: suffix)) = _
      rw [rewriteFirst?_single_hit _ List.not_mem_nil
        (not_mem_of_inert (inert_of_frameOK hFv) (le_refl _) (by omega))]
      rfl
    have hstep0 : step (compProg lo M d fa L fp) (cword lo v.toList suffix) =
        .next (cword M [] (encList stick sep v.toList ++ bnd :: suffix)) :=
      step_seam hQ0 rfl not_applies_nil hrw0
    -- move 1: the chain computes every callee
    have hys : List.Forall₂ (fun yy gg => yy ∈ gg v)
        wv.toList.reverse (List.ofFn g).reverse :=
      List.forall₂_reverse_iff.mpr (forall₂_of_mem_mOfFn hwv)
    have hchain := chain_reaches hQ1 hd hBC hPopen [] v hsuf hys
    rw [List.reverse_reverse, List.append_nil] at hchain
    -- move 2: the drop gadget retires the argument vector
    have hdrop := drop_reaches hQ2 hd (by omega) (by omega)
      (lhsMarkedIn_compProg_head hCO) wv.toList v.toList
      (inert_of_frameOK hsuf)
    -- move 3: the outer function
    have hsuf' : FrameOK fa fc suffix := frameOK_mono (by omega) (by omega) hsuf
    have hconfF : Confined lo hi fa fc (cword fa wv.toList suffix) :=
      confined_cword hd ⟨le_refl _, by omega⟩ hsuf
    have hembed : Reaches (compProg lo M d fa L fp)
        (cword fa wv.toList suffix) (cword (fa + 1) [y] suffix) := by
      rw [hQ3]
      exact reaches_embed_nested hd hKpre BF.letters hconfF
        (BF.val wv suffix hsuf' y hyf)
    -- move 4: the epilogue relay
    have hInertY : Inert lo hi (encList stick sep [y] ++ bnd :: suffix) :=
      inert_append (inert_encList hstL hspL [y])
        (inert_cons (Or.inl hbnL) (inert_of_frameOK hsuf))
    have hctrl4 : ctrlOf lo hi (cword (fa + 1) [y] suffix) = [fa + 1] := by
      show ctrlOf lo hi
        ([] ++ (fa + 1) :: (encList stick sep [y] ++ bnd :: suffix)) = _
      exact ctrlOf_marker inert_nil hInertY (by omega) (by omega)
    have hrw4 : rewriteFirst? [fa + 1] [lo + 1] (cword (fa + 1) [y] suffix) =
        some (cword (lo + 1) [y] suffix) := by
      show rewriteFirst? [fa + 1] [lo + 1]
        ([] ++ (fa + 1) :: (encList stick sep [y] ++ bnd :: suffix)) = _
      rw [rewriteFirst?_single_hit _ List.not_mem_nil
        (not_mem_of_inert hInertY (by omega) (by omega))]
      rfl
    have hstep4 : step (compProg lo M d fa L fp) (cword (fa + 1) [y] suffix) =
        .next (cword (lo + 1) [y] suffix) :=
      step_seam hQ4 rfl (not_applies_of_pinnedAway hPA hctrl4) hrw4
    exact (Reaches.single hstep0).trans (hchain.trans (hdrop.trans
      (hembed.trans (Reaches.single hstep4))))
  · -- the `dom` clause
    intro v suffix hsuf w hw hnaw
    have hFv : FrameOK lo hi (encList stick sep v.toList ++ bnd :: suffix) :=
      frameOK_encList hd v.toList hsuf
    have hrw0 : rewriteFirst? [lo] [M, bnd] (cword lo v.toList suffix) =
        some (cword M [] (encList stick sep v.toList ++ bnd :: suffix)) := by
      show rewriteFirst? [lo] [M, bnd]
        ([] ++ lo :: (encList stick sep v.toList ++ bnd :: suffix)) = _
      rw [rewriteFirst?_single_hit _ List.not_mem_nil
        (not_mem_of_inert (inert_of_frameOK hFv) (le_refl _) (by omega))]
      rfl
    have hstep0 : step (compProg lo M d fa L fp) (cword lo v.toList suffix) =
        .next (cword M [] (encList stick sep v.toList ++ bnd :: suffix)) :=
      step_seam hQ0 rfl not_applies_nil hrw0
    have hw1 : Reaches (compProg lo M d fa L fp)
        (cword M [] (encList stick sep v.toList ++ bnd :: suffix)) w :=
      reaches_to_stuck (Reaches.single hstep0) hw hnaw
    -- the chain converged
    obtain ⟨ys, hys, hrest⟩ :=
      chain_stuck hQ1 hd hBC hPopen [] v hsuf hw1 hnaw
    rw [List.append_nil] at hrest
    -- repackage the values as a vector in `mOfFn`
    have hysrev : List.Forall₂ (fun yy gg => yy ∈ gg v)
        ys.reverse (List.ofFn g) := by
      have h := List.forall₂_reverse_iff.mpr hys
      rwa [List.reverse_reverse] at h
    obtain ⟨wv, hwtl, hwv⟩ := exists_mem_mOfFn_of_forall₂ hysrev
    -- the drop gadget runs forward; cut the stuck run there
    have hdrop := drop_reaches hQ2 hd (by omega) (by omega)
      (lhsMarkedIn_compProg_head hCO) ys.reverse v.toList
      (inert_of_frameOK hsuf)
    have hw2 : Reaches (compProg lo M d fa L fp)
        (cword fa ys.reverse suffix) w :=
      reaches_to_stuck hdrop hrest hnaw
    -- reflect the stuck composite into the outer function's block
    have hsuf' : FrameOK fa fc suffix := frameOK_mono (by omega) (by omega) hsuf
    have hconfF : Confined lo hi fa fc (cword fa ys.reverse suffix) :=
      confined_cword hd ⟨le_refl _, by omega⟩ hsuf
    obtain ⟨x, hx, hnax⟩ :=
      exists_stuck_nested hQ3 hd hKpre BF.letters hconfF hw2 hnaw
    have hfd : (f wv).Dom := by
      refine BF.dom wv suffix hsuf' x ?_ hnax
      rw [hwtl]
      exact hx
    refine Part.dom_iff_mem.mpr ⟨(f wv).get hfd, ?_⟩
    simp only [Part.bind_eq_bind, Part.mem_bind_iff]
    exact ⟨wv, hwv, Part.get_mem hfd⟩

/-! ## The greedy layout -/

/-- **A chain of stages for any list of `HasBlock` functions, above any
entry marker.**  `hi` stays quantified because it cannot be known until the
epilogue is placed; every other side condition is discharged as the stages
are laid down. -/
theorem exists_blockChain {m : ℕ} (lo : ℕ) :
    ∀ (fs : List (List.Vector ℕ m →. ℕ)), (∀ gg ∈ fs, HasBlock m gg) →
    ∀ b : ℕ, lo + 2 ≤ b → ∃ (L : List Stage) (e : ℕ), b ≤ e ∧
      ∀ hi : ℕ, e < hi → BlockChain lo hi m b L fs e := by
  intro fs
  induction fs with
  | nil => exact fun _ b _ => ⟨[], b, le_refl _, fun _ _ => .nil b⟩
  | cons gg fs ih =>
    intro hmem b hb
    obtain ⟨prog, a, c, ha, B⟩ :=
      (hmem gg (List.mem_cons_self ..)).exists_above (b + 8)
    have hac : a + 2 ≤ c := B.width
    obtain ⟨L, e, hbe, hBC⟩ :=
      ih (fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')) (c + 3)
        (by omega)
    refine ⟨⟨prog, b, a, c, c, c + 3⟩ :: L, e, by omega, fun hi hehi => ?_⟩
    refine BlockChain.cons (s := ⟨prog, b, a, c, c, c + 3⟩) ?_ B (hBC hi hehi)
    exact ⟨hb, ha, hac, le_refl _, le_refl _, (by omega : c + 3 < hi)⟩

/-! ## The `comp` case -/

/-- **The `comp` case of the Detlovs compiler.**  The callee chain is laid
out greedily above `lo = 3` in reverse index order, the outer function's
block above the chain, and `hi` is the top of the outer function's
interval. -/
theorem hasBlock_comp {m n : ℕ} {f : List.Vector ℕ n →. ℕ}
    {g : Fin n → List.Vector ℕ m →. ℕ}
    (hf : HasBlock n f) (hg : ∀ i, HasBlock m (g i)) :
    HasBlock m fun v => (List.Vector.mOfFn fun i => g i v) >>= f := by
  obtain ⟨L, e, hbe, hBC⟩ := exists_blockChain 3 ((List.ofFn g).reverse)
    (fun gg hgg => by
      rw [List.mem_reverse] at hgg
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hgg
      exact hg i)
    5 (by omega)
  obtain ⟨fp, fa, fc, hfa, BF⟩ := hf.exists_above (e + 4)
  have hfw : fa + 2 ≤ fc := BF.width
  exact ⟨compProg 3 5 e fa L fp, 3, fc,
    block_compProg (by decide) (by omega) (hBC fc (by omega)) rfl
      (by omega) BF (le_refl _)⟩

end Detlovs

end ComputabilityEquivalence
