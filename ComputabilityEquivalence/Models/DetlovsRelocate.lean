import ComputabilityEquivalence.Models.DetlovsLeaves

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false

/-!
# Detlovs compiler: named block data and control-interval relocation

`MCompiled n f` (`Models/DetlovsBlocks.lean`) hides the emitted program and
its control interval behind an existential.  That is the right *interface*
for the final theorem, but it is useless for **composition**: a composite
normal algorithm is the ordered union of its callees' rule lists, so the
caller has to name the callee programs, and — because a union is searched by
first-rule priority — it has to place them on **pairwise disjoint control
intervals**.  Two callees both starting on marker `3` would shadow each
other.

This file supplies the two missing pieces.

* `Block n f prog lo hi` names the data: the four syntactic disciplines
  (with `SoloProg`, which `MCompiled` does not retain and every composite
  needs, in place of the weaker `LhsPinned` it implies), plus the two
  semantic clauses `val` and `dom`.  These are exactly the hypotheses of
  `mcompiled_of_solo`, so `Block.toMCompiled` is one application and the
  exit clause stays free.  `HasBlock` is the existential closure, and the
  three base constructors are restated at that strength — reusing the layer
  1–3 execution lemmas verbatim, with no re-derivation.

* `Block.relocate` moves a block to a fresh interval.  The relabelling is
  the interval swap `swapIv a b w`, which is an **involution** as soon as
  the two intervals are disjoint; involutivity is what makes the transport
  an equivalence rather than a one-way image, so the *reflection* direction
  needed by the `dom` clause ("the composite got stuck, therefore the callee
  got stuck") is free.  Data letters are fixed because `dataBound ≤ lo` and
  `dataBound ≤ s`, so payload and frame ride through untouched.

The abstract interface is `Reloc φ lo hi s t`: `φ` is an involution fixing
data letters and carrying `[lo, hi)` onto `[s, t)`.  All transport lemmas
are proved from `Reloc` alone, and `swapIv` is shown to satisfy it; nothing
downstream needs the arithmetic again.  `Reloc.symm` halves the work, since
an involution relocates in both directions.
-/

namespace ComputabilityEquivalence

namespace Detlovs

open Markov

/-! ## Named block data -/

/-- **The data behind `MCompiled`, named.**  Precisely the hypotheses of
`mcompiled_of_solo`: four decidable syntactic disciplines and the two
semantic clauses.  `LhsPinned` is omitted because `SoloProg` implies it
(`lhsPinned_of_soloProg`), and the exit characterization is omitted because
`mcompiled_of_solo` derives it. -/
structure Block (n : ℕ) (f : List.Vector ℕ n →. ℕ) (prog : Program ℕ)
    (lo hi : ℕ) : Prop where
  base : dataBound ≤ lo
  width : lo + 2 ≤ hi
  letters : LettersIn lo hi prog
  solo : SoloProg lo hi prog
  doneFree : DoneFree (lo + 1) prog
  nonTerminal : NonTerminal prog
  val : ∀ (v : List.Vector ℕ n) (suffix : Word ℕ), FrameOK lo hi suffix →
    ∀ y, y ∈ f v →
      Reaches prog (cword lo v.toList suffix) (cword (lo + 1) [y] suffix)
  dom : ∀ (v : List.Vector ℕ n) (suffix : Word ℕ), FrameOK lo hi suffix →
    ∀ w, Reaches prog (cword lo v.toList suffix) w → ¬ Applies prog w →
      (f v).Dom

/-- A named block is an `MCompiled` witness. -/
theorem Block.toMCompiled {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    {prog : Program ℕ} {lo hi : ℕ} (B : Block n f prog lo hi) :
    MCompiled n f :=
  mcompiled_of_solo B.base B.width B.letters B.solo B.doneFree B.nonTerminal
    B.val B.dom

/-- The existential closure of `Block`: the strengthened compiled predicate
the constructor induction actually runs on. -/
def HasBlock (n : ℕ) (f : List.Vector ℕ n →. ℕ) : Prop :=
  ∃ (prog : Program ℕ) (lo hi : ℕ), Block n f prog lo hi

theorem HasBlock.toMCompiled {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    (h : HasBlock n f) : MCompiled n f := by
  obtain ⟨prog, lo, hi, B⟩ := h
  exact B.toMCompiled

theorem HasBlock.of_eq {n : ℕ} {f g : List.Vector ℕ n →. ℕ}
    (h : HasBlock n f) (H : ∀ v, f v = g v) : HasBlock n g :=
  (funext H : f = g) ▸ h

/-! ## The three base constructors at block strength

Nothing here re-proves an execution trace: `block_zero` is the single
`zeroProg` step, `block_succ` is `step_succProg`, and `block_get` is
`get_prologue`/`get_countdown`/`get_select` from `Models/DetlovsLeaves.lean`,
assembled exactly as `mcompiled_get` assembles them.  The `dom` clause is
trivial in all three cases because the leaves are total. -/

theorem block_zero : Block 0 (fun _ => Part.some 0) zeroProg 3 5 where
  base := le_refl _
  width := by omega
  letters := by decide
  solo := by decide
  doneFree := by decide
  nonTerminal := by decide
  val := by
    intro v suffix _ y hy
    rw [Part.mem_some_iff] at hy
    subst hy
    obtain ⟨l, hl⟩ := v
    cases l with
    | cons a l => simp at hl
    | nil =>
      exact Reaches.single
        (show step zeroProg (cword 3 [] suffix) = .next (cword 4 [0] suffix)
          from rfl)
  dom := by intro _ _ _ _ _ _; trivial

theorem block_succ :
    Block 1 (fun v => Part.some (v.head + 1)) succProg 3 5 where
  base := le_refl _
  width := by omega
  letters := by decide
  solo := by decide
  doneFree := by decide
  nonTerminal := by decide
  val := by
    intro v suffix _ y hy
    rw [Part.mem_some_iff] at hy
    subst hy
    obtain ⟨l, hl⟩ := v
    match l, hl with
    | [a], _ => exact Reaches.single (step_succProg a suffix)
  dom := by intro _ _ _ _ _ _; trivial

theorem block_get {n : ℕ} (i : Fin n) :
    Block n (fun v => Part.some (v.get i)) (getProg (i : ℕ)) 3 10 where
  base := le_refl _
  width := by omega
  letters := lettersIn_getProg _
  solo := soloProg_getProg _
  doneFree := doneFree_getProg _
  nonTerminal := nonTerminal_getProg _
  val := by
    intro v suffix hs y hy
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
  dom := by intro _ _ _ _ _ _; trivial

theorem hasBlock_zero : HasBlock 0 (fun _ => Part.some 0) :=
  ⟨_, _, _, block_zero⟩

theorem hasBlock_succ : HasBlock 1 (fun v => Part.some (v.head + 1)) :=
  ⟨_, _, _, block_succ⟩

theorem hasBlock_get {n : ℕ} (i : Fin n) :
    HasBlock n (fun v => Part.some (v.get i)) :=
  ⟨_, _, _, block_get i⟩

/-! ## The interval swap -/

/-- **Swap `[a, a + w)` with `[b, b + w)`, fixing everything else.**  On
disjoint intervals this is an involution, hence a bijection, and it fixes
every letter below both intervals — in particular every data letter. -/
def swapIv (a b w : ℕ) (x : ℕ) : ℕ :=
  if a ≤ x ∧ x < a + w then x - a + b
  else if b ≤ x ∧ x < b + w then x - b + a
  else x

theorem swapIv_lo {a b w x : ℕ} (h1 : a ≤ x) (h2 : x < a + w) :
    swapIv a b w x = x - a + b := by
  simp only [swapIv]
  rw [if_pos ⟨h1, h2⟩]

theorem swapIv_hi {a b w x : ℕ} (hd : a + w ≤ b) (h1 : b ≤ x)
    (h2 : x < b + w) : swapIv a b w x = x - b + a := by
  have hne : ¬ (a ≤ x ∧ x < a + w) := fun h => by omega
  simp only [swapIv]
  rw [if_neg hne, if_pos ⟨h1, h2⟩]

theorem swapIv_out {a b w x : ℕ} (h1 : ¬ (a ≤ x ∧ x < a + w))
    (h2 : ¬ (b ≤ x ∧ x < b + w)) : swapIv a b w x = x := by
  simp only [swapIv]
  rw [if_neg h1, if_neg h2]

theorem swapIv_involutive {a b w : ℕ} (hd : a + w ≤ b) (x : ℕ) :
    swapIv a b w (swapIv a b w x) = x := by
  by_cases h : a ≤ x ∧ x < a + w
  · obtain ⟨h1, h2⟩ := h
    rw [swapIv_lo h1 h2, swapIv_hi hd (by omega) (by omega)]
    omega
  · by_cases h' : b ≤ x ∧ x < b + w
    · obtain ⟨h1, h2⟩ := h'
      rw [swapIv_hi hd h1 h2, swapIv_lo (by omega) (by omega)]
      omega
    · rw [swapIv_out h h', swapIv_out h h']

/-! ## The abstract relocation interface -/

/-- **A data-fixing involution carrying `[lo, hi)` onto `[s, t)`.**  Every
transport lemma below uses only these six facts, so a different relabelling
scheme could be substituted without touching anything downstream. -/
structure Reloc (φ : ℕ → ℕ) (lo hi s t : ℕ) : Prop where
  inv : ∀ x, φ (φ x) = x
  fix : ∀ x, x < dataBound → φ x = x
  fwd : ∀ x, lo ≤ x → x < hi → s ≤ φ x ∧ φ x < t
  bwd : ∀ x, s ≤ x → x < t → lo ≤ φ x ∧ φ x < hi
  start : φ lo = s
  done : φ (lo + 1) = s + 1

namespace Reloc

variable {φ : ℕ → ℕ} {lo hi s t : ℕ}

/-- An involution relocates in both directions. -/
theorem symm (h : Reloc φ lo hi s t) : Reloc φ s t lo hi where
  inv := h.inv
  fix := h.fix
  fwd := h.bwd
  bwd := h.fwd
  start := by rw [← h.start, h.inv]
  done := by rw [← h.done, h.inv]

theorem inj (h : Reloc φ lo hi s t) : ∀ ⦃x y : ℕ⦄, φ x = φ y → x = y := by
  intro x y hxy
  rw [← h.inv x, hxy, h.inv]

/-- The control membership test is transported *exactly*, in both
directions — this is what makes `ctrlOf` commute with the relabelling. -/
theorem mem_iff (h : Reloc φ lo hi s t) (x : ℕ) :
    (s ≤ φ x ∧ φ x < t) ↔ (lo ≤ x ∧ x < hi) := by
  constructor
  · rintro ⟨h1, h2⟩
    have := h.bwd _ h1 h2
    rwa [h.inv] at this
  · rintro ⟨h1, h2⟩
    exact h.fwd _ h1 h2

theorem map_map (h : Reloc φ lo hi s t) : ∀ l : Word ℕ, (l.map φ).map φ = l
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.map_cons, h.inv, h.map_map l]

theorem relabelRule_relabelRule (h : Reloc φ lo hi s t) (r : Rule ℕ) :
    relabelRule φ (relabelRule φ r) = r := by
  cases r with
  | mk lhs rhs term => simp only [Markov.relabelRule, h.map_map]

theorem relabel_relabel (h : Reloc φ lo hi s t) :
    ∀ p : Program ℕ, Markov.relabel φ (Markov.relabel φ p) = p
  | [] => rfl
  | r :: p => by
    show relabelRule φ (relabelRule φ r)
        :: Markov.relabel φ (Markov.relabel φ p) = r :: p
    rw [h.relabelRule_relabelRule, h.relabel_relabel p]

theorem ctrlOf_map (h : Reloc φ lo hi s t) :
    ∀ l : Word ℕ, ctrlOf s t (l.map φ) = (ctrlOf lo hi l).map φ
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, ctrlOf_cons, ctrlOf_cons, h.ctrlOf_map l]
    by_cases ha : lo ≤ a ∧ a < hi
    · rw [if_pos ((h.mem_iff a).mpr ha), if_pos ha, List.map_cons]
    · rw [if_neg (fun hc => ha ((h.mem_iff a).mp hc)), if_neg ha]

theorem inert_map (h : Reloc φ lo hi s t) {u : Word ℕ} (hu : Inert lo hi u) :
    Inert s t (u.map φ) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rcases hu y hy with h' | h'
  · rcases Nat.lt_or_ge (φ y) s with hlt | hge
    · exact Or.inl hlt
    · rcases Nat.lt_or_ge (φ y) t with hlt' | hge'
      · exact absurd ((h.mem_iff y).mp ⟨hge, hlt'⟩).1 (by omega)
      · exact Or.inr hge'
  · rcases Nat.lt_or_ge (φ y) s with hlt | hge
    · exact Or.inl hlt
    · rcases Nat.lt_or_ge (φ y) t with hlt' | hge'
      · exact absurd ((h.mem_iff y).mp ⟨hge, hlt'⟩).2 (by omega)
      · exact Or.inr hge'

/-! ### Data letters ride through -/

theorem fix_stick (h : Reloc φ lo hi s t) : φ stick = stick :=
  h.fix _ (by decide)

theorem fix_sep (h : Reloc φ lo hi s t) : φ sep = sep := h.fix _ (by decide)

theorem fix_bnd (h : Reloc φ lo hi s t) : φ bnd = bnd := h.fix _ (by decide)

theorem map_encList (h : Reloc φ lo hi s t) :
    ∀ l : List ℕ, (encList stick sep l).map φ = encList stick sep l
  | [] => rfl
  | a :: l => by
    rw [encList, List.map_append, List.map_replicate, h.fix_stick,
      List.map_cons, h.fix_sep, h.map_encList l]

theorem map_cword (h : Reloc φ lo hi s t) (M : ℕ) (l : List ℕ)
    (suffix : Word ℕ) :
    (cword M l suffix).map φ = cword (φ M) l (suffix.map φ) := by
  show (M :: (encList stick sep l ++ bnd :: suffix)).map φ
      = φ M :: (encList stick sep l ++ bnd :: suffix.map φ)
  rw [List.map_cons, List.map_append, h.map_encList, List.map_cons, h.fix_bnd]

/-! ### Syntactic disciplines -/

theorem lettersIn_map (h : Reloc φ lo hi s t) {p : Program ℕ}
    (hp : LettersIn lo hi p) : LettersIn s t (Markov.relabel φ p) := by
  have key : ∀ l : Word ℕ,
      (∀ x ∈ l, x < dataBound ∨ (lo ≤ x ∧ x < hi)) →
      ∀ x ∈ l.map φ, x < dataBound ∨ (s ≤ x ∧ x < t) := by
    intro l hl x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rcases hl y hy with hd | hc
    · rw [h.fix y hd]; exact Or.inl hd
    · exact Or.inr ((h.mem_iff y).mpr hc)
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  exact ⟨key r.lhs (hp r hr).1, key r.rhs (hp r hr).2⟩

theorem soloProg_map (h : Reloc φ lo hi s t) {p : Program ℕ}
    (hp : SoloProg lo hi p) : SoloProg s t (Markov.relabel φ p) := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  refine ⟨?_, ?_⟩
  · show (ctrlOf s t (r.lhs.map φ)).length = 1
    rw [h.ctrlOf_map, List.length_map]
    exact (hp r hr).1
  · show (ctrlOf s t (r.rhs.map φ)).length ≤ 1
    rw [h.ctrlOf_map, List.length_map]
    exact (hp r hr).2

theorem doneFree_map (h : Reloc φ lo hi s t) {p : Program ℕ}
    (hp : DoneFree (lo + 1) p) : DoneFree (s + 1) (Markov.relabel φ p) := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  show (s + 1) ∉ r.lhs.map φ
  intro hmem
  obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hmem
  refine hp r hr ?_
  have hyy : y = lo + 1 := h.inj (by rw [hxy, h.done])
  rw [← hyy]
  exact hy

theorem nonTerminal_map (_h : Reloc φ lo hi s t) {p : Program ℕ}
    (hp : NonTerminal p) : NonTerminal (Markov.relabel φ p) := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  exact hp r hr

end Reloc

/-! ## Relocating a block -/

/-- **A block runs unchanged on a fresh control interval.**  Syntax
transports because `φ` is a data-fixing bijection between the intervals;
`val` transports by `Reaches.map`; `dom` transports because `φ` is an
*involution*, so the composite's stuck word is the `φ`-image of a stuck word
of the original block (`applies_relabel_iff` in the reflecting direction). -/
theorem Block.relabelBy {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    {prog : Program ℕ} {lo hi s t : ℕ} {φ : ℕ → ℕ}
    (h : Reloc φ lo hi s t) (hs : dataBound ≤ s) (hst : s + 2 ≤ t)
    (B : Block n f prog lo hi) :
    Block n f (Markov.relabel φ prog) s t where
  base := hs
  width := hst
  letters := h.lettersIn_map B.letters
  solo := h.soloProg_map B.solo
  doneFree := h.doneFree_map B.doneFree
  nonTerminal := h.nonTerminal_map B.nonTerminal
  val := by
    intro v suffix hframe y hy
    have hframe' : FrameOK lo hi (suffix.map φ) :=
      h.symm.inert_map (inert_of_frameOK hframe)
    have hr := B.val v (suffix.map φ) hframe' y hy
    have himg := Reaches.map h.inj hr
    rwa [h.map_cword, h.map_cword, h.start, h.done, h.map_map] at himg
  dom := by
    intro v suffix hframe w hw hna
    have hframe' : FrameOK lo hi (suffix.map φ) :=
      h.symm.inert_map (inert_of_frameOK hframe)
    have himg := Reaches.map h.inj hw
    rw [h.map_cword, h.symm.start, h.relabel_relabel] at himg
    refine B.dom v (suffix.map φ) hframe' (w.map φ) himg ?_
    intro happ
    have h2 : Applies (Markov.relabel φ prog) ((w.map φ).map φ) :=
      (applies_relabel_iff h.inj prog (w.map φ)).mpr happ
    rw [h.map_map] at h2
    exact hna h2

/-! ## `swapIv` is a relocation

The only place the interval arithmetic appears.  Everything downstream goes
through `Reloc`, so a different relabelling scheme could replace this section
without touching a single proof. -/

/-- The interval swap relocates `[lo, hi)` onto `[s, s + (hi - lo))`, given
only that the target starts at or above the source's end (`hdisj`).  Note
that no separate `dataBound ≤ s` is needed: it follows, since
`dataBound ≤ lo < hi ≤ s`. -/
theorem reloc_swapIv {lo hi s : ℕ} (hd : dataBound ≤ lo) (hw : lo + 2 ≤ hi)
    (hdisj : hi ≤ s) :
    Reloc (swapIv lo s (hi - lo)) lo hi s (s + (hi - lo)) where
  inv := swapIv_involutive (by omega)
  fix := by
    intro x hx
    exact swapIv_out (fun hc => by omega) (fun hc => by omega)
  fwd := by
    intro x h1 h2
    rw [swapIv_lo h1 (by omega)]
    omega
  bwd := by
    intro x h1 h2
    rw [swapIv_hi (by omega) h1 h2]
    omega
  start := by rw [swapIv_lo (le_refl _) (by omega)]; omega
  done := by rw [swapIv_lo (by omega) (by omega)]; omega

/-- **A block, re-sited above its own interval.**  The width is preserved, so
the caller can lay callee blocks out end to end. -/
theorem Block.relocate {n : ℕ} {f : List.Vector ℕ n →. ℕ} {prog : Program ℕ}
    {lo hi s : ℕ} (B : Block n f prog lo hi) (hdisj : hi ≤ s) :
    Block n f (Markov.relabel (swapIv lo s (hi - lo)) prog) s (s + (hi - lo)) :=
  B.relabelBy (reloc_swapIv B.base B.width hdisj)
    (by have := B.base; have := B.width; omega)
    (by have := B.width; omega)

/-- **A block can be re-sited above any bound.**  This is the only form the
composite constructors use: control intervals are allocated greedily, each
callee placed above everything laid down so far, so pairwise disjointness is
just `≤`-chaining and never needs to be arranged in advance. -/
theorem HasBlock.exists_above {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    (h : HasBlock n f) (S : ℕ) :
    ∃ (prog : Program ℕ) (s t : ℕ), S ≤ s ∧ Block n f prog s t := by
  obtain ⟨prog, lo, hi, B⟩ := h
  exact ⟨_, max S hi, _, le_max_left _ _, B.relocate (le_max_right _ _)⟩

/-! ## Interval widening

A composite's control interval contains its callees'.  These two monotonicity
lemmas are what let a callee's own disciplines be read as disciplines of the
composite interval. -/

theorem lettersIn_mono {lo hi lo' hi' : ℕ} {p : Program ℕ}
    (h : LettersIn lo hi p) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    LettersIn lo' hi' p := fun r hr =>
  ⟨fun x hx => (h r hr).1 x hx |>.imp id fun hc => ⟨by omega, by omega⟩,
   fun x hx => (h r hr).2 x hx |>.imp id fun hc => ⟨by omega, by omega⟩⟩

theorem lhsPinned_mono {lo hi lo' hi' : ℕ} {p : Program ℕ}
    (h : LhsPinned lo hi p) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    LhsPinned lo' hi' p := by
  intro r hr
  obtain ⟨x, hx, hx1, hx2⟩ := h r hr
  exact ⟨x, hx, by omega, by omega⟩

/-- Every block's program is pinned to its own interval — `SoloProg` is
strictly stronger, and this is the form `reaches_embed_interval` wants. -/
theorem Block.lhsPinned {n : ℕ} {f : List.Vector ℕ n →. ℕ} {prog : Program ℕ}
    {lo hi : ℕ} (B : Block n f prog lo hi) : LhsPinned lo hi prog :=
  lhsPinned_of_soloProg B.solo

end Detlovs

end ComputabilityEquivalence
