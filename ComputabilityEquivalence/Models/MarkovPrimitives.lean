import ComputabilityEquivalence.Models.MarkovPosition

/-!
# Primitive: marker travel

The first primitive loop of the compiler direction
(`docs/ARCHITECTURE.md`): rules that carry a marker
letter `M` rightwards past any letter drawn from a set `T`, one step per
letter.  `travel_reaches` is the template for all primitive-loop
correctness proofs: single-step firing via the anchor-positioning lemmas
(`rewriteFirst?_skip` / `rewriteFirst?_anchor`), then induction with
`Reaches.head`.
-/

namespace ComputabilityEquivalence.Markov

variable {α : Type}

/-- Rules moving marker `M` rightwards past any letter from `T`. -/
def travelProg (M : α) (T : List α) : Program α :=
  T.map fun a => ⟨[M, a], [a, M], false⟩

theorem travel_step [DecidableEq α] {M : α} {T : List α} {L R : Word α}
    {a : α} (hL : M ∉ L) (hR : M ∉ R) (hMa : M ≠ a) (haT : a ∈ T) :
    step (travelProg M T) (L ++ M :: a :: R) = .next (L ++ a :: M :: R) := by
  induction T with
  | nil => exact (List.not_mem_nil haT).elim
  | cons b T' ih =>
    have hrest : M ∉ a :: R := by simp [hMa, hR]
    simp only [travelProg, List.map_cons, step]
    by_cases hba : b = a
    · subst hba
      have hrw : rewriteFirst? [M, b] [b, M] (L ++ M :: b :: R)
          = some (L ++ b :: M :: R) := by
        rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
        simp [startsWith]
      rw [hrw]
      rfl
    · have hrw : rewriteFirst? [M, b] [b, M] (L ++ M :: a :: R) = none := by
        rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
        simp [startsWith, hba]
      rw [hrw]
      exact ih (List.mem_of_ne_of_mem (fun e => hba e.symm) haT)

/-- Full travel: the marker walks from the front of `w` to its end. -/
theorem travel_reaches [DecidableEq α] {M : α} {T : List α} :
    ∀ (w L : Word α), M ∉ L → M ∉ w → (∀ a ∈ w, a ∈ T) →
      Reaches (travelProg M T) (L ++ M :: w) (L ++ (w ++ [M]))
  | [], L, _, _, _ => by
    simpa using Reaches.refl (p := travelProg M T) (L ++ [M])
  | a :: w', L, hL, hw, hT => by
    have hMa : M ≠ a := fun e => hw (by simp [e])
    have hw' : M ∉ w' := fun hm => hw (List.mem_cons_of_mem a hm)
    have hstep := travel_step (T := T) hL hw' hMa (hT a (by simp))
    refine Reaches.head hstep ?_
    have hrec := travel_reaches w' (L ++ [a])
      (by simp [hL, hMa])
      hw' (fun b hb => hT b (List.mem_cons_of_mem a hb))
    simpa [List.append_assoc] using hrec

theorem travel_reaches_gen [DecidableEq α] {M : α} {T : List α} :
    ∀ (w L R : Word α), M ∉ L → M ∉ R → M ∉ w → (∀ a ∈ w, a ∈ T) →
      Reaches (travelProg M T) (L ++ M :: (w ++ R)) (L ++ (w ++ M :: R))
  | [], _, _, _, _, _, _ => .refl _
  | a :: w', L, R, hL, hR, hw, hT => by
    have hMa : M ≠ a := fun e => hw (by simp [e])
    have hstep : step (travelProg M T) (L ++ M :: a :: (w' ++ R))
        = .next (L ++ a :: M :: (w' ++ R)) :=
      travel_step hL (by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hw (List.mem_cons_of_mem a hm)
        · exact hR hm) hMa (hT a (by simp))
    have hrec := travel_reaches_gen w' (L ++ [a]) R
      (by simp [hL, hMa]) hR (fun hm => hw (List.mem_cons_of_mem a hm))
      (fun b hb => hT b (List.mem_cons_of_mem a hb))
    refine Reaches.head ?_ (by simpa [List.append_assoc] using hrec)
    simpa [List.append_assoc] using hstep

/-! ## Primitive: leftward marker travel and transmutation

Both are proved through the index-one positioning lemma
`rewriteFirst?_pre1`: the marker is the second letter of every left side. -/

/-- Rules moving marker `M` leftwards past any letter from `T`. -/
def travelLeftProg (M : α) (T : List α) : Program α :=
  T.map fun a => ⟨[a, M], [M, a], false⟩

/-- Rules moving marker `M` leftwards past `T`-letters, rewriting each passed
letter through `σ`. -/
def transmuteLeftProg (M : α) (T : List α) (σ : α → α) : Program α :=
  T.map fun a => ⟨[a, M], [M, σ a], false⟩

theorem travelLeft_step [DecidableEq α] {M : α} {T : List α} {L R : Word α}
    {a : α} (hMT : M ∉ T) (hL : M ∉ L) (hR : M ∉ R) (hMa : M ≠ a)
    (haT : a ∈ T) :
    step (travelLeftProg M T) (L ++ a :: M :: R) = .next (L ++ M :: a :: R) := by
  induction T with
  | nil => exact (List.not_mem_nil haT).elim
  | cons b T' ih =>
    have hMb : M ≠ b := fun e => hMT (by simp [e])
    have hkey := rewriteFirst?_pre1 (M := M) (a := b) (b := a)
      [] [M, b] hMb hMa L R hL hR
    simp only [travelLeftProg, List.map_cons, step]
    by_cases hba : b = a
    · subst hba
      have hrw : rewriteFirst? [b, M] [M, b] (L ++ b :: M :: R)
          = some (L ++ M :: b :: R) := by
        simpa [startsWith] using hkey
      rw [hrw]
      rfl
    · have hrw : rewriteFirst? [b, M] [M, b] (L ++ a :: M :: R) = none := by
        simpa [startsWith, hba] using hkey
      rw [hrw]
      have haT' : a ∈ T' := List.mem_of_ne_of_mem (fun e => hba e.symm) haT
      have hMT' : M ∉ T' := fun hm => hMT (List.mem_cons_of_mem b hm)
      exact ih hMT' haT'

theorem transmuteLeft_step [DecidableEq α] {M : α} {T : List α} {σ : α → α}
    {L R : Word α} {a : α} (hMT : M ∉ T) (hL : M ∉ L) (hR : M ∉ R)
    (hMa : M ≠ a) (haT : a ∈ T) :
    step (transmuteLeftProg M T σ) (L ++ a :: M :: R)
      = .next (L ++ M :: σ a :: R) := by
  induction T with
  | nil => exact (List.not_mem_nil haT).elim
  | cons b T' ih =>
    have hMb : M ≠ b := fun e => hMT (by simp [e])
    have hkey := rewriteFirst?_pre1 (M := M) (a := b) (b := a)
      [] [M, σ b] hMb hMa L R hL hR
    simp only [transmuteLeftProg, List.map_cons, step]
    by_cases hba : b = a
    · subst hba
      have hrw : rewriteFirst? [b, M] [M, σ b] (L ++ b :: M :: R)
          = some (L ++ M :: σ b :: R) := by
        simpa [startsWith] using hkey
      rw [hrw]
      rfl
    · have hrw : rewriteFirst? [b, M] [M, σ b] (L ++ a :: M :: R) = none := by
        simpa [startsWith, hba] using hkey
      rw [hrw]
      have haT' : a ∈ T' := List.mem_of_ne_of_mem (fun e => hba e.symm) haT
      have hMT' : M ∉ T' := fun hm => hMT (List.mem_cons_of_mem b hm)
      exact ih hMT' haT'

theorem travelLeft_reaches_gen [DecidableEq α] {M : α} {T : List α}
    (hMT : M ∉ T) :
    ∀ (w L R : Word α), M ∉ L → M ∉ R → M ∉ w → (∀ a ∈ w, a ∈ T) →
      Reaches (travelLeftProg M T) (L ++ (w ++ M :: R)) (L ++ M :: (w ++ R))
  | [], L, R, _, _, _, _ => .refl _
  | a :: w', L, R, hL, hR, hw, hT => by
    have hMa : M ≠ a := fun e => hw (by simp [e])
    have hrec := travelLeft_reaches_gen hMT w' (L ++ [a]) R
      (by simp [hL, hMa]) hR (fun hm => hw (List.mem_cons_of_mem a hm))
      (fun b hb => hT b (List.mem_cons_of_mem a hb))
    have hstep : step (travelLeftProg M T) (L ++ a :: M :: (w' ++ R))
        = .next (L ++ M :: a :: (w' ++ R)) :=
      travelLeft_step hMT hL (by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hw (List.mem_cons_of_mem a hm)
        · exact hR hm) hMa (hT a (by simp))
    refine Reaches.trans ?_ (Reaches.single hstep)
    simpa [List.append_assoc] using hrec

/-- Full leftward travel: the marker walks from the end of `w` to its front. -/
theorem travelLeft_reaches [DecidableEq α] {M : α} {T : List α}
    (hMT : M ∉ T) :
    ∀ (w L : Word α), M ∉ L → M ∉ w → (∀ a ∈ w, a ∈ T) →
      Reaches (travelLeftProg M T) (L ++ (w ++ [M])) (L ++ M :: w) := by
  intro w L hL hw hT
  have h := travelLeft_reaches_gen hMT w L [] hL (by simp) hw hT
  simpa using h

/-- **Leftward travel is dormant once the marker reaches cell 0.**  Every rule
of `travelLeftProg` keys on a *left* neighbour, so a marker with nothing to its
left cannot move — which is exactly how a leftward sweep terminates.  The
existing `not_applies_travelLeftProg` of `Models/DetlovsRegions.lean` only
covers a marker that still has a left neighbour (`L ++ c :: M :: R`); this is
the missing boundary case, and it is what lets a gadget rename the marker after
the sweep has bottomed out. -/
theorem not_applies_travelLeftProg_head [DecidableEq α] {M : α} {T : List α}
    (hMT : M ∉ T) {R : Word α} (hR : M ∉ R) :
    ¬ Applies (travelLeftProg M T) (M :: R) := by
  refine not_applies_of_all_none ?_
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  show rewriteFirst? (x :: M :: []) [M, x] (M :: R) = none
  have hsw : startsWith (x :: M :: []) (M :: R) = false := by
    have hxM : ¬ (x = M) := fun e => hMT (e ▸ hx)
    simp [startsWith, hxM]
  rw [rewriteFirst?_cons_neg hsw,
    rewriteFirst?_not_mem [M, x] (x := M) (l := x :: M :: []) (by simp) R hR]
  rfl

/-- Full leftward transmutation over `w`. -/
theorem transmuteLeft_reaches [DecidableEq α] {M : α} {T : List α} {σ : α → α}
    (hMT : M ∉ T) (hσ : ∀ a ∈ T, σ a ≠ M) :
    ∀ (w L R : Word α), M ∉ L → M ∉ R → M ∉ w → (∀ a ∈ w, a ∈ T) →
      Reaches (transmuteLeftProg M T σ) (L ++ (w ++ M :: R))
        (L ++ M :: (w.map σ ++ R))
  | [], L, R, _, _, _, _ => .refl _
  | a :: w', L, R, hL, hR, hw, hT => by
    have hMa : M ≠ a := fun e => hw (by simp [e])
    have hrec := transmuteLeft_reaches hMT hσ w' (L ++ [a]) R
      (by simp [hL, hMa]) hR (fun hm => hw (List.mem_cons_of_mem a hm))
      (fun b hb => hT b (List.mem_cons_of_mem a hb))
    have hstep : step (transmuteLeftProg M T σ)
        (L ++ a :: M :: (w'.map σ ++ R))
        = .next (L ++ M :: σ a :: (w'.map σ ++ R)) :=
      transmuteLeft_step hMT hL (by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_map.mp hm with ⟨b, hb, hEq⟩
          exact hσ b (hT b (List.mem_cons_of_mem a hb)) hEq
        · exact hR hm) hMa (hT a (by simp))
    refine Reaches.trans ?_ (Reaches.single hstep)
    simpa [List.append_assoc] using hrec

/-! ## Primitive: erasure

Rules deleting any letter from `T` sitting immediately right of marker `M`,
one letter per step. -/

/-- Rules erasing letters from `T` to the right of marker `M`. -/
def eraseProg (M : α) (T : List α) : Program α :=
  T.map fun a => ⟨[M, a], [M], false⟩

theorem erase_step [DecidableEq α] {M : α} {T : List α} {L R : Word α}
    {a : α} (hL : M ∉ L) (hR : M ∉ R) (hMa : M ≠ a) (haT : a ∈ T) :
    step (eraseProg M T) (L ++ M :: a :: R) = .next (L ++ M :: R) := by
  induction T with
  | nil => exact (List.not_mem_nil haT).elim
  | cons b T' ih =>
    have hrest : M ∉ a :: R := by simp [hMa, hR]
    simp only [eraseProg, List.map_cons, step]
    by_cases hba : b = a
    · subst hba
      have hrw : rewriteFirst? [M, b] [M] (L ++ M :: b :: R)
          = some (L ++ M :: R) := by
        rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
        simp [startsWith]
      rw [hrw]
      rfl
    · have hrw : rewriteFirst? [M, b] [M] (L ++ M :: a :: R) = none := by
        rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
        simp [startsWith, hba]
      rw [hrw]
      exact ih (List.mem_of_ne_of_mem (fun e => hba e.symm) haT)

/-- Full erasure of a `T`-segment right of the marker. -/
theorem erase_reaches_gen [DecidableEq α] {M : α} {T : List α} :
    ∀ (w L R : Word α), M ∉ L → M ∉ R → M ∉ w → (∀ a ∈ w, a ∈ T) →
      Reaches (eraseProg M T) (L ++ M :: (w ++ R)) (L ++ M :: R)
  | [], _, _, _, _, _, _ => .refl _
  | a :: w', L, R, hL, hR, hw, hT => by
    have hMa : M ≠ a := fun e => hw (by simp [e])
    have hstep : step (eraseProg M T) (L ++ M :: a :: (w' ++ R))
        = .next (L ++ M :: (w' ++ R)) :=
      erase_step hL (by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hw (List.mem_cons_of_mem a hm)
        · exact hR hm) hMa (hT a (by simp))
    refine Reaches.head hstep ?_
    exact erase_reaches_gen w' L R hL hR
      (fun hm => hw (List.mem_cons_of_mem a hm))
      (fun b hb => hT b (List.mem_cons_of_mem a hb))

/-! ## Primitive: leftward carry

`travelLeftProg` walks a bare marker left.  A copying loop needs more: it has
to walk a marker left *together with* the data letter sitting on the marker's
right, so that one letter can be ferried across a delimiter into another
region.  `carryLeftProg M T A` does that, moving

  `L ++ y :: M :: c :: R  ⟶  L ++ M :: c :: y :: R`

for every left neighbour `y ∈ T` and every payload `c ∈ A`.  The payload rides
along and the letters of `T` it passes are re-deposited behind it in their
original order, so a full sweep sends `L ++ (w ++ M :: c :: R)` to
`L ++ M :: c :: (w ++ R)`.

Unlike the other primitives this one is a `flatMap` of `|T|` rows of `|A|`
rules rather than a single `map`, so its step lemma is proved row by row using
the ordered-union lemmas `step_append_left` / `step_append_right` rather than
by a bare induction on the rule list. -/

/-- One row of the carry gadget: the rules whose left neighbour is `y`. -/
def carryRow (M y : α) (A : List α) : Program α :=
  A.map fun c => ⟨[y, M, c], [M, c, y], false⟩

/-- Rules moving `M` one cell left while dragging the letter on its right. -/
def carryLeftProg (M : α) (T A : List α) : Program α :=
  T.flatMap fun y => carryRow M y A

theorem carryRow_step [DecidableEq α] {M y c : α} {A : List α} {L R : Word α}
    (hL : M ∉ L) (hR : M ∉ R) (hMy : M ≠ y) (hMc : M ≠ c) (hcA : c ∈ A) :
    step (carryRow M y A) (L ++ y :: M :: c :: R)
      = .next (L ++ M :: c :: y :: R) := by
  have hR' : M ∉ c :: R := by simp [hMc, hR]
  induction A with
  | nil => exact (List.not_mem_nil hcA).elim
  | cons d A' ih =>
    have hkey := rewriteFirst?_pre1 (M := M) (a := y) (b := y) [d] [M, d, y]
      hMy hMy L (c :: R) hL hR'
    simp only [carryRow, List.map_cons, step]
    by_cases hdc : d = c
    · subst hdc
      have hrw : rewriteFirst? [y, M, d] [M, d, y] (L ++ y :: M :: d :: R)
          = some (L ++ M :: d :: y :: R) := by
        simpa [startsWith] using hkey
      rw [hrw]
      rfl
    · have hrw : rewriteFirst? [y, M, d] [M, d, y] (L ++ y :: M :: c :: R)
          = none := by
        simpa [startsWith, hdc] using hkey
      rw [hrw]
      exact ih (List.mem_of_ne_of_mem (fun e => hdc e.symm) hcA)

/-- A row keyed on the wrong left neighbour is dormant. -/
theorem carryRow_none [DecidableEq α] {M y y' c : α} {A : List α}
    {L R : Word α} (hL : M ∉ L) (hR : M ∉ R) (hMy : M ≠ y) (hMy' : M ≠ y')
    (hMc : M ≠ c) (hne : y' ≠ y) :
    ¬ Applies (carryRow M y' A) (L ++ y :: M :: c :: R) := by
  refine not_applies_of_all_none ?_
  intro r hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
  have hR' : M ∉ c :: R := by simp [hMc, hR]
  show rewriteFirst? (y' :: M :: [d]) [M, d, y'] (L ++ y :: M :: (c :: R)) = none
  rw [rewriteFirst?_pre1 [d] [M, d, y'] hMy' hMy L (c :: R) hL hR']
  exact if_neg (fun h => hne h.1)

theorem carryLeft_step [DecidableEq α] {M y c : α} {T A : List α} {L R : Word α}
    (hMT : M ∉ T) (hL : M ∉ L) (hR : M ∉ R) (hMc : M ≠ c)
    (hyT : y ∈ T) (hcA : c ∈ A) :
    step (carryLeftProg M T A) (L ++ y :: M :: c :: R)
      = .next (L ++ M :: c :: y :: R) := by
  have hMy : M ≠ y := fun e => hMT (e ▸ hyT)
  induction T with
  | nil => exact (List.not_mem_nil hyT).elim
  | cons z T' ih =>
    have hMz : M ≠ z := fun e => hMT (by simp [e])
    simp only [carryLeftProg, List.flatMap_cons]
    by_cases hzy : z = y
    · subst hzy
      have hhit := carryRow_step (M := M) (y := z) (A := A) hL hR hMz hMc hcA
      rw [step_append_left (applies_of_step_next hhit)]
      exact hhit
    · have hmiss := carryRow_none (M := M) (y := y) (y' := z) (A := A)
        hL hR hMy hMz hMc hzy
      rw [step_append_right hmiss]
      exact ih (fun hm => hMT (List.mem_cons_of_mem z hm))
        (List.mem_of_ne_of_mem (fun e => hzy e.symm) hyT)

/-- Full leftward carry: `M` and its payload `c` cross the whole of `w`. -/
theorem carryLeft_reaches_gen [DecidableEq α] {M c : α} {T A : List α}
    (hMT : M ∉ T) (hMc : M ≠ c) (hcA : c ∈ A) :
    ∀ (w L R : Word α), M ∉ L → M ∉ R → M ∉ w → (∀ a ∈ w, a ∈ T) →
      Reaches (carryLeftProg M T A) (L ++ (w ++ M :: c :: R))
        (L ++ M :: c :: (w ++ R))
  | [], L, R, _, _, _, _ => .refl _
  | a :: w', L, R, hL, hR, hw, hT => by
    have hMa : M ≠ a := fun e => hw (by simp [e])
    have hrec := carryLeft_reaches_gen hMT hMc hcA w' (L ++ [a]) R
      (by simp [hL, hMa]) hR (fun hm => hw (List.mem_cons_of_mem a hm))
      (fun b hb => hT b (List.mem_cons_of_mem a hb))
    have hstep : step (carryLeftProg M T A) (L ++ a :: M :: c :: (w' ++ R))
        = .next (L ++ M :: c :: a :: (w' ++ R)) :=
      carryLeft_step hMT hL (by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hw (List.mem_cons_of_mem a hm)
        · exact hR hm) hMc (hT a (by simp)) hcA
    refine Reaches.trans ?_ (Reaches.single hstep)
    simpa [List.append_assoc] using hrec

/-! ## Primitive: wall-keyed dispatch

The other three primitives all key on the marker and *one* neighbour.  A
copying loop needs one more shape: a rule that fires only when the marker sits
immediately to the right of a fixed *wall* letter `W`, and whose replacement is
chosen by the payload letter sitting immediately to the marker's right.
`wallKeyedProg W M A f` is that family — one rule

  `W :: M :: a  ⟶  f a`

for each payload `a ∈ A`.

Two independent guards therefore silence the family, and the loop uses both:
the left neighbour may fail to be the wall (`not_applies_wallKeyed`), or the
payload letter may fall outside `A` (`not_applies_wallKeyed_tail`).  The second
is what lets a loop notice it has consumed its whole source region — the letter
past the last payload is a region wall, not a payload — without a second
marker and without a length counter.

The left side has the marker at index one, so all three proofs go through
`rewriteFirst?_pre1` exactly as the carry primitive's do. -/

/-- Rules keyed on a left wall `W`, a marker `M`, and a payload from `A`. -/
def wallKeyedProg (W M : α) (A : List α) (f : α → Word α) : Program α :=
  A.map fun a => ⟨[W, M, a], f a, false⟩

/-- The wall-keyed family fires on the payload letter it is presented with. -/
theorem wallKeyed_step [DecidableEq α] {W M a : α} {A : List α} {f : α → Word α}
    {L R : Word α} (hL : M ∉ L) (hR : M ∉ R) (hMW : M ≠ W) (hMa : M ≠ a)
    (haA : a ∈ A) :
    step (wallKeyedProg W M A f) (L ++ W :: M :: a :: R)
      = .next (L ++ (f a ++ R)) := by
  have hR' : M ∉ a :: R := by simp [hMa, hR]
  induction A with
  | nil => exact (List.not_mem_nil haA).elim
  | cons d A' ih =>
    have hkey := rewriteFirst?_pre1 (M := M) (a := W) (b := W) [d] (f d)
      hMW hMW L (a :: R) hL hR'
    simp only [wallKeyedProg, List.map_cons, step]
    by_cases hda : d = a
    · subst hda
      have hrw : rewriteFirst? [W, M, d] (f d) (L ++ W :: M :: d :: R)
          = some (L ++ (f d ++ R)) := by
        simpa [startsWith] using hkey
      rw [hrw]
      rfl
    · have hrw : rewriteFirst? [W, M, d] (f d) (L ++ W :: M :: a :: R)
          = none := by
        simpa [startsWith, hda] using hkey
      rw [hrw]
      exact ih (List.mem_of_ne_of_mem (fun e => hda e.symm) haA)

/-- **First guard.**  The marker's left neighbour is not the wall, so no rule
of the family can fire — whatever the payload letter happens to be. -/
theorem not_applies_wallKeyed [DecidableEq α] {W M c : α} {A : List α}
    {f : α → Word α} {L R : Word α} (hL : M ∉ L) (hR : M ∉ R)
    (hMW : M ≠ W) (hMc : M ≠ c) (hcW : c ≠ W) :
    ¬ Applies (wallKeyedProg W M A f) (L ++ c :: M :: R) := by
  refine not_applies_of_all_none ?_
  intro r hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
  show rewriteFirst? (W :: M :: [d]) (f d) (L ++ c :: M :: R) = none
  rw [rewriteFirst?_pre1 [d] (f d) hMW hMc L R hL hR]
  exact if_neg (fun h => hcW h.1.symm)

/-- **Second guard.**  The marker does sit against the wall, but the letter to
its right is not a payload letter, so again no rule fires. -/
theorem not_applies_wallKeyed_tail [DecidableEq α] {W M c : α} {A : List α}
    {f : α → Word α} (hA : ∀ a ∈ A, a ≠ c) {L R : Word α}
    (hL : M ∉ L) (hR : M ∉ R) (hMW : M ≠ W) (hMc : M ≠ c) :
    ¬ Applies (wallKeyedProg W M A f) (L ++ W :: M :: c :: R) := by
  have hR' : M ∉ c :: R := by simp [hMc, hR]
  refine not_applies_of_all_none ?_
  intro r hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
  show rewriteFirst? (W :: M :: [d]) (f d) (L ++ W :: M :: (c :: R)) = none
  rw [rewriteFirst?_pre1 [d] (f d) hMW hMW L (c :: R) hL hR']
  refine if_neg ?_
  rintro ⟨-, hs⟩
  simp only [startsWith, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hA d hd hs.1

end ComputabilityEquivalence.Markov
