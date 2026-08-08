import ComputabilityEquivalence.Models.MarkovFrame

/-!
# Positioning and fuel-indexed reachability for Markov algorithms

Two small pieces of infrastructure used by the totalized compiler.

* `rewriteFirst?_of_not_mem_lhs` skips one leading letter which cannot be the
  first letter of a nonempty left side because it does not occur in that left
  side at all.
* `rewriteFirst?_pre1` is the index-one positioning lemma.  If a distinguished
  marker `M` occurs in position `1` of the left side `a :: M :: l` and occurs
  exactly once in the displayed word, the only possible match starts one
  letter before `M`.  This is the missing ordered/leftmost fact for leftward
  marker travel.
* `ReachesN` records an exact number of nonterminal steps.  Its interaction
  with `run` is the sole fuel-counting contradiction needed by the outer
  unbounded-search loop.
-/

namespace ComputabilityEquivalence.Markov

variable {α : Type}

/-! ## Positioning at left-side indices zero and one -/

/-- A nonempty left side cannot start at a leading letter absent from it, so
`rewriteFirst?` skips that letter. -/
theorem rewriteFirst?_of_not_mem_lhs [DecidableEq α] {x : α} {l r : Word α}
    (hne : l ≠ []) (hx : x ∉ l) (w : Word α) :
    rewriteFirst? l r (x :: w) = Option.map (x :: ·) (rewriteFirst? l r w) := by
  obtain ⟨a, as, rfl⟩ : ∃ a as, l = a :: as := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a as => exact ⟨a, as, rfl⟩
  have hax : ¬(a = x) := fun h => hx (by simp [h])
  have hg : startsWith (a :: as) (x :: w) = false := by
    simp [startsWith, hax]
  simp only [rewriteFirst?, hg, Bool.false_eq_true, if_false]
  cases rewriteFirst? (a :: as) r w <;> rfl

/-- A left side whose distinguished marker occurs at index one skips a prefix
which avoids the marker.  The letter immediately before the displayed marker
must also avoid the marker; this excludes the only boundary-crossing match. -/
theorem rewriteFirst?_pre1_skip [DecidableEq α] {M a b : α} (l r : Word α)
    (hMb : M ≠ b) :
    ∀ (L R : Word α), M ∉ L →
      rewriteFirst? (a :: M :: l) r (L ++ b :: M :: R) =
        Option.map (L ++ ·) (rewriteFirst? (a :: M :: l) r (b :: M :: R))
  | [], R, _ => by
      cases hr : rewriteFirst? (a :: M :: l) r (b :: M :: R) <;> simp [hr]
  | x :: L, R, hL => by
      have hL' : M ∉ L := fun h => hL (List.mem_cons_of_mem x h)
      have hg : startsWith (a :: M :: l) (x :: (L ++ b :: M :: R)) = false := by
        cases L with
        | nil => simp [startsWith, hMb]
        | cons y ys =>
            have hMy : ¬(M = y) := fun h => hL (by simp [h])
            simp [startsWith, hMy]
      have hrec := rewriteFirst?_pre1_skip (M := M) (a := a) (b := b) l r hMb L R hL'
      cases hr : rewriteFirst? (a :: M :: l) r (b :: M :: R) with
      | none =>
          have h0 : rewriteFirst? (a :: M :: l) r (L ++ b :: M :: R)
              = none := by
            rw [hrec, hr]; rfl
          have h1 : rewriteFirst? (a :: M :: l) r (x :: (L ++ b :: M :: R))
              = none := by
            simp [rewriteFirst?, hg, h0]
          simp only [List.cons_append]
          rw [h1]
          rfl
      | some t =>
          have h0 : rewriteFirst? (a :: M :: l) r (L ++ b :: M :: R)
              = some (L ++ t) := by
            rw [hrec, hr]; rfl
          have h1 : rewriteFirst? (a :: M :: l) r (x :: (L ++ b :: M :: R))
              = some (x :: (L ++ t)) := by
            simp [rewriteFirst?, hg, h0]
          simp only [List.cons_append]
          rw [h1]
          rfl

/-- **Index-one positioning master lemma.**

The distinguished marker `M` is the second letter of the left side.  In a word
`L ++ b :: M :: R` with no other `M`, no occurrence can begin inside `L`; a
match, if any, starts exactly at the displayed `b`.  Thus all leftmost-search
bookkeeping reduces to the equality `a = b` and the residual prefix test on
`R`.
-/
theorem rewriteFirst?_pre1 [DecidableEq α] {M a b : α} (l r : Word α)
    (hMa : M ≠ a) (hMb : M ≠ b) (L R : Word α) (hL : M ∉ L) (hR : M ∉ R) :
    rewriteFirst? (a :: M :: l) r (L ++ b :: M :: R) =
      if a = b ∧ startsWith l R = true then
        some (L ++ (r ++ R.drop l.length))
      else none := by
  rw [rewriteFirst?_pre1_skip l r hMb L R hL]
  have htail : rewriteFirst? (a :: M :: l) r (M :: R) = none := by
    have hg : startsWith (a :: M :: l) (M :: R) = false := by
      have haM : ¬(a = M) := fun e => hMa e.symm
      simp [startsWith, haM]
    have hrec : rewriteFirst? (a :: M :: l) r R = none :=
      rewriteFirst?_not_mem r (x := M) (l := a :: M :: l) (by simp) R hR
    simp [rewriteFirst?, hg, hrec]
  by_cases hab : a = b
  · subst b
    by_cases hs : startsWith l R = true
    · simp [rewriteFirst?, startsWith, hs, htail, List.append_assoc]
    · have haM : ¬(a = M) := fun e => hMa e.symm
      have h2 : rewriteFirst? (a :: M :: l) r R = none :=
        rewriteFirst?_not_mem r (x := M) (l := a :: M :: l) (by simp) R hR
      have h1 : rewriteFirst? (a :: M :: l) r (a :: M :: R) = none := by
        simp [rewriteFirst?, startsWith, hs, haM, h2]
      rw [h1, if_neg (by simp [hs])]
      rfl
  · have haM : ¬(a = M) := fun e => hMa e.symm
    have h2 : rewriteFirst? (a :: M :: l) r R = none :=
      rewriteFirst?_not_mem r (x := M) (l := a :: M :: l) (by simp) R hR
    have h1 : rewriteFirst? (a :: M :: l) r (b :: M :: R) = none := by
      simp [rewriteFirst?, startsWith, hab, haM, h2]
    rw [h1, if_neg (by simp [hab])]
    rfl

/-! ## Marker-pinned ordered unions -/

/-- Every rule of `p` contains at least one distinguished phase marker from
`S` in its left side. -/
def PinnedBy [DecidableEq α] (S : List α) (p : Program α) : Prop :=
  ∀ r ∈ p, ∃ M ∈ S, M ∈ r.lhs

/-- A program pinned by markers absent from the current word cannot apply. -/
theorem not_applies_of_pinnedBy [DecidableEq α] {S : List α} {p : Program α}
    {w : Word α} (hp : PinnedBy S p) (hw : ∀ M ∈ S, M ∉ w) : ¬ Applies p w := by
  apply not_applies_of_not_mem
  intro r hr
  obtain ⟨M, hMS, hMl⟩ := hp r hr
  exact ⟨M, hMl, hw M hMS⟩

/-- Lift a run of a later phase `q` through an earlier ordered prefix `p`.
The prefix is pinned by markers `S`; the initial word and all right sides of
`q` avoid `S`, so those earlier phases remain inert for the whole run. -/
theorem reaches_append_right_of_pinnedBy [DecidableEq α]
    {S : List α} {p q : Program α} {u v : Word α}
    (hp : PinnedBy S p) (hu : ∀ M ∈ S, M ∉ u)
    (hq : ∀ r ∈ q, ∀ M ∈ S, M ∉ r.rhs)
    (h : Reaches q u v) : Reaches (p ++ q) u v := by
  apply reaches_append_right_of_inert (p := p) (q := q) ?_ h
  intro w hw
  apply not_applies_of_pinnedBy hp
  intro M hMS hMw
  rcases mem_of_reaches hw M hMw with hMu | ⟨r, hr, hMr⟩
  · exact hu M hMS hMu
  · exact hq r hr M hMS hMr


/-- Every right side of `p` avoids the marker set `S`. -/
def RhsAvoids [DecidableEq α] (S : List α) (p : Program α) : Prop :=
  ∀ r ∈ p, ∀ M ∈ S, M ∉ r.rhs

/-- Marker-pinning is closed under ordered union. -/
theorem pinnedBy_append [DecidableEq α] {S : List α} {p q : Program α}
    (hp : PinnedBy S p) (hq : PinnedBy S q) : PinnedBy S (p ++ q) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hp r hr
  · exact hq r hr

/-- Right-side avoidance is closed under ordered union. -/
theorem rhsAvoids_append [DecidableEq α] {S : List α} {p q : Program α}
    (hp : RhsAvoids S p) (hq : RhsAvoids S q) : RhsAvoids S (p ++ q) := by
  intro r hr M hMS
  rcases List.mem_append.mp hr with hr | hr
  · exact hp r hr M hMS
  · exact hq r hr M hMS


/-- Lift one nonterminal step of a middle block into an ordered program.  This
version only needs the earlier prefix to be inert in the *source* word; unlike
run lifting it deliberately imposes no invariant on the target.  It is the
right lemma for cyclic phase machines whose final step hands control back to
an earlier program block. -/
theorem step_middle_of_pinnedBy [DecidableEq α]
    {S : List α} {p q s : Program α} {u v : Word α}
    (hp : PinnedBy S p) (hu : ∀ M ∈ S, M ∉ u)
    (h : step q u = .next v) : step (p ++ q ++ s) u = .next v := by
  rw [List.append_assoc, step_append_right (not_applies_of_pinnedBy hp hu),
    step_append_left (applies_of_step_next h)]
  exact h

/-- Lift a run of a middle program block into a larger ordered program.  The
prefix is inert by marker discipline; the suffix is irrelevant because every
step of the middle block already has priority over it. -/
theorem reaches_middle_of_pinnedBy [DecidableEq α]
    {S : List α} {p q s : Program α} {u v : Word α}
    (hp : PinnedBy S p) (hu : ∀ M ∈ S, M ∉ u)
    (hq : RhsAvoids S q) (h : Reaches q u v) :
    Reaches (p ++ q ++ s) u v := by
  exact reaches_append_left (q := s)
    (reaches_append_right_of_pinnedBy hp hu hq h)

/-! ## Exact nonterminal-step counts -/

/-- `ReachesN p n u v` means that `p` takes exactly `n` nonterminal (`next`)
steps from `u` to `v`. -/
inductive ReachesN [DecidableEq α] (p : Program α) : Nat → Word α → Word α → Prop
  | zero (w : Word α) : ReachesN p 0 w w
  | succ {n : Nat} {w w' v : Word α} :
      step p w = .next w' → ReachesN p n w' v → ReachesN p (n + 1) w v

namespace ReachesN

variable [DecidableEq α] {p : Program α}

/-- Every finite `Reaches` derivation has an exact nonterminal-step count. -/
theorem ofReaches : ∀ {u v : Word α}, Reaches p u v → ∃ n, ReachesN p n u v
  | _, _, .refl w => ⟨0, .zero w⟩
  | _, _, .head hs hrest => by
      obtain ⟨n, hn⟩ := ofReaches hrest
      exact ⟨n + 1, .succ hs hn⟩

/-- A nontrivial reachability derivation takes a positive number of exact
steps. -/
theorem ofReaches_pos {u v : Word α} (h : Reaches p u v) (hne : u ≠ v) :
    ∃ n, 0 < n ∧ ReachesN p n u v := by
  obtain ⟨n, hn⟩ := ofReaches h
  refine ⟨n, ?_, hn⟩
  cases n with
  | zero =>
      cases hn
      exact (hne rfl).elim
  | succ n => omega

/-- An exact run of length `n` contains an exact prefix of every length
`m ≤ n`. -/
theorem take : ∀ {n m : Nat} {u v : Word α}, ReachesN p n u v → m ≤ n →
    ∃ w, ReachesN p m u w
  | _, 0, u, _, _, _ => ⟨u, .zero u⟩
  | 0, m + 1, _, _, _, hle => by omega
  | n + 1, m + 1, _, _, .succ hs hrest, hle => by
      obtain ⟨w, hw⟩ := take hrest (Nat.le_of_succ_le_succ (by simpa using hle))
      exact ⟨w, .succ hs hw⟩

/-- Forget the exact step count. -/
theorem reaches : ∀ {n : Nat} {u v : Word α}, ReachesN p n u v → Reaches p u v
  | _, _, _, .zero _ => .refl _
  | _, _, _, .succ hs h => .head hs (reaches h)

/-- One nonterminal step has exact length one. -/
theorem single {u v : Word α} (h : step p u = .next v) : ReachesN p 1 u v := by
  simpa using ReachesN.succ h (ReachesN.zero v)

/-- Exact step counts add under composition. -/
theorem trans {n : Nat} {u v : Word α} (h₁ : ReachesN p n u v)
    {m : Nat} {z : Word α} (h₂ : ReachesN p m v z) : ReachesN p (n + m) u z := by
  induction h₁ with
  | zero _ => simpa using h₂
  | @succ n w w' v hs h ih =>
      have harith : n + m + 1 = n + 1 + m := by omega
      exact harith ▸ ReachesN.succ hs (ih h₂)

end ReachesN

/-- Injective relabelling preserves finite nonterminal reachability.  This is
the compositional transport theorem used to instantiate a proved primitive in
a fresh control interval while leaving the shared data letters fixed. -/
theorem Reaches.map [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) {p : Program α} :
    ∀ {u v : Word α}, Reaches p u v →
      Reaches (relabel φ p) (u.map φ) (v.map φ)
  | _, _, .refl w => .refl (w.map φ)
  | _, _, @Reaches.head _ _ _ w w' _ hs hrest => by
      have hs' := step_map hφ p w
      rw [hs] at hs'
      exact Reaches.head hs' (Reaches.map hφ hrest)

/-- Exact reachability is likewise preserved, with the same step count. -/
theorem ReachesN.map [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) {p : Program α} :
    ∀ {n : Nat} {u v : Word α}, ReachesN p n u v →
      ReachesN (relabel φ p) n (u.map φ) (v.map φ)
  | _, _, _, .zero w => .zero (w.map φ)
  | _, _, _, @ReachesN.succ _ _ _ _ w w' _ hs hrest => by
      have hs' := step_map hφ p w
      rw [hs] at hs'
      exact ReachesN.succ hs' (ReachesN.map hφ hrest)

/-- A successful `run fuel` is incompatible with `fuel` consecutive
nonterminal steps from the same input.  This is the fuel-accounting
contradiction used to prove divergence of the top-level search loop. -/
theorem not_reachesN_of_run_some [DecidableEq α] {p : Program α} :
    ∀ {fuel : Nat} {u out v : Word α}, run fuel p u = some out →
      ¬ ReachesN p fuel u v
  | 0, _, _, _, hrun => by simp [run] at hrun
  | fuel + 1, u, out, v, hrun => by
      intro hreach
      cases hreach with
      | succ hs hrest =>
          simp only [run] at hrun
          cases hstep : step p u with
          | halt t =>
              rw [hstep] at hs
              simp at hs
          | next u' =>
              rw [hstep] at hs
              cases StepResult.next.inj hs
              rw [hstep] at hrun
              exact not_reachesN_of_run_some hrun hrest

/-! ## Width-two frame lifting

Every rule of the compiler and of the copy primitive has a left side of
length one or two.  For such programs a run can be lifted into arbitrary
context `L ++ · ++ R` under purely letter-level conditions on `L` and `R`:
some lhs letter must be fresh for `L` and `R`, and the two seam windows
must be excluded by a static mismatch.  No conditions on the evolving
middle word are needed. -/

/-- Static per-rule framing condition for context `L ++ · ++ R`. -/
def RuleFramedLR [DecidableEq α] (L R : Word α) (r : Rule α) : Prop :=
  match r.lhs with
  | [] => False
  | [x] => x ∉ L ∧ x ∉ R
  | [x, y] => (x ∉ L ∧ x ∉ R ∧ R.head? ≠ some y)
            ∨ (y ∉ L ∧ y ∉ R ∧ L.getLast? ≠ some x)
  | _ :: _ :: _ :: _ => False

/-- Unfolding of `rewriteFirst?` at a cons whose guard fails. -/
theorem rewriteFirst?_cons_neg [DecidableEq α] {l r : Word α} {a : α}
    {w : Word α} (h : startsWith l (a :: w) = false) :
    rewriteFirst? l r (a :: w)
      = Option.map (a :: ·) (rewriteFirst? l r w) := by
  simp only [rewriteFirst?, h, Bool.false_eq_true, if_false]
  cases rewriteFirst? l r w with
  | none => rfl
  | some t => rfl

/-- Unfolding of `rewriteFirst?` at a cons whose guard succeeds. -/
theorem rewriteFirst?_cons_pos [DecidableEq α] {l r : Word α} {a : α}
    {w : Word α} (h : startsWith l (a :: w) = true) :
    rewriteFirst? l r (a :: w) = some (r ++ (a :: w).drop l.length) := by
  simp only [rewriteFirst?, h, if_true]

theorem rF_single_append [DecidableEq α] {x : α} (r : Word α) {R : Word α}
    (hxR : x ∉ R) :
    ∀ mid : Word α,
      rewriteFirst? [x] r (mid ++ R)
        = Option.map (· ++ R) (rewriteFirst? [x] r mid)
  | [] => by
      rw [List.nil_append, rewriteFirst?_not_mem r (x := x) (by simp) R hxR]
      rfl
  | m :: mid' => by
      by_cases hxm : x = m
      · have hsw : startsWith [x] (m :: mid') = true := by simp [startsWith, hxm]
        have hsw' : startsWith [x] (m :: (mid' ++ R)) = true := by
          simp [startsWith, hxm]
        rw [List.cons_append, rewriteFirst?_cons_pos hsw',
          rewriteFirst?_cons_pos hsw]
        simp [List.append_assoc]
      · have hsw : startsWith [x] (m :: mid') = false := by
          simp [startsWith, hxm]
        have hsw' : startsWith [x] (m :: (mid' ++ R)) = false := by
          simp [startsWith, hxm]
        rw [List.cons_append, rewriteFirst?_cons_neg hsw',
          rewriteFirst?_cons_neg hsw, rF_single_append r hxR mid']
        cases rewriteFirst? [x] r mid' with
        | none => rfl
        | some t => rfl

private theorem pair_sw_cons [DecidableEq α] {x y m : α} (w : Word α) :
    startsWith [x, y] (m :: w) = (decide (x = m) && startsWith [y] w) := by
  cases w with
  | nil => simp [startsWith]
  | cons b w' => simp [startsWith, Bool.and_assoc]

theorem rF_pair_append [DecidableEq α] {x y : α} (r : Word α) {R : Word α}
    (hfresh : x ∉ R ∨ y ∉ R) (hseam : R.head? ≠ some y ∨ y ∉ R) :
    ∀ mid : Word α,
      rewriteFirst? [x, y] r (mid ++ R)
        = Option.map (· ++ R) (rewriteFirst? [x, y] r mid)
  | [] => by
      have h0 : rewriteFirst? [x, y] r R = none := by
        rcases hfresh with h | h
        · exact rewriteFirst?_not_mem r (x := x) (by simp) R h
        · exact rewriteFirst?_not_mem r (x := y) (by simp) R h
      rw [List.nil_append, h0]
      rfl
  | [m] => by
      have hswR : startsWith [y] R = false := by
        cases R with
        | nil => rfl
        | cons z R' =>
            have hyz : ¬ (y = z) := by
              rcases hseam with h | h
              · exact fun e => h (by simp [e])
              · exact fun e => h (by simp [e])
            simp [startsWith, hyz]
      have h0 : rewriteFirst? [x, y] r R = none := by
        rcases hfresh with h | h
        · exact rewriteFirst?_not_mem r (x := x) (by simp) R h
        · exact rewriteFirst?_not_mem r (x := y) (by simp) R h
      have hsw' : startsWith [x, y] (m :: R) = false := by
        rw [pair_sw_cons, hswR, Bool.and_false]
      have hsw : startsWith [x, y] [m] = false := by simp [startsWith]
      rw [List.cons_append, List.nil_append, rewriteFirst?_cons_neg hsw',
        rewriteFirst?_cons_neg hsw, h0]
      simp [rewriteFirst?]
  | m :: z :: mid'' => by
      by_cases hg : startsWith [x, y] (m :: z :: mid'') = true
      · have hsw' : startsWith [x, y] (m :: (z :: mid'' ++ R)) = true := by
          rw [pair_sw_cons] at hg ⊢
          simp only [Bool.and_eq_true] at hg ⊢
          exact ⟨hg.1, by simpa [startsWith] using hg.2⟩
        rw [List.cons_append, rewriteFirst?_cons_pos hsw',
          rewriteFirst?_cons_pos hg]
        simp [List.append_assoc]
      · have hgf : startsWith [x, y] (m :: z :: mid'') = false := by
          simpa using hg
        have hsw' : startsWith [x, y] (m :: (z :: mid'' ++ R)) = false := by
          rw [pair_sw_cons] at hgf
          rw [List.cons_append, pair_sw_cons]
          simp only [Bool.and_eq_false_iff] at hgf ⊢
          rcases hgf with h | h
          · exact Or.inl h
          · refine Or.inr ?_
            simp only [startsWith] at h ⊢
            simpa using h
        rw [List.cons_append, rewriteFirst?_cons_neg hsw',
          rewriteFirst?_cons_neg hgf,
          rF_pair_append r hfresh hseam (z :: mid'')]
        cases rewriteFirst? [x, y] r (z :: mid'') with
        | none => rfl
        | some t => rfl

/-- Prefix skipping for a pair whose second letter is fresh for `L`, given a
static mismatch at the left seam. -/
theorem rF_pair_skip_snd [DecidableEq α] {x y : α} (r : Word α) :
    ∀ (L : Word α), y ∉ L → L.getLast? ≠ some x → ∀ w : Word α,
      rewriteFirst? [x, y] r (L ++ w)
        = Option.map (L ++ ·) (rewriteFirst? [x, y] r w)
  | [], _, _, w => by
      cases hr : rewriteFirst? [x, y] r w <;> simp [hr]
  | [m], _, hLa, w => by
      have hxm : ¬ (x = m) := fun e => hLa (by simp [e])
      have hsw : startsWith [x, y] (m :: w) = false := by
        rw [pair_sw_cons]; simp [hxm]

      rw [List.cons_append, List.nil_append, rewriteFirst?_cons_neg hsw]
      cases hr : rewriteFirst? [x, y] r w with
      | none => simp [hr]
      | some t => simp [hr]
  | m :: n :: L', hyL, hLa, w => by
      have hyn : ¬ (y = n) := fun e => hyL (by simp [e])
      have hsw : startsWith [x, y] (m :: (n :: L' ++ w)) = false := by
        rw [List.cons_append, pair_sw_cons]
        have : startsWith [y] (n :: (L' ++ w)) = false := by
          simp [startsWith, hyn]
        rw [this, Bool.and_false]
      have hrec := rF_pair_skip_snd r (n :: L')
        (fun hm => hyL (List.mem_cons_of_mem m hm))
        (by intro h; exact hLa (by simpa using h)) w
      rw [List.cons_append, rewriteFirst?_cons_neg hsw, hrec]
      cases rewriteFirst? [x, y] r w with
      | none => rfl
      | some t => rfl

/-- Full width-two frame at the rewriting level, per rule. -/
theorem rF_frame_lr [DecidableEq α] {L R : Word α} (r : Rule α)
    (h : RuleFramedLR L R r) (mid : Word α) :
    rewriteFirst? r.lhs r.rhs (L ++ (mid ++ R))
      = Option.map (fun t => L ++ (t ++ R))
          (rewriteFirst? r.lhs r.rhs mid) := by
  unfold RuleFramedLR at h
  rcases hl : r.lhs with _ | ⟨x, _ | ⟨y, _ | ⟨z, l'⟩⟩⟩
  · rw [hl] at h; exact h.elim
  · rw [hl] at h
    obtain ⟨hxL, hxR⟩ := h
    rw [rewriteFirst?_skip _ _ L hxL, rF_single_append r.rhs hxR mid]
    cases rewriteFirst? [x] r.rhs mid <;> rfl
  · rw [hl] at h
    rcases h with ⟨hxL, hxR, hRy⟩ | ⟨hyL, hyR, hLx⟩
    · rw [rewriteFirst?_skip _ _ L hxL,
        rF_pair_append r.rhs (Or.inl hxR) (Or.inl hRy) mid]
      cases rewriteFirst? [x, y] r.rhs mid <;> rfl
    · rw [rF_pair_skip_snd r.rhs L hyL hLx (mid ++ R),
        rF_pair_append r.rhs (Or.inr hyR) (Or.inr hyR) mid]
      cases rewriteFirst? [x, y] r.rhs mid <;> rfl
  · rw [hl] at h; exact h.elim

/-- One machine step commutes with statically framed context. -/
theorem step_frame_lr [DecidableEq α] {L R : Word α} :
    ∀ p : Program α, (∀ r ∈ p, RuleFramedLR L R r) → ∀ mid : Word α,
      step p (L ++ (mid ++ R))
        = match step p mid with
          | .halt v => .halt (L ++ (v ++ R))
          | .next v => .next (L ++ (v ++ R))
  | [], _, _ => rfl
  | r :: p', hp, mid => by
      have hfr := rF_frame_lr r (hp r (by simp)) mid
      cases hrw : rewriteFirst? r.lhs r.rhs mid with
      | none =>
          have h0 : rewriteFirst? r.lhs r.rhs (L ++ (mid ++ R)) = none := by
            rw [hfr, hrw]; rfl
          simp only [step, h0, hrw]
          exact step_frame_lr p' (fun r' hr' => hp r' (by simp [hr'])) mid
      | some t =>
          have h1 : rewriteFirst? r.lhs r.rhs (L ++ (mid ++ R))
              = some (L ++ (t ++ R)) := by
            rw [hfr, hrw]; rfl
          simp only [step, h1, hrw]
          cases r.terminal <;> rfl

/-- **Frame rule for width-two programs.**  A run lifts into any context
whose letters satisfy the static per-rule conditions. -/
theorem reaches_frame_lr [DecidableEq α] {p : Program α} {L R : Word α}
    (hp : ∀ r ∈ p, RuleFramedLR L R r) {u v : Word α}
    (h : Reaches p u v) :
    Reaches p (L ++ (u ++ R)) (L ++ (v ++ R)) := by
  induction h with
  | refl _ => exact .refl _
  | @head w w' _ hs _ ih =>
      have hs' := step_frame_lr p hp w
      rw [hs] at hs'
      exact Reaches.head hs' ih

end ComputabilityEquivalence.Markov
