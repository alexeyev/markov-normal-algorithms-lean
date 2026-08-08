import ComputabilityEquivalence.Models.MarkovBasic

/-!
# Composition metatheory for Markov normal algorithms

Mathlib-free infrastructure for building normal algorithms compositionally,
in preparation for the compiler direction `Nat.Partrec f → MarkovComputes f`
(see `docs/ARCHITECTURE.md`):

* `Reaches`: multi-step evolution through non-halting steps, with
  transitivity and its interaction with `Outputs`;
* `step_append_left` / `step_append_right`: ordered union of rule lists;
* frame lemmas: a program relabelled into the `Sum.inl` component of a sum
  alphabet cannot see letters from the `Sum.inr` component, so runs commute
  with wrapping the word in inert `inr`-only context `Q ++ · ++ P`
  (`outputs_frame`).  This is what lets a compiler park saved state in a
  disjoint alphabet copy while a subprogram runs.
-/

namespace ComputabilityEquivalence.Markov

variable {α β : Type}

/-! ## Small conveniences for `run` -/

theorem run_succ_of_halt [DecidableEq α] {p : Program α} {w v : Word α}
    (h : step p w = .halt v) (fuel : Nat) : run (fuel + 1) p w = some v := by
  simp only [run, h]

theorem run_succ_of_next [DecidableEq α] {p : Program α} {w w' : Word α}
    (h : step p w = .next w') (fuel : Nat) : run (fuel + 1) p w = run fuel p w' := by
  simp only [run, h]

theorem outputs_of_step_halt [DecidableEq α] {p : Program α} {w v : Word α}
    (h : step p w = .halt v) : Outputs p w v :=
  ⟨1, run_succ_of_halt h 0⟩

/-! ## Multi-step reachability -/

/-- `Reaches p w w'`: the machine evolves from `w` to `w'` through zero or
more non-halting steps. -/
inductive Reaches [DecidableEq α] (p : Program α) : Word α → Word α → Prop
  | refl (w : Word α) : Reaches p w w
  | head {w w' w'' : Word α} :
      step p w = .next w' → Reaches p w' w'' → Reaches p w w''

theorem Reaches.single [DecidableEq α] {p : Program α} {w w' : Word α}
    (h : step p w = .next w') : Reaches p w w' :=
  .head h (.refl w')

theorem Reaches.trans [DecidableEq α] {p : Program α} {w₁ w₂ w₃ : Word α}
    (h₁ : Reaches p w₁ w₂) : Reaches p w₂ w₃ → Reaches p w₁ w₃ := by
  induction h₁ with
  | refl _ => exact id
  | head hs _ ih => exact fun h₂ => .head hs (ih h₂)

theorem outputs_of_reaches [DecidableEq α] {p : Program α} {w w' v : Word α}
    (h : Reaches p w w') : Outputs p w' v → Outputs p w v := by
  induction h with
  | refl _ => exact id
  | head hs _ ih =>
    intro hv
    obtain ⟨fuel, hrun⟩ := ih hv
    exact ⟨fuel + 1, by rw [run_succ_of_next hs]; exact hrun⟩

/-- **Runs may be advanced past an already-taken prefix.**  The converse of
`outputs_of_reaches`: if the machine outputs `x` from `u`, and `u` also reaches `v`, then
because the semantics is deterministic the run through `v` produces the very same output.

Used in `Models/PartrecMarkovFinal.lean` to move a hypothetical output of the glued program
from the starting word `List.replicate n tallyL` forward to the encoder's target word, where
the divergence transport `run_gluedProg_none` can contradict it. -/
theorem outputs_of_reaches_of_outputs [DecidableEq α] {p : Program α} {u v x : Word α}
    (h : Reaches p u v) : Outputs p u x → Outputs p v x := by
  induction h with
  | refl _ => exact id
  | head hs _ ih =>
    intro ho
    refine ih ?_
    obtain ⟨fuel, hrun⟩ := ho
    cases fuel with
    | zero => simp [run] at hrun
    | succ fuel => exact ⟨fuel, by rwa [run_succ_of_next hs] at hrun⟩

/-- Any `Outputs` witness can be unpacked into a `Reaches` run followed by a single
halting step landing on the output.  This is the converse direction to
`outputs_of_reaches`/`outputs_of_step_halt`, and is what lets a halt fact about a
sub-program be decomposed for transport into a bigger glued program. -/
theorem reaches_and_halt_of_outputs [DecidableEq α] {p : Program α} {u v : Word α}
    (h : Outputs p u v) : ∃ w, Reaches p u w ∧ step p w = .halt v := by
  obtain ⟨fuel, hrun⟩ := h
  induction fuel generalizing u with
  | zero => simp [run] at hrun
  | succ fuel ih =>
    cases hstep : step p u with
    | halt out =>
      refine ⟨u, Reaches.refl u, ?_⟩
      rw [run_succ_of_halt hstep] at hrun
      rw [Option.some.injEq] at hrun
      rw [← hrun]
      exact hstep
    | next w' =>
      rw [run_succ_of_next hstep] at hrun
      obtain ⟨w, hw1, hw2⟩ := ih hrun
      exact ⟨w, Reaches.head hstep hw1, hw2⟩

/-! ## Ordered union of programs -/

/-- Some rule of `p` applies to `w`. -/
def Applies [DecidableEq α] (p : Program α) (w : Word α) : Prop :=
  ∃ r ∈ p, ∃ w', rewriteFirst? r.lhs r.rhs w = some w'

theorem step_append_left [DecidableEq α] {p₁ p₂ : Program α} {w : Word α}
    (h : Applies p₁ w) : step (p₁ ++ p₂) w = step p₁ w := by
  induction p₁ with
  | nil =>
    obtain ⟨r, hr, _⟩ := h
    exact (List.not_mem_nil hr).elim
  | cons r rs ih =>
    simp only [List.cons_append, step]
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | some w' => rfl
    | none =>
      apply ih
      obtain ⟨r', hr', w', hw'⟩ := h
      cases List.mem_cons.mp hr' with
      | inl heq =>
        subst heq
        rw [hrw] at hw'
        simp at hw'
      | inr hmem => exact ⟨r', hmem, w', hw'⟩

theorem step_append_right [DecidableEq α] {p₁ p₂ : Program α} {w : Word α}
    (h : ¬ Applies p₁ w) : step (p₁ ++ p₂) w = step p₂ w := by
  induction p₁ with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, step]
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | some w' => exact absurd ⟨r, by simp, w', hrw⟩ h
    | none =>
      exact ih fun ⟨r', hm, w', hw'⟩ => h ⟨r', by simp [hm], w', hw'⟩

/-! ## Letter-disjoint frames

Throughout, the program lives on the `Sum.inl` copy of the alphabet, while
the inert context `Q`, `P` uses only `Sum.inr` letters. -/

/-- Empty left side rewrites any word by prepending the right side. -/
theorem rewriteFirst?_nil_lhs [DecidableEq α] (r : Word α) :
    ∀ w : Word α, rewriteFirst? [] r w = some (r ++ w)
  | [] => by simp [rewriteFirst?]
  | a :: w => by simp [rewriteFirst?, startsWith]

theorem startsWith_length_le [DecidableEq α] {l w : Word α}
    (h : startsWith l w = true) : l.length ≤ w.length := by
  have hc := congrArg List.length ((startsWith_eq_true_iff l w).mp h)
  simp only [List.length_take] at hc
  omega

/-- `drop` on an append, when the count stays within the first part. -/
theorem drop_append_of_le {γ : Type} :
    ∀ {n : Nat} {xs : List γ}, n ≤ xs.length → ∀ ys : List γ,
      (xs ++ ys).drop n = xs.drop n ++ ys
  | 0, _, _, _ => rfl
  | n + 1, [], h, _ => by simp at h
  | n + 1, _ :: xs, h, ys =>
    drop_append_of_le (Nat.le_of_succ_le_succ h) ys

/-- The prefix test cannot see past an all-`inr` suffix. -/
theorem startsWith_frame [DecidableEq α] [DecidableEq β]
    {P : Word (α ⊕ β)} (hP : ∀ x ∈ P, ∃ b, x = .inr b) :
    ∀ (l : Word α) (u : Word (α ⊕ β)),
      startsWith (l.map .inl) (u ++ P) = startsWith (l.map .inl) u
  | [], _ => rfl
  | a :: as, [] => by
    cases hp : P with
    | nil => rfl
    | cons x P' =>
      obtain ⟨b, rfl⟩ := hP x (by simp [hp])
      simp [startsWith]
  | a :: as, c :: u' => by
    simp only [List.map_cons, List.cons_append, startsWith,
      startsWith_frame hP as u']

/-- A left side starting with an `inl` letter never matches inside an
all-`inr` word. -/
theorem rewriteFirst?_inr_only [DecidableEq α] [DecidableEq β]
    (a : α) (L R : Word (α ⊕ β)) :
    ∀ P : Word (α ⊕ β), (∀ x ∈ P, ∃ b, x = .inr b) →
      rewriteFirst? (Sum.inl a :: L) R P = none
  | [], _ => rfl
  | x :: P', hP => by
    obtain ⟨b, rfl⟩ := hP x (by simp)
    have hg : startsWith (Sum.inl a :: L) (Sum.inr b :: P') = false := by
      simp [startsWith]
    simp [rewriteFirst?, hg,
      rewriteFirst?_inr_only a L R P' (fun x hx => hP x (by simp [hx]))]

/-- Leftmost rewriting commutes with attaching an inert all-`inr` suffix. -/
theorem rewriteFirst?_frame_right [DecidableEq α] [DecidableEq β]
    (l r : Word α) {P : Word (α ⊕ β)} (hP : ∀ x ∈ P, ∃ b, x = .inr b) :
    ∀ u : Word (α ⊕ β),
      rewriteFirst? (l.map .inl) (r.map .inl) (u ++ P)
        = Option.map (· ++ P) (rewriteFirst? (l.map .inl) (r.map .inl) u) := by
  cases l with
  | nil =>
    intro u
    rw [List.map_nil, rewriteFirst?_nil_lhs, rewriteFirst?_nil_lhs]
    simp [List.append_assoc]
  | cons a as =>
    intro u
    induction u with
    | nil =>
      rw [List.nil_append, List.map_cons, rewriteFirst?_inr_only a _ _ P hP]
      rfl
    | cons c u' ih =>
      have hguard := startsWith_frame hP (a :: as) (c :: u')
      simp only [List.cons_append] at hguard ⊢
      simp only [rewriteFirst?]
      rw [hguard]
      by_cases h : startsWith ((a :: as).map .inl) (c :: u') = true
      · rw [if_pos h, if_pos h]
        have hlen : ((a :: as).map (Sum.inl : α → α ⊕ β)).length
            ≤ (c :: u').length := startsWith_length_le h
        have hdrop : (c :: (u' ++ P)).drop ((a :: as).map
              (Sum.inl : α → α ⊕ β)).length
            = (c :: u').drop ((a :: as).map (Sum.inl : α → α ⊕ β)).length
                ++ P := by
          simpa [List.cons_append] using drop_append_of_le hlen P
        rw [hdrop]
        simp [List.append_assoc]
      · rw [if_neg h, if_neg h]
        rw [ih]
        cases rewriteFirst? ((a :: as).map .inl) (r.map .inl) u' with
        | none => rfl
        | some t => rfl

/-- Leftmost rewriting commutes with attaching an inert all-`inr` prefix,
provided the left side is nonempty. -/
theorem rewriteFirst?_frame_left [DecidableEq α] [DecidableEq β]
    (l r : Word α) (hl : l ≠ [])
    {Q : Word (α ⊕ β)} (hQ : ∀ x ∈ Q, ∃ b, x = .inr b) :
    ∀ u : Word (α ⊕ β),
      rewriteFirst? (l.map .inl) (r.map .inl) (Q ++ u)
        = Option.map (Q ++ ·) (rewriteFirst? (l.map .inl) (r.map .inl) u) := by
  obtain ⟨a, as, rfl⟩ : ∃ a as, l = a :: as := by
    cases l with
    | nil => exact absurd rfl hl
    | cons a as => exact ⟨a, as, rfl⟩
  intro u
  induction Q with
  | nil =>
    rw [List.nil_append]
    cases rewriteFirst? ((a :: as).map .inl) (r.map .inl) u <;> rfl
  | cons x Q' ih =>
    obtain ⟨b, rfl⟩ := hQ x (by simp)
    have hg : startsWith ((a :: as).map .inl) (Sum.inr b :: (Q' ++ u))
        = false := by
      simp [startsWith]
    simp only [List.cons_append, rewriteFirst?]
    rw [hg]
    simp only [Bool.false_eq_true, if_false]
    rw [ih (fun x hx => hQ x (by simp [hx]))]
    cases rewriteFirst? ((a :: as).map .inl) (r.map .inl) u with
    | none => rfl
    | some t => rfl

/-- One machine step commutes with inert all-`inr` context, provided every
rule of `p` has a nonempty left side. -/
theorem step_frame [DecidableEq α] [DecidableEq β]
    {Q P : Word (α ⊕ β)} (hQ : ∀ x ∈ Q, ∃ b, x = .inr b)
    (hP : ∀ x ∈ P, ∃ b, x = .inr b) :
    ∀ p : Program α, (∀ r ∈ p, r.lhs ≠ []) → ∀ u : Word (α ⊕ β),
      step (relabel Sum.inl p) (Q ++ (u ++ P))
        = match step (relabel Sum.inl p) u with
          | .halt v => .halt (Q ++ (v ++ P))
          | .next v => .next (Q ++ (v ++ P))
  | [], _, _ => rfl
  | r :: rs, hp, u => by
    have hframe :
        rewriteFirst? (r.lhs.map .inl) (r.rhs.map .inl) (Q ++ (u ++ P))
          = Option.map (fun t => Q ++ (t ++ P))
              (rewriteFirst? (r.lhs.map .inl) (r.rhs.map .inl) u) := by
      rw [rewriteFirst?_frame_left r.lhs r.rhs (hp r (by simp)) hQ (u ++ P),
        rewriteFirst?_frame_right r.lhs r.rhs hP u]
      cases rewriteFirst? (r.lhs.map .inl) (r.rhs.map .inl) u <;> rfl
    cases hrw : rewriteFirst? (r.lhs.map .inl) (r.rhs.map .inl) u with
    | none =>
      have h0 : rewriteFirst? (r.lhs.map .inl) (r.rhs.map .inl)
          (Q ++ (u ++ P)) = none := by
        rw [hframe, hrw]; rfl
      simp only [relabel, List.map_cons, step, relabelRule, h0, hrw]
      exact step_frame hQ hP rs (fun r' hr' => hp r' (by simp [hr'])) u
    | some t =>
      have h1 : rewriteFirst? (r.lhs.map .inl) (r.rhs.map .inl)
          (Q ++ (u ++ P)) = some (Q ++ (t ++ P)) := by
        rw [hframe, hrw]; rfl
      simp only [relabel, List.map_cons, step, relabelRule, h1, hrw]
      cases r.terminal <;> rfl

/-- Fuelled runs commute with inert all-`inr` context. -/
theorem run_frame [DecidableEq α] [DecidableEq β]
    {Q P : Word (α ⊕ β)} (hQ : ∀ x ∈ Q, ∃ b, x = .inr b)
    (hP : ∀ x ∈ P, ∃ b, x = .inr b)
    {p : Program α} (hp : ∀ r ∈ p, r.lhs ≠ []) :
    ∀ (fuel : Nat) (u : Word (α ⊕ β)),
      run fuel (relabel Sum.inl p) (Q ++ (u ++ P))
        = Option.map (fun t => Q ++ (t ++ P))
            (run fuel (relabel Sum.inl p) u)
  | 0, _ => rfl
  | fuel + 1, u => by
    simp only [run, step_frame hQ hP p hp u]
    cases step (relabel Sum.inl p) u with
    | halt v => rfl
    | next v => exact run_frame hQ hP hp fuel v

/-- **Frame rule.**  A program on the `inl` alphabet computes the same
relation whether or not the word is wrapped in inert all-`inr` context. -/
theorem outputs_frame [DecidableEq α] [DecidableEq β]
    {Q P : Word (α ⊕ β)} (hQ : ∀ x ∈ Q, ∃ b, x = .inr b)
    (hP : ∀ x ∈ P, ∃ b, x = .inr b)
    {p : Program α} (hp : ∀ r ∈ p, r.lhs ≠ [])
    (u v : Word (α ⊕ β)) :
    Outputs (relabel Sum.inl p) (Q ++ (u ++ P)) (Q ++ (v ++ P))
      ↔ Outputs (relabel Sum.inl p) u v := by
  constructor
  · rintro ⟨fuel, h⟩
    rw [run_frame hQ hP hp fuel u] at h
    cases hr : run fuel (relabel Sum.inl p) u with
    | none =>
      rw [hr] at h
      simp at h
    | some t =>
      rw [hr] at h
      have ht : Q ++ (t ++ P) = Q ++ (v ++ P) := Option.some.inj h
      have ht' : t ++ P = v ++ P := List.append_cancel_left ht
      have : t = v := List.append_cancel_right ht'
      exact ⟨fuel, this ▸ hr⟩
  · rintro ⟨fuel, h⟩
    refine ⟨fuel, ?_⟩
    rw [run_frame hQ hP hp fuel u, h]
    rfl

/-! ## Anchor positioning

For marker-disciplined rules (left side headed by a marker letter that
occurs at most once in the word), these three lemmas reduce every
leftmost-matching question to a `startsWith` computation at the marker. -/

/-- A left side headed by a letter absent from the word never matches. -/
theorem rewriteFirst?_head_not_mem [DecidableEq α] {h : α} (l r : Word α) :
    ∀ w : Word α, h ∉ w → rewriteFirst? (h :: l) r w = none
  | [], _ => rfl
  | a :: w, hw => by
    have hha : ¬(h = a) := fun e => hw (by simp [e])
    have hg : startsWith (h :: l) (a :: w) = false := by
      simp [startsWith, hha]
    have hrec := rewriteFirst?_head_not_mem l r w
      (fun hm => hw (List.mem_cons_of_mem a hm))
    simp [rewriteFirst?, hg, hrec]

/-- Leftmost rewriting skips any prefix avoiding the head letter. -/
theorem rewriteFirst?_skip [DecidableEq α] {h : α} (l r : Word α) :
    ∀ (L : Word α), h ∉ L → ∀ w : Word α,
      rewriteFirst? (h :: l) r (L ++ w)
        = Option.map (L ++ ·) (rewriteFirst? (h :: l) r w)
  | [], _, w => by cases hr : rewriteFirst? (h :: l) r w <;> simp [hr]
  | x :: L', hL, w => by
    have hg : startsWith (h :: l) (x :: (L' ++ w)) = false := by
      have hhx : ¬(h = x) := fun e => hL (by simp [e])
      simp [startsWith, hhx]
    simp only [List.cons_append, rewriteFirst?, hg]
    simp only [Bool.false_eq_true, if_false]
    rw [rewriteFirst?_skip l r L' (fun hm => hL (List.mem_cons_of_mem x hm)) w]
    cases rewriteFirst? (h :: l) r w with
    | none => rfl
    | some t => rfl

/-- At the unique occurrence of the head letter, matching is exactly the
prefix test. -/
theorem rewriteFirst?_anchor [DecidableEq α] {h : α} (l r : Word α)
    {rest : Word α} (hrest : h ∉ rest) :
    rewriteFirst? (h :: l) r (h :: rest)
      = if startsWith (h :: l) (h :: rest) = true
        then some (r ++ (h :: rest).drop (h :: l).length) else none := by
  by_cases hs : startsWith (h :: l) (h :: rest) = true
  · simp [rewriteFirst?, hs]
  · simp [rewriteFirst?, hs, rewriteFirst?_head_not_mem l r rest hrest]

/-- **Converse of `rewriteFirst?_not_mem` for single-letter left sides.**  A one-letter left side
applies to exactly the words its letter occurs in.  This is what turns a bare occurrence fact
(`encM ∈ w`) into the `Applies` witness that `step_append_left` consumes, which is how a
higher-priority prefix is shown to preempt everything after it. -/
theorem rewriteFirst?_singleton_of_mem [DecidableEq α] {x : α} (r : Word α) :
    ∀ {w : Word α}, x ∈ w → ∃ v, rewriteFirst? [x] r w = some v
  | [], hx => (List.not_mem_nil hx).elim
  | a :: w, hx => by
    by_cases hax : x = a
    · subst hax
      exact ⟨r ++ w, by simp [rewriteFirst?, startsWith]⟩
    · obtain hmem : x ∈ w := (List.mem_cons.mp hx).resolve_left hax
      obtain ⟨v, hv⟩ := rewriteFirst?_singleton_of_mem r hmem
      have hs : startsWith [x] (a :: w) = false := by simp [startsWith, hax]
      exact ⟨a :: v, by simp [rewriteFirst?, hs, hv]⟩

/-- `Applies` from a single-letter left side whose letter occurs. -/
theorem applies_of_singleton_lhs_mem [DecidableEq α] {p : Program α} {w : Word α} {r : Rule α}
    (hr : r ∈ p) {x : α} (hlhs : r.lhs = [x]) (hx : x ∈ w) : Applies p w := by
  obtain ⟨v, hv⟩ := rewriteFirst?_singleton_of_mem (x := x) r.rhs hx
  exact ⟨r, hr, v, by rw [hlhs]; exact hv⟩

/-! ## Occurrence-based inertness -/

/-- Letters of a successful prefix match occur in the word. -/
theorem startsWith_subset [DecidableEq α] :
    ∀ {l u : Word α}, startsWith l u = true → ∀ x ∈ l, x ∈ u
  | [], _, _, _, hx => (List.not_mem_nil hx).elim
  | _ :: _, [], h, _, _ => by simp [startsWith] at h
  | a :: as, b :: bs, h, x, hx => by
    simp only [startsWith, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons.mpr (Or.inl h.1)
    · exact List.mem_cons_of_mem b (startsWith_subset h.2 x hx')

/-- A rule whose left side mentions a letter absent from the word is inert. -/
theorem rewriteFirst?_not_mem [DecidableEq α] {x : α} {l : Word α}
    (r : Word α) (hx : x ∈ l) :
    ∀ w : Word α, x ∉ w → rewriteFirst? l r w = none
  | [], _ => by
    cases l with
    | nil => exact (List.not_mem_nil hx).elim
    | cons a as => rfl
  | b :: w, hw => by
    obtain ⟨a, as, rfl⟩ : ∃ a as, l = a :: as := by
      cases l with
      | nil => exact (List.not_mem_nil hx).elim
      | cons a as => exact ⟨a, as, rfl⟩
    have hg : startsWith (a :: as) (b :: w) = false := by
      cases hsw : startsWith (a :: as) (b :: w) with
      | false => rfl
      | true => exact (hw (startsWith_subset hsw x hx)).elim
    have hrec := rewriteFirst?_not_mem r hx w
      (fun hm => hw (List.mem_cons_of_mem b hm))
    simp [rewriteFirst?, hg, hrec]

/-! ## Letter closure along runs -/

theorem mem_of_rewriteFirst? [DecidableEq α] {l r : Word α} :
    ∀ {w w' : Word α}, rewriteFirst? l r w = some w' →
      ∀ x ∈ w', x ∈ w ∨ x ∈ r
  | [], w', h, x, hx => by
    cases l with
    | nil =>
      cases Option.some.inj h
      exact Or.inr hx
    | cons a as => simp [rewriteFirst?] at h
  | b :: w, w', h, x, hx => by
    by_cases hsw : startsWith l (b :: w) = true
    · simp only [rewriteFirst?] at h
      rw [if_pos hsw] at h
      cases Option.some.inj h
      rcases List.mem_append.mp hx with hr | hd
      · exact Or.inr hr
      · exact Or.inl (List.drop_subset _ _ hd)
    · simp only [rewriteFirst?] at h
      rw [if_neg hsw] at h
      cases hrw : rewriteFirst? l r w with
      | none =>
        rw [hrw] at h
        simp at h
      | some t =>
        rw [hrw] at h
        cases Option.some.inj h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
        · rcases mem_of_rewriteFirst? hrw x hx' with hw | hr
          · exact Or.inl (List.mem_cons_of_mem b hw)
          · exact Or.inr hr

theorem mem_of_step_next [DecidableEq α] :
    ∀ {p : Program α} {w w' : Word α}, step p w = .next w' →
      ∀ x ∈ w', x ∈ w ∨ ∃ r ∈ p, x ∈ r.rhs
  | [], _, _, h, _, _ => by simp [step] at h
  | r :: rs, w, w', h, x, hx => by
    simp only [step] at h
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | none =>
      rw [hrw] at h
      rcases mem_of_step_next h x hx with hw | ⟨r', hr', hrh⟩
      · exact Or.inl hw
      · exact Or.inr ⟨r', List.mem_cons_of_mem r hr', hrh⟩
    | some t =>
      rw [hrw] at h
      cases hterm : r.terminal with
      | true => rw [hterm] at h; simp at h
      | false =>
        rw [hterm] at h
        simp only [Bool.false_eq_true, if_false] at h
        cases StepResult.next.inj h
        rcases mem_of_rewriteFirst? hrw x hx with hw | hr
        · exact Or.inl hw
        · exact Or.inr ⟨r, by simp, hr⟩

theorem mem_of_reaches [DecidableEq α] {p : Program α} {w w' : Word α}
    (h : Reaches p w w') : ∀ x ∈ w', x ∈ w ∨ ∃ r ∈ p, x ∈ r.rhs := by
  induction h with
  | refl _ => exact fun x hx => Or.inl hx
  | head hs _ ih =>
    intro x hx
    rcases ih x hx with hw | hr
    · rcases mem_of_step_next hs x hw with hw' | hr'
      · exact Or.inl hw'
      · exact Or.inr hr'
    · exact Or.inr hr

/-! ## `Applies` and program union -/

theorem applies_of_step_next [DecidableEq α] :
    ∀ {p : Program α} {w w' : Word α}, step p w = .next w' → Applies p w
  | [], _, _, h => by simp [step] at h
  | r :: rs, w, w', h => by
    simp only [step] at h
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | none =>
      rw [hrw] at h
      obtain ⟨r', hr', t, ht⟩ := applies_of_step_next h
      exact ⟨r', List.mem_cons_of_mem r hr', t, ht⟩
    | some t => exact ⟨r, by simp, t, hrw⟩

/-- The halting counterpart of `applies_of_step_next`.  `step p w = .halt v` has two possible
causes: no rule applied at all (in which case `v = w`), or a *terminal* rule fired (in which case
`v` is its output).  So if the halt lands on a word different from `w`, some rule must have
applied.  This is what lets a terminal-rule step be transported into a larger program, where
`step_append_left` needs exactly an `Applies` witness. -/
theorem applies_of_step_halt_ne [DecidableEq α] :
    ∀ {p : Program α} {w v : Word α}, step p w = .halt v → v ≠ w → Applies p w
  | [], w, v, h, hne => by
    simp only [step, StepResult.halt.injEq] at h
    exact absurd h.symm hne
  | r :: rs, w, v, h, hne => by
    simp only [step] at h
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | none =>
      rw [hrw] at h
      obtain ⟨r', hr', t, ht⟩ := applies_of_step_halt_ne h hne
      exact ⟨r', List.mem_cons_of_mem r hr', t, ht⟩
    | some t => exact ⟨r, by simp, t, hrw⟩

theorem applies_append [DecidableEq α] {p q : Program α} {w : Word α} :
    Applies (p ++ q) w ↔ Applies p w ∨ Applies q w := by
  constructor
  · rintro ⟨r, hr, t, ht⟩
    rcases List.mem_append.mp hr with h | h
    · exact Or.inl ⟨r, h, t, ht⟩
    · exact Or.inr ⟨r, h, t, ht⟩
  · rintro (⟨r, hr, t, ht⟩ | ⟨r, hr, t, ht⟩)
    · exact ⟨r, List.mem_append.mpr (Or.inl hr), t, ht⟩
    · exact ⟨r, List.mem_append.mpr (Or.inr hr), t, ht⟩

theorem not_applies_of_not_mem [DecidableEq α] {p : Program α} {w : Word α}
    (h : ∀ r ∈ p, ∃ x ∈ r.lhs, x ∉ w) : ¬ Applies p w := by
  rintro ⟨r, hr, t, ht⟩
  obtain ⟨x, hxl, hxw⟩ := h r hr
  rw [rewriteFirst?_not_mem r.rhs hxl w hxw] at ht
  simp at ht

/-- A program every one of whose rules fails to rewrite `w` does not apply to
`w`.  Stated here rather than with the rest of the seam substrate in
`Models/DetlovsLeaves.lean` because the primitive gadgets of
`Models/MarkovPrimitives.lean` already need it to prove their rows dormant. -/
theorem not_applies_of_all_none [DecidableEq α] {p : Program α} {w : Word α}
    (h : ∀ r ∈ p, rewriteFirst? r.lhs r.rhs w = none) : ¬ Applies p w := by
  rintro ⟨r, hr, w', hw'⟩
  rw [h r hr] at hw'
  exact absurd hw'.symm (by simp)

/-- **Applicability is invariant under injective relabelling.**  `outputs_map_iff` transports whole
runs; this transports the one-step "some rule matches" predicate, which is what an *ordered* union
needs in order to decide priority.  The direction actually used downstream is the contrapositive of
`mpr`: a program stuck on `w` stays stuck on `w.map φ`, so a lower-priority block spliced in behind
it genuinely gets its turn. -/
theorem applies_relabel_iff [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) (p : Program α) (w : Word α) :
    Applies (relabel φ p) (w.map φ) ↔ Applies p w := by
  constructor
  · rintro ⟨r', hr', v, hv⟩
    simp only [relabel, List.mem_map] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    rw [show (relabelRule φ r).lhs = r.lhs.map φ from rfl,
      show (relabelRule φ r).rhs = r.rhs.map φ from rfl,
      rewriteFirst?_map hφ r.lhs r.rhs w] at hv
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | none => rw [hrw] at hv; simp at hv
    | some t => exact ⟨r, hr, t, hrw⟩
  · rintro ⟨r, hr, v, hv⟩
    refine ⟨relabelRule φ r, ?_, v.map φ, ?_⟩
    · simp only [relabel, List.mem_map]
      exact ⟨r, hr, rfl⟩
    · show rewriteFirst? (r.lhs.map φ) (r.rhs.map φ) (w.map φ) = _
      rw [rewriteFirst?_map hφ r.lhs r.rhs w, hv]
      rfl

/-- For programs without terminal rules, halting means no rule applies. -/
theorem step_eq_halt_iff [DecidableEq α] :
    ∀ {p : Program α}, (∀ r ∈ p, r.terminal = false) → ∀ {w v : Word α},
      (step p w = .halt v ↔ v = w ∧ ¬ Applies p w)
  | [], _, w, v => by
    simp only [step]
    constructor
    · intro h
      cases StepResult.halt.inj h
      exact ⟨rfl, fun ⟨r, hr, _⟩ => (List.not_mem_nil hr).elim⟩
    · rintro ⟨rfl, _⟩
      rfl
  | r :: rs, hterm, w, v => by
    simp only [step]
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | none =>
      rw [step_eq_halt_iff (fun r' hr' => hterm r' (List.mem_cons_of_mem r hr'))]
      constructor
      · rintro ⟨rfl, hna⟩
        refine ⟨rfl, ?_⟩
        rintro ⟨r', hr', t, ht⟩
        rcases List.mem_cons.mp hr' with rfl | hmem
        · rw [hrw] at ht; simp at ht
        · exact hna ⟨r', hmem, t, ht⟩
      · rintro ⟨rfl, hna⟩
        exact ⟨rfl, fun ⟨r', hr', t, ht⟩ =>
          hna ⟨r', List.mem_cons_of_mem r hr', t, ht⟩⟩
    | some t =>
      rw [hterm r (by simp)]
      simp only [Bool.false_eq_true, if_false]
      constructor
      · intro h
        simp at h
      · rintro ⟨rfl, hna⟩
        exact (hna ⟨r, by simp, t, hrw⟩).elim

/-- When `p` has no terminal rules, `step p v = .halt v` (a "stuck" halt) can only arise
because no rule of `p` applies to `v` (see `step_eq_halt_iff`).  Combined with
`reaches_and_halt_of_outputs`, this decomposes `Outputs p u v` into a genuine multi-step
run `Reaches p u v` together with a witness that `p` is stuck at `v`.  This is the
transport lemma needed for core-simulation programs (whose rules are all non-terminal,
so "output" really means "got stuck"), as opposed to programs with an explicit terminal
rule, which transport via ordinary `step_append_left`/`step_append_right` reasoning
instead. -/
theorem reaches_of_outputs_of_no_terminal [DecidableEq α] {p : Program α}
    (hterm : ∀ r ∈ p, r.terminal = false) {u v : Word α} (h : Outputs p u v) :
    Reaches p u v ∧ ¬ Applies p v := by
  obtain ⟨w, hw1, hw2⟩ := reaches_and_halt_of_outputs h
  obtain ⟨hvw, hna⟩ := (step_eq_halt_iff hterm).mp hw2
  subst hvw
  exact ⟨hw1, hna⟩

/-! ## Linearity of deterministic runs -/

theorem reaches_reaches [DecidableEq α] {p : Program α} {u x y : Word α}
    (hx : Reaches p u x) (hy : Reaches p u y) :
    Reaches p x y ∨ Reaches p y x := by
  induction hx with
  | refl _ => exact Or.inl hy
  | head hs hx' ih =>
    cases hy with
    | refl _ => exact Or.inr (Reaches.head hs hx')
    | head hs₂ hy' =>
      rw [hs] at hs₂
      cases StepResult.next.inj hs₂
      exact ih hy'

theorem reaches_of_stuck [DecidableEq α] {p : Program α} {x y : Word α}
    (hstuck : step p x = .halt x) (h : Reaches p x y) : y = x := by
  cases h with
  | refl _ => rfl
  | head hs _ =>
    rw [hstuck] at hs
    simp at hs

/-! ## Lifting runs into ordered unions -/

theorem reaches_append_left [DecidableEq α] {p q : Program α} {u u' : Word α}
    (h : Reaches p u u') : Reaches (p ++ q) u u' := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih =>
    exact .head (by rw [step_append_left (applies_of_step_next hs)]; exact hs) ih

theorem reaches_append_right_of_inert [DecidableEq α] {p q : Program α}
    {u u' : Word α} (hinert : ∀ w, Reaches q u w → ¬ Applies p w)
    (h : Reaches q u u') : Reaches (p ++ q) u u' := by
  induction h with
  | refl _ => exact .refl _
  | head hs hrec ih =>
    refine .head ?_ (ih fun w hw => hinert w (.head hs hw))
    rw [step_append_right (hinert _ (.refl _))]
    exact hs

/-- **Multi-step runs transport along injective relabelling.**  The `Reaches` counterpart of
`Markov.outputs_map_iff` (`Models/MarkovBasic.lean`), which only transports *completed* runs
(`Outputs`) and so cannot be
used when the run's endpoint is not the whole program's output.  Needed in
`Models/PartrecGlue.lean`, where the core simulation's machine-level run is only an intermediate
segment of the glued program's run and therefore has to be moved into the wider alphabet as a
`Reaches`. -/
theorem reaches_map [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) {p : Program α} {w v : Word α}
    (h : Reaches p w v) : Reaches (relabel φ p) (w.map φ) (v.map φ) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih =>
    refine .head ?_ ih
    rw [step_map hφ p _, hs]

/-! ## Letter-avoidance frames

Predicate variant of the sum-typed frames above: the inert context `Q`, `P`
may be any words whose letters appear in no left side of `p`.  This is the
form used by the compiler's shadow-copy discipline, where saved data lives
in primed letters of the *same* alphabet. -/

theorem startsWith_avoid [DecidableEq α] {P : Word α} :
    ∀ (l : Word α), (∀ x ∈ l, x ∉ P) → ∀ u : Word α,
      startsWith l (u ++ P) = startsWith l u
  | [], _, _ => rfl
  | a :: as, hl, [] => by
    cases hp : P with
    | nil => rfl
    | cons y P' =>
      have hay : ¬(a = y) := fun e => hl a (by simp) (by simp [hp, e])
      simp [startsWith, hay]
  | a :: as, hl, c :: u' => by
    simp only [List.cons_append, startsWith,
      startsWith_avoid as (fun x hx => hl x (List.mem_cons_of_mem a hx)) u']

theorem rewriteFirst?_avoid_right [DecidableEq α] (l r : Word α)
    {P : Word α} (hl : ∀ x ∈ l, x ∉ P) :
    ∀ u : Word α,
      rewriteFirst? l r (u ++ P) = Option.map (· ++ P) (rewriteFirst? l r u) := by
  cases l with
  | nil =>
    intro u
    rw [rewriteFirst?_nil_lhs, rewriteFirst?_nil_lhs]
    simp [List.append_assoc]
  | cons a as =>
    intro u
    induction u with
    | nil =>
      rw [List.nil_append,
        rewriteFirst?_not_mem r (List.mem_cons.mpr (Or.inl rfl)) P
          (hl a (by simp))]
      rfl
    | cons c u' ih =>
      have hguard := startsWith_avoid (a :: as) hl (c :: u')
      simp only [List.cons_append] at hguard ⊢
      simp only [rewriteFirst?]
      rw [hguard]
      by_cases h : startsWith (a :: as) (c :: u') = true
      · rw [if_pos h, if_pos h]
        have hlen : (a :: as).length ≤ (c :: u').length :=
          startsWith_length_le h
        have hdrop : (c :: (u' ++ P)).drop (a :: as).length
            = (c :: u').drop (a :: as).length ++ P := by
          simpa [List.cons_append] using drop_append_of_le hlen P
        rw [hdrop]
        simp [List.append_assoc]
      · rw [if_neg h, if_neg h]
        rw [ih]
        cases rewriteFirst? (a :: as) r u' with
        | none => rfl
        | some t => rfl

theorem rewriteFirst?_avoid_left [DecidableEq α] (l r : Word α)
    (hne : l ≠ []) {Q : Word α} (hl : ∀ x ∈ l, x ∉ Q) :
    ∀ u : Word α,
      rewriteFirst? l r (Q ++ u) = Option.map (Q ++ ·) (rewriteFirst? l r u) := by
  obtain ⟨a, as, rfl⟩ : ∃ a as, l = a :: as := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a as => exact ⟨a, as, rfl⟩
  intro u
  induction Q with
  | nil =>
    rw [List.nil_append]
    cases rewriteFirst? (a :: as) r u <;> rfl
  | cons y Q' ih =>
    have hay : ¬(a = y) := fun e => hl a (by simp) (by simp [e])
    have hg : startsWith (a :: as) (y :: (Q' ++ u)) = false := by
      simp [startsWith, hay]
    simp only [List.cons_append, rewriteFirst?]
    rw [hg]
    simp only [Bool.false_eq_true, if_false]
    rw [ih (fun x hx hxQ => hl x hx (List.mem_cons_of_mem y hxQ))]
    cases rewriteFirst? (a :: as) r u with
    | none => rfl
    | some t => rfl

theorem step_avoid [DecidableEq α] {Q P : Word α} :
    ∀ p : Program α,
      (∀ r ∈ p, r.lhs ≠ [] ∧ ∀ x ∈ r.lhs, x ∉ Q ∧ x ∉ P) →
      ∀ u : Word α,
        step p (Q ++ (u ++ P))
          = match step p u with
            | .halt v => .halt (Q ++ (v ++ P))
            | .next v => .next (Q ++ (v ++ P))
  | [], _, _ => rfl
  | r :: rs, hp, u => by
    obtain ⟨hne, hav⟩ := hp r (by simp)
    have hframe : rewriteFirst? r.lhs r.rhs (Q ++ (u ++ P))
        = Option.map (fun t => Q ++ (t ++ P)) (rewriteFirst? r.lhs r.rhs u) := by
      rw [rewriteFirst?_avoid_left r.lhs r.rhs hne
          (fun x hx => (hav x hx).1) (u ++ P),
        rewriteFirst?_avoid_right r.lhs r.rhs (fun x hx => (hav x hx).2) u]
      cases rewriteFirst? r.lhs r.rhs u <;> rfl
    cases hrw : rewriteFirst? r.lhs r.rhs u with
    | none =>
      have h0 : rewriteFirst? r.lhs r.rhs (Q ++ (u ++ P)) = none := by
        rw [hframe, hrw]; rfl
      simp only [step, h0, hrw]
      exact step_avoid rs (fun r' hr' => hp r' (List.mem_cons_of_mem r hr')) u
    | some t =>
      have h1 : rewriteFirst? r.lhs r.rhs (Q ++ (u ++ P))
          = some (Q ++ (t ++ P)) := by
        rw [hframe, hrw]; rfl
      simp only [step, h1, hrw]
      cases r.terminal <;> rfl

theorem stuck_avoid_iff [DecidableEq α] {Q P : Word α} {p : Program α}
    (hp : ∀ r ∈ p, r.lhs ≠ [] ∧ ∀ x ∈ r.lhs, x ∉ Q ∧ x ∉ P)
    (hterm : ∀ r ∈ p, r.terminal = false) (u : Word α) :
    step p (Q ++ (u ++ P)) = .halt (Q ++ (u ++ P)) ↔ step p u = .halt u := by
  rw [step_avoid p hp u]
  constructor
  · intro h
    cases hs : step p u with
    | next v => rw [hs] at h; simp at h
    | halt v =>
      have hv : v = u := ((step_eq_halt_iff hterm).mp hs).1
      rw [hv]
  · intro h
    rw [h]

theorem reaches_avoid [DecidableEq α] {Q P : Word α} {p : Program α}
    (hp : ∀ r ∈ p, r.lhs ≠ [] ∧ ∀ x ∈ r.lhs, x ∉ Q ∧ x ∉ P)
    {u v : Word α} (h : Reaches p u v) :
    Reaches p (Q ++ (u ++ P)) (Q ++ (v ++ P)) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih =>
    refine .head ?_ ih
    rw [step_avoid p hp, hs]

theorem reaches_avoid_rev [DecidableEq α] {Q P : Word α} {p : Program α}
    (hp : ∀ r ∈ p, r.lhs ≠ [] ∧ ∀ x ∈ r.lhs, x ∉ Q ∧ x ∉ P) :
    ∀ {z y : Word α}, Reaches p z y → ∀ u, z = Q ++ (u ++ P) →
      ∃ v, y = Q ++ (v ++ P) ∧ Reaches p u v := by
  intro z y h
  induction h with
  | refl w => exact fun u hz => ⟨u, hz, .refl u⟩
  | head hs _ ih =>
    intro u hz
    subst hz
    rw [step_avoid p hp] at hs
    cases hstep : step p u with
    | halt v =>
      rw [hstep] at hs
      simp at hs
    | next v =>
      rw [hstep] at hs
      obtain ⟨v', hy, hr⟩ := ih v (StepResult.next.inj hs).symm
      exact ⟨v', hy, .head hstep hr⟩

end ComputabilityEquivalence.Markov
