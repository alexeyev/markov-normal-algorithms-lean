import ComputabilityEquivalence.Models.Markov

/-!
# Basic metatheory of Markov normal algorithms

Mathlib-free facts about the operational semantics of `Markov.run`:

* fuel monotonicity and determinism of `Markov.Outputs`;
* a `List.take` characterisation of the prefix test `Markov.startsWith`;
* transport of runs along an injective relabelling of the alphabet.

The relabelling lemmas let the computability layer work over the alphabet `ℕ`
while `MarkovComputes` quantifies over genuinely finite alphabets `Fin (k+1)`.
-/

namespace ComputabilityEquivalence.Markov

variable {α β : Type}

/-! ## Fuel monotonicity and determinism -/

theorem run_mono [DecidableEq α] {p : Program α} :
    ∀ {fuel fuel' : Nat}, fuel ≤ fuel' → ∀ {w v : Word α},
      run fuel p w = some v → run fuel' p w = some v := by
  intro fuel fuel' h
  induction fuel' generalizing fuel with
  | zero =>
    intro w v hrun
    have hfuel : fuel = 0 := Nat.le_zero.mp h
    subst hfuel
    simp [run] at hrun
  | succ fuel' ih =>
    intro w v hrun
    cases fuel with
    | zero => simp [run] at hrun
    | succ fuel =>
      have h' : fuel ≤ fuel' := Nat.le_of_succ_le_succ h
      cases hstep : step p w with
      | halt out =>
        simp only [run, hstep] at hrun ⊢
        exact hrun
      | next w' =>
        simp only [run, hstep] at hrun ⊢
        exact ih h' hrun

/-- A normal algorithm has at most one output on a given input. -/
theorem outputs_unique [DecidableEq α] {p : Program α} {w v₁ v₂ : Word α}
    (h₁ : Outputs p w v₁) (h₂ : Outputs p w v₂) : v₁ = v₂ := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  have le₁ : n₁ ≤ max n₁ n₂ := by omega
  have le₂ : n₂ ≤ max n₁ n₂ := by omega
  have e₁ := run_mono le₁ h₁
  have e₂ := run_mono le₂ h₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-! ## The prefix test as a `take` equation -/

/-- `startsWith l w` succeeds exactly when the first `l.length` letters of `w`
form `l`.  This is the shape used by the primitive-recursion layer. -/
theorem startsWith_eq_true_iff [DecidableEq α] :
    ∀ (l w : Word α), startsWith l w = true ↔ w.take l.length = l
  | [], w => by simp [startsWith]
  | a :: as, [] => by simp [startsWith]
  | a :: as, b :: bs => by
    simp only [startsWith, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
      List.take_succ_cons, List.cons.injEq]
    rw [startsWith_eq_true_iff as bs]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

/-! ## Injective relabelling of the alphabet -/

/-- Rename every letter of a rule along `φ`. -/
def relabelRule (φ : α → β) (r : Rule α) : Rule β :=
  ⟨r.lhs.map φ, r.rhs.map φ, r.terminal⟩

/-- Rename every letter of a program along `φ`. -/
def relabel (φ : α → β) (p : Program α) : Program β :=
  p.map (relabelRule φ)

/-- `List.map` along an injective letter map is injective. -/
theorem map_inj {φ : α → β} (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) :
    ∀ {l l' : List α}, l.map φ = l'.map φ → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons a l' => simp at h
  | cons a l ih =>
    intro l' h
    cases l' with
    | nil => simp at h
    | cons a' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hφ h.1, ih h.2]

theorem startsWith_map [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) :
    ∀ (l w : Word α), startsWith (l.map φ) (w.map φ) = startsWith l w
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [List.map_cons, startsWith, startsWith_map hφ as bs]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h => hφ h, fun h => h ▸ rfl⟩

theorem rewriteFirst?_map [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) (l r : Word α) :
    ∀ w : Word α,
      rewriteFirst? (l.map φ) (r.map φ) (w.map φ)
        = Option.map (List.map φ) (rewriteFirst? l r w)
  | [] => by
    cases l with
    | nil => rfl
    | cons a as => rfl
  | b :: w => by
    have hguard :
        startsWith (l.map φ) ((b :: w).map φ) = startsWith l (b :: w) :=
      startsWith_map hφ l (b :: w)
    by_cases h : startsWith l (b :: w) = true
    · simp only [List.map_cons] at hguard ⊢
      simp only [rewriteFirst?, hguard, h, if_pos]
      simp [List.length_map]
    · simp only [List.map_cons] at hguard ⊢
      simp only [rewriteFirst?, hguard, h, if_neg, Bool.not_eq_true]
      rw [rewriteFirst?_map hφ l r w]
      cases rewriteFirst? l r w with
      | none => rfl
      | some t => rfl

theorem step_map [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) :
    ∀ (p : Program α) (w : Word α),
      step (relabel φ p) (w.map φ)
        = match step p w with
          | .halt v => .halt (v.map φ)
          | .next v => .next (v.map φ)
  | [], _ => rfl
  | r :: p, w => by
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | none =>
      have hrw' :
          rewriteFirst? (r.lhs.map φ) (r.rhs.map φ) (w.map φ) = none := by
        rw [rewriteFirst?_map hφ r.lhs r.rhs w, hrw]
        rfl
      simp only [relabel, List.map_cons, step, relabelRule, hrw', hrw]
      simpa [relabel] using step_map hφ p w
    | some w' =>
      have hrw' :
          rewriteFirst? (r.lhs.map φ) (r.rhs.map φ) (w.map φ)
            = some (w'.map φ) := by
        rw [rewriteFirst?_map hφ r.lhs r.rhs w, hrw]
        rfl
      simp only [relabel, List.map_cons, step, relabelRule, hrw', hrw]
      cases r.terminal <;> rfl

theorem run_map [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) (p : Program α) :
    ∀ (fuel : Nat) (w : Word α),
      run fuel (relabel φ p) (w.map φ) = Option.map (List.map φ) (run fuel p w)
  | 0, _ => rfl
  | fuel + 1, w => by
    simp only [run, step_map hφ p w]
    cases step p w with
    | halt v => rfl
    | next v => exact run_map hφ p fuel v

/-- Runs are reflected and preserved by injective relabelling. -/
theorem outputs_map_iff [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) (p : Program α) (w v : Word α) :
    Outputs (relabel φ p) (w.map φ) (v.map φ) ↔ Outputs p w v := by
  constructor
  · rintro ⟨fuel, h⟩
    rw [run_map hφ p fuel w] at h
    cases hr : run fuel p w with
    | none =>
      rw [hr] at h
      simp at h
    | some u =>
      rw [hr] at h
      have hu : u.map φ = v.map φ := Option.some.inj h
      exact ⟨fuel, (map_inj hφ hu) ▸ hr⟩
  · rintro ⟨fuel, h⟩
    refine ⟨fuel, ?_⟩
    rw [run_map hφ p fuel w, h]
    rfl

/-- **Injective relabelling also transports total divergence.**  `run_map` makes the relabelled
program's run the pointwise image of the original's, so if `p` produces no output at all from `u`,
then `relabel φ p` produces no output at all from `u.map φ` — for *every* candidate output word
over the target alphabet, including words that are not in the image of `φ`.

`outputs_map_iff` cannot give this: it only speaks about output words of the form `v.map φ`. -/
theorem not_outputs_relabel_of_not_outputs [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : ∀ ⦃x y⦄, φ x = φ y → x = y) (p : Program α) {u : Word α}
    (h : ∀ v : Word α, ¬ Outputs p u v) (w : Word β) :
    ¬ Outputs (relabel φ p) (u.map φ) w := by
  rintro ⟨fuel, hrun⟩
  rw [run_map hφ p fuel u] at hrun
  cases hr : run fuel p u with
  | none => rw [hr] at hrun; simp at hrun
  | some v => exact h v ⟨fuel, hr⟩

end ComputabilityEquivalence.Markov
