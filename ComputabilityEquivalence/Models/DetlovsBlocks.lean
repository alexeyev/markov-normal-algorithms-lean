import ComputabilityEquivalence.Models.MarkovPrimitives
import ComputabilityEquivalence.Models.MarkovEncoding
import Mathlib.Computability.PartrecBasis

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false

/-!
# Detlovs-faithful compiler: the block specification

First layer of the constructor-induction (Detlovs-style) proof of the
Markov compilation direction (design overview: `docs/ARCHITECTURE.md`).  This
file plays the role `Models/RegisterBlocks.lean` plays for the register
spoke: it fixes the calling convention and the block specification that
every compiled `Nat.Partrec'` constructor will satisfy.

* Generic substrate additions (namespace `Markov`): `step_halt_of_not_applies`
  and its inversion `eq_and_not_applies_of_step_halt` for programs without
  terminal rules, the progressing-invariant divergence tools
  (`reaches_progressing`, `not_outputs_of_progressing`,
  `run_none_of_progressing` — the analogue of the register substrate's
  `not_halted_of_progressing`), and the determinism corollary
  `stuck_reaches_eq`.
* The **letter disciplines** (namespace `Detlovs`): data letters
  `stick`/`sep`/`bnd` below `dataBound`, and per-block control intervals
  `[lo, hi)` with `LettersIn` (all rule letters are data or in-interval),
  `LhsPinned` (every left side carries an in-interval letter — the block
  fires only at its own markers), `DoneFree` (no left side consumes the
  done marker) and `NonTerminal` (no terminal rules, so a block embedded
  in a larger program never halts it by fiat).
* The **calling convention** `cword M l suffix = M :: encList stick sep l
  ++ bnd :: suffix` and the frame discipline `FrameOK` (the caller's
  frame beyond the boundary avoids the block's control interval).
* The **block specification** `MCompiled n f`: start marker `lo`, done
  marker `lo + 1`; on `y ∈ f v` the block runs from
  `cword lo v.toList suffix` to `cword (lo+1) [y] suffix`; a reachable
  stuck word forces `(f v).Dom`; and the **exit characterization** — a
  reachable word mentions the done marker only if it *is* the exit for a
  genuine value.  The last clause is what makes black-box sequencing
  sound: a caller's seam rule keys on the callee's done marker, so no
  mid-run word may carry one, and on divergent inputs no reachable word
  mentions it at all.
* Consequences: exit terminality (`not_applies_done`), standalone output
  (`outputs_done`), interval embedding into ordered unions
  (`reaches_embed_interval` — the analogue of `reaches_embed`), letter
  conservation (`reaches_letters`, `cword_avoids`), and transport
  `MCompiled.of_eq`.
* Non-vacuity: `mcompiled_zero` proves the one-rule block `zeroProg`
  satisfies the full specification for the constant-zero function — the
  `Nat.Primrec'.zero` leaf, and the first schema of the Detlovs-style
  induction (his base-function lemmas, Part II).
-/

namespace ComputabilityEquivalence

namespace Markov

variable {α : Type} [DecidableEq α]

/-- If no rule applies, the machine halts on the unchanged word. -/
theorem step_halt_of_not_applies {p : Program α} {w : Word α}
    (h : ¬ Applies p w) : step p w = .halt w := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [step]
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | some w' => exact absurd ⟨r, by simp, w', hrw⟩ h
    | none => exact ih fun ⟨r', hm, w', hw'⟩ => h ⟨r', by simp [hm], w', hw'⟩

/-- For a program with no terminal rules, a halt is a stuck word: nothing
applied and the word is unchanged. -/
theorem eq_and_not_applies_of_step_halt {p : Program α}
    (hnt : ∀ r ∈ p, r.terminal = false) {w v : Word α}
    (h : step p w = .halt v) : v = w ∧ ¬ Applies p w := by
  induction p with
  | nil =>
    refine ⟨(StepResult.halt.inj h.symm), ?_⟩
    rintro ⟨r, hr, -⟩
    exact List.not_mem_nil hr
  | cons r rs ih =>
    cases hrw : rewriteFirst? r.lhs r.rhs w with
    | some w' =>
      have hterm : r.terminal = false := hnt r List.mem_cons_self
      simp only [step, hrw, hterm] at h
      exact absurd h (by simp)
    | none =>
      simp only [step, hrw] at h
      obtain ⟨hv, hna⟩ := ih (fun r' hr' => hnt r' (List.mem_cons_of_mem _ hr')) h
      refine ⟨hv, ?_⟩
      rintro ⟨r', hr', w', hw'⟩
      rcases List.mem_cons.mp hr' with rfl | hm
      · rw [hrw] at hw'
        exact absurd hw' (by simp)
      · exact hna ⟨r', hm, w', hw'⟩

/-- **A progressing invariant propagates along every run.**  If every
`Q`-word takes a (non-halting) step to a `Q`-word, then `Q` holds of
everything reachable from a `Q`-word.  `step` is a function, so the
invariant follows the unique run. -/
theorem reaches_progressing {p : Program α} {Q : Word α → Prop}
    (hQ : ∀ w, Q w → ∃ w', step p w = .next w' ∧ Q w')
    {w₀ w : Word α} (h : Reaches p w₀ w) : Q w₀ → Q w := by
  induction h with
  | refl _ => exact id
  | head hs _ ih =>
    intro hq
    obtain ⟨w₁, hs', hq'⟩ := hQ _ hq
    have e := StepResult.next.inj (hs.symm.trans hs')
    exact ih (by rw [e]; exact hq')

/-- **A progressing invariant forbids output.**  The Markov analogue of the
register spoke's `not_halted_of_progressing`: this is the compiler's only
tool for proving a normal algorithm does *not* halt, and it works forwards
— no reverse analysis of what a stuck word would have to look like. -/
theorem not_outputs_of_progressing {p : Program α} {Q : Word α → Prop}
    (hQ : ∀ w, Q w → ∃ w', step p w = .next w' ∧ Q w')
    {w₀ : Word α} (h0 : Q w₀) (out : Word α) : ¬ Outputs p w₀ out := by
  intro hout
  obtain ⟨w, hr, hh⟩ := reaches_and_halt_of_outputs hout
  obtain ⟨w', hs, -⟩ := hQ w (reaches_progressing hQ hr h0)
  rw [hs] at hh
  exact absurd hh (by simp)

/-- Fuelled form: a progressing invariant keeps `run` at `none` forever. -/
theorem run_none_of_progressing {p : Program α} {Q : Word α → Prop}
    (hQ : ∀ w, Q w → ∃ w', step p w = .next w' ∧ Q w')
    {w₀ : Word α} (h0 : Q w₀) (fuel : ℕ) : run fuel p w₀ = none := by
  cases hr : run fuel p w₀ with
  | none => rfl
  | some out => exact absurd ⟨fuel, hr⟩ (not_outputs_of_progressing hQ h0 out)

/-- Two stuck words reachable from the same start are equal (determinism). -/
theorem stuck_reaches_eq {p : Program α} {w u₁ u₂ : Word α}
    (h₁ : Reaches p w u₁) (hs₁ : ¬ Applies p u₁)
    (h₂ : Reaches p w u₂) (hs₂ : ¬ Applies p u₂) : u₁ = u₂ :=
  outputs_unique
    (outputs_of_reaches h₁ (outputs_of_step_halt (step_halt_of_not_applies hs₁)))
    (outputs_of_reaches h₂ (outputs_of_step_halt (step_halt_of_not_applies hs₂)))

end Markov

namespace Detlovs

open Markov

/-! ## Letters -/

def stick : ℕ := 0
def sep : ℕ := 1
def bnd : ℕ := 2
def dataBound : ℕ := 3

/-! ## Letter disciplines -/

/-- All letters on both sides of every rule are data letters or control
letters of the interval `[lo, hi)`. -/
def LettersIn (lo hi : ℕ) (p : Program ℕ) : Prop :=
  ∀ r ∈ p, (∀ x ∈ r.lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
           (∀ x ∈ r.rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi))

/-- Every left side mentions a control letter of `[lo, hi)`: the block can
only fire where one of its own markers is. -/
def LhsPinned (lo hi : ℕ) (p : Program ℕ) : Prop :=
  ∀ r ∈ p, ∃ x ∈ r.lhs, lo ≤ x ∧ x < hi

/-- No left side mentions the letter `d`: the block cannot fire once its
done marker is raised. -/
def DoneFree (d : ℕ) (p : Program ℕ) : Prop := ∀ r ∈ p, d ∉ r.lhs

/-- No terminal rules: embedded in a larger program, the block never halts
the whole machine by fiat. -/
def NonTerminal (p : Program ℕ) : Prop := ∀ r ∈ p, r.terminal = false

/-! ### Decidability

Each discipline is a bounded quantification over the (finite) rule list and
the (finite) letters of each side, so it is decidable — and on a *concrete*
emitted program `decide` discharges it outright.  The instances are stated
explicitly because a plain `def` returning `Prop` is not unfolded by
typeclass resolution. -/

instance instDecidableLettersIn (lo hi : ℕ) (p : Program ℕ) :
    Decidable (LettersIn lo hi p) :=
  inferInstanceAs (Decidable (∀ r ∈ p,
    (∀ x ∈ r.lhs, x < dataBound ∨ (lo ≤ x ∧ x < hi)) ∧
    (∀ x ∈ r.rhs, x < dataBound ∨ (lo ≤ x ∧ x < hi))))

instance instDecidableLhsPinned (lo hi : ℕ) (p : Program ℕ) :
    Decidable (LhsPinned lo hi p) :=
  inferInstanceAs (Decidable (∀ r ∈ p, ∃ x ∈ r.lhs, lo ≤ x ∧ x < hi))

instance instDecidableDoneFree (d : ℕ) (p : Program ℕ) : Decidable (DoneFree d p) :=
  inferInstanceAs (Decidable (∀ r ∈ p, d ∉ r.lhs))

instance instDecidableNonTerminal (p : Program ℕ) : Decidable (NonTerminal p) :=
  inferInstanceAs (Decidable (∀ r ∈ p, r.terminal = false))

/-! ## The calling convention -/

/-- The calling-convention word: control marker, `sep`-terminated unary
encoding of the data, boundary, caller's frame. -/
def cword (M : ℕ) (l : List ℕ) (suffix : Word ℕ) : Word ℕ :=
  M :: encList stick sep l ++ bnd :: suffix

/-- Frame discipline: the caller's frame contains no letters of this
block's control interval. -/
def FrameOK (lo hi : ℕ) (suffix : Word ℕ) : Prop :=
  ∀ x ∈ suffix, x < lo ∨ hi ≤ x

/-- Every letter of `cword M l suffix` is the marker, a data letter, or a
frame letter. -/
theorem mem_cword {M : ℕ} {l : List ℕ} {suffix : Word ℕ} :
    ∀ x ∈ cword M l suffix,
      x = M ∨ x = stick ∨ x = sep ∨ x = bnd ∨ x ∈ suffix := by
  intro x hx
  simp only [cword, List.mem_append, List.mem_cons] at hx
  rcases hx with (rfl | hx) | (rfl | hx)
  · exact Or.inl rfl
  · rcases mem_encList hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))

/-! ## The block specification -/

/-- **A compiled block for `f : List.Vector ℕ n →. ℕ`.**

A normal algorithm over the data letters and a private control interval
`[lo, hi)`, whose start marker is `lo` and done marker is `lo + 1`, such
that from the calling-convention word `cword lo v.toList suffix` (for any
frame avoiding the control interval):

* if `y ∈ f v`, the block runs to `cword (lo+1) [y] suffix` — the answer,
  re-encoded, behind the raised done marker, over the untouched frame;
* if the block gets stuck anywhere reachable, `f v` converges — so on a
  divergent input the block never halts.

A third, semantic clause — the **exit characterization** — says the done
marker occurs in a reachable word only if that word *is* the exit for a
genuine value.  Black-box sequencing needs it: a caller's seam rule keys on
the callee's done marker, so it must be impossible for a mid-run word to
carry one.  On a divergent input it also yields that no reachable word
mentions the done marker at all (`f v` has no elements).

The well-formedness fields make the exit word terminal for the block
(`not_applies_done`) and the block inert on words carrying none of its
control letters (`not_applies_of_lhsPinned`) — the facts sequencing
needs. -/
structure MCompiled (n : ℕ) (f : List.Vector ℕ n →. ℕ) : Prop where
  intro ::
  exists_block :
    ∃ (prog : Program ℕ) (lo hi : ℕ),
      dataBound ≤ lo ∧ lo + 2 ≤ hi ∧
      LettersIn lo hi prog ∧
      LhsPinned lo hi prog ∧
      DoneFree (lo + 1) prog ∧
      NonTerminal prog ∧
      (∀ (v : List.Vector ℕ n) (suffix : Word ℕ), FrameOK lo hi suffix →
        (∀ y, y ∈ f v →
          Reaches prog (cword lo v.toList suffix) (cword (lo + 1) [y] suffix)) ∧
        (∀ w, Reaches prog (cword lo v.toList suffix) w → ¬ Applies prog w →
          (f v).Dom) ∧
        (∀ w, Reaches prog (cword lo v.toList suffix) w → (lo + 1) ∈ w →
          ∃ y, y ∈ f v ∧ w = cword (lo + 1) [y] suffix))

/-- `MCompiled n f` transports along pointwise equality of the compiled
function. -/
theorem MCompiled.of_eq {n : ℕ} {f g : List.Vector ℕ n →. ℕ}
    (h : MCompiled n f) (H : ∀ v, f v = g v) : MCompiled n g :=
  (funext H : f = g) ▸ h

/-! ## Consequences of the disciplines -/

/-- A pinned block is inert on any word carrying none of its control
letters. -/
theorem not_applies_of_lhsPinned {lo hi : ℕ} {p : Program ℕ}
    (hpin : LhsPinned lo hi p) {w : Word ℕ}
    (hw : ∀ x ∈ w, ¬ (lo ≤ x ∧ x < hi)) : ¬ Applies p w :=
  not_applies_of_not_mem fun r hr =>
    let ⟨x, hxl, hxi⟩ := hpin r hr
    ⟨x, hxl, fun hxw => hw x hxw hxi⟩

/-- **The exit is terminal.**  At the done word the only control letter
present is the done marker, which no left side mentions, so nothing
applies. -/
theorem not_applies_done {lo hi : ℕ} {p : Program ℕ} (hd : dataBound ≤ lo)
    (hpin : LhsPinned lo hi p) (hdf : DoneFree (lo + 1) p)
    {l : List ℕ} {suffix : Word ℕ} (hs : FrameOK lo hi suffix) :
    ¬ Applies p (cword (lo + 1) l suffix) := by
  apply not_applies_of_not_mem
  intro r hr
  obtain ⟨x, hxl, hx1, hx2⟩ := hpin r hr
  refine ⟨x, hxl, fun hxw => ?_⟩
  rcases mem_cword x hxw with rfl | rfl | rfl | rfl | hxs
  · exact hdf r hr hxl
  · have h0 : stick < dataBound := by decide
    omega
  · have h0 : sep < dataBound := by decide
    omega
  · have h0 : bnd < dataBound := by decide
    omega
  · rcases hs x hxs with h | h <;> omega

/-- The convergent half upgraded to a completed run: the block, run
standalone, outputs the done word. -/
theorem outputs_done {lo hi : ℕ} {p : Program ℕ} (hd : dataBound ≤ lo)
    (hpin : LhsPinned lo hi p) (hdf : DoneFree (lo + 1) p)
    {u : Word ℕ} {l : List ℕ} {suffix : Word ℕ} (hs : FrameOK lo hi suffix)
    (h : Reaches p u (cword (lo + 1) l suffix)) :
    Outputs p u (cword (lo + 1) l suffix) :=
  outputs_of_reaches h (outputs_of_step_halt
    (step_halt_of_not_applies (not_applies_done hd hpin hdf hs)))

/-- Letters of anything a block reaches: from the start word, or data, or
the block's own control interval. -/
theorem reaches_letters {lo hi : ℕ} {p : Program ℕ} (hL : LettersIn lo hi p)
    {u w : Word ℕ} (h : Reaches p u w) :
    ∀ x ∈ w, x ∈ u ∨ x < dataBound ∨ (lo ≤ x ∧ x < hi) := by
  intro x hx
  rcases mem_of_reaches h x hx with hu | ⟨r, hr, hxr⟩
  · exact Or.inl hu
  · exact Or.inr ((hL r hr).2 x hxr)

/-- No letter of `cword M l suffix` lies in `[lo', hi')`, provided the
marker does not, and the frame does not. -/
theorem cword_avoids {M lo' hi' : ℕ} (hd : dataBound ≤ lo')
    (hM : ¬ (lo' ≤ M ∧ M < hi')) {l : List ℕ} {suffix : Word ℕ}
    (hsuf : ∀ x ∈ suffix, ¬ (lo' ≤ x ∧ x < hi')) :
    ∀ x ∈ cword M l suffix, ¬ (lo' ≤ x ∧ x < hi') := by
  intro x hx hxi
  have h0 : stick < dataBound := by decide
  have h1 : sep < dataBound := by decide
  have h2 : bnd < dataBound := by decide
  rcases mem_cword x hx with rfl | rfl | rfl | rfl | hxs
  · exact hM hxi
  · omega
  · omega
  · omega
  · exact hsuf x hxs hxi

/-- **Interval embedding.**  A block's run lifts into `P ++ prog ++ S` when
the earlier program `P` is pinned in an interval disjoint from the block's
interval and absent from the start word.  The Markov analogue of the
register substrate's `reaches_embed`: the suffix `S` costs nothing (the
running block has priority over it), and the prefix `P` is inert because
everything the block can write stays in data letters and its own
interval. -/
theorem reaches_embed_interval {P prog S : Program ℕ} {lo hi lo' hi' : ℕ}
    (hP : LhsPinned lo' hi' P) (hd : dataBound ≤ lo')
    (hL : LettersIn lo hi prog) (hdisj : hi' ≤ lo ∨ hi ≤ lo')
    {u v : Word ℕ} (hu : ∀ x ∈ u, ¬ (lo' ≤ x ∧ x < hi'))
    (h : Reaches prog u v) : Reaches (P ++ prog ++ S) u v := by
  have h1 : Reaches (P ++ prog) u v := by
    refine reaches_append_right_of_inert (fun w hw => ?_) h
    refine not_applies_of_lhsPinned hP fun x hx hxi => ?_
    rcases reaches_letters hL hw x hx with hxu | hxd | hxint
    · exact hu x hxu hxi
    · omega
    · rcases hdisj with hji | hji <;> omega
  exact reaches_append_left (q := S) h1

/-! ## The `zero` leaf: non-vacuity of the specification -/

/-- The compiled block for the constant-zero function of arity `0`: one
rule replacing the start marker by the done marker and the encoding of
`[0]`. -/
def zeroProg : Program ℕ := [⟨[3], [4, sep], false⟩]

theorem mcompiled_zero : MCompiled 0 (fun _ => Part.some 0) := by
  refine ⟨zeroProg, 3, 5, le_refl _, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_singleton.mp hr with rfl
    constructor
    · intro x hx
      rcases List.mem_singleton.mp hx with rfl
      right; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · right; omega
      · rcases List.mem_singleton.mp hx with rfl
        left; decide
  · intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact ⟨3, by simp, by omega⟩
  · intro r hr
    rcases List.mem_singleton.mp hr with rfl
    simp
  · intro r hr
    rcases List.mem_singleton.mp hr with rfl
    rfl
  · intro v suffix hs
    obtain ⟨l, hl⟩ := v
    cases l with
    | cons a l => simp at hl
    | nil =>
      have hstep : step zeroProg (cword 3 [] suffix)
          = .next (cword 4 [0] suffix) := rfl
      have hstuck : ¬ Applies zeroProg (cword 4 [0] suffix) := by
        apply not_applies_of_not_mem
        intro r hr
        rcases List.mem_singleton.mp hr with rfl
        refine ⟨3, by simp, fun h3 => ?_⟩
        rcases mem_cword _ h3 with h | h | h | h | h
        · omega
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rcases hs _ h with h' | h' <;> omega
      have hreach : ∀ w, Reaches zeroProg (cword 3 [] suffix) w →
          w = cword 3 [] suffix ∨ w = cword 4 [0] suffix := by
        intro w h
        cases h with
        | refl => exact Or.inl rfl
        | head hs' hrec =>
          have e := StepResult.next.inj (hstep.symm.trans hs')
          subst e
          exact Or.inr (reaches_of_stuck (step_halt_of_not_applies hstuck) hrec)
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [Part.mem_some_iff] at hy
        subst hy
        exact Reaches.single hstep
      · intro w _ _
        trivial
      · intro w hw hdone
        rcases hreach w hw with rfl | rfl
        · exfalso
          rcases mem_cword _ hdone with h | h | h | h | h
          · omega
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · rcases hs _ h with h' | h' <;> omega
        · exact ⟨0, Part.mem_some_iff.mpr rfl, rfl⟩

end Detlovs

end ComputabilityEquivalence
