import ComputabilityEquivalence.Models.Markov
import ComputabilityEquivalence.Models.MarkovFrame
import ComputabilityEquivalence.Models.MarkovPosition
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.Prod

/-!
# `TM0 → Markov`: simulating a Post–Turing machine by a normal algorithm

This is the only mathematically novel step in `Partrec → Markov`; the chain
`Partrec → TM2 → TM1 → TM0` is already proved in Mathlib at `eval` level
(`PartrecToTM2.tr_eval`, `TM2to1.tr_eval`, `TM1to0.tr_eval`).

A TM0 machine is `M : Λ → Γ → Option (Λ × Stmt Γ)` with atomic statements
`move d` / `write a`, operating on a `Tape Γ` (`head`, semi-infinite `left`
and `right` as `ListBlank Γ`).  We simulate it by a normal algorithm over a
finite alphabet that carries the tape symbols `Γ`, one control letter per
state `q : Λ` (placed immediately left of the head symbol), and blank/end
sentinels.  Each table entry `M q s` becomes a small production family.

## Step 1 (this commit): the alphabet

We build the simulation over the alphabet `Sym Γ Λ`.  Later commits add the
configuration encoding, the per-instruction productions, and the one-step
correctness lemmas, then compose with the Mathlib chain.
-/

namespace ComputabilityEquivalence.MarkovTM0

open Turing
open ComputabilityEquivalence.Markov

variable (Γ : Type) (Λ : Type)

/-- The Markov alphabet for simulating a TM0 machine with tape symbols `Γ`
and states `Λ`:

* `sym a` — a tape cell holding `a : Γ`;
* `state q` — the "machine is in state `q`, head is on the cell to the right"
  control marker, sitting immediately left of the head symbol;
* `blank` — an explicit blank cell (the semi-infinite tape's default),
  written out to whatever finite extent a run needs;
* `end_` — the left/right end sentinel bounding the written portion. -/
inductive Sym where
  | sym : Γ → Sym
  | state : Λ → Sym
  | blank : Sym
  | end_ : Sym
  deriving DecidableEq

variable {Γ Λ}

/-! ## Step 2: configuration encoding

A TM0 tape `Tape Γ` is a pair of semi-infinite `ListBlank`s around a head
symbol.  We encode a configuration presented by finite list representatives
`L R : List Γ` for the left and (inclusive-tail) right, together with the
state `q`.  Concretely the tape is `Tape.mk₂ L R` and the word is

  `end_ :: (L.reverse.map sym) ++ state q :: (R.map sym) ++ [end_]`

where `L.head?` is the cell just left of the head and `R.head?` is the head
symbol (so `state q` sits immediately left of the head cell).  Blanks are
`sym default`; the semi-infinite blank tail beyond each `end_` is *not*
represented — it is materialised one cell at a time by the extension
productions when the head reaches an `end_`.  Working with list
representatives (rather than the `ListBlank` quotient directly) keeps the
encoding a genuine function into `Word (Sym Γ Λ)`; every configuration
reachable from `init l = ⟨default, Tape.mk₂ [] l⟩` has such representatives. -/

variable [Inhabited Γ]

/-- Encode a left-list, state, right-list triple as a Markov word. -/
def encodeLSR (L : List Γ) (q : Λ) (R : List Γ) : Word (Sym Γ Λ) :=
  Sym.end_ :: (L.reverse.map Sym.sym ++ Sym.state q :: (R.map Sym.sym ++ [Sym.end_]))

/-- Encode a configuration given by list representatives `L`, `R` and state
`q` (tape `Tape.mk₂ L R`). -/
def encodeCfg (q : Λ) (L R : List Γ) : Word (Sym Γ Λ) := encodeLSR L q R

/-! ## Step 3: the production families

For a machine `M`, each defined table entry `M q s = some (q', act)` becomes a
production keyed on the pattern "`state q` immediately left of `sym s`":

* `write a`  : `[state q, sym s] → [state q', sym a]`.
* `move right`: `[state q, sym s] → [sym s, state q']` — the state marker hops
  right over the symbol it just read, landing left of the next cell.
* `move left` (interior): `[sym x, state q, sym s] → [state q', sym x, sym s]`
  for each `x : Γ` — the marker hops left over its left neighbour `x`.
* `move left` (left boundary): `[end_, state q, sym s]
    → [end_, sym default, state q', sym s]` — no left neighbour, so a blank is
  materialised and the marker lands on it.

A separate right-boundary family, keyed on `[state q, end_]`, materialises a
blank when the head marker reaches the right sentinel:

* `[state q, end_] → [state q, sym default, end_]`.

Order: writes, then move-right, then interior move-left, then boundary
move-left, then right blank-extension.  Because the table value at `(q,s)` is
unique, at most one of the first four families has a production for a given
`(q,s)`, and the blank-extension only matches when `state q` is followed by
`end_` (head reading past the written tape).  A halting entry
(`M q s = none`) yields no production, so that word is terminal — matching
`step M = none`. -/

variable [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]

/-- A non-terminal rewrite rule. -/
private def mk (l r : Word (Sym Γ Λ)) : Rule (Sym Γ Λ) := ⟨l, r, false⟩

/-- Productions for a single defined table entry `M q s = some (q', act)`.
Returns the list of rules (a singleton, except interior move-left which adds
one rule per tape symbol). -/
noncomputable def entryProds (q : Λ) (s : Γ) : Λ × TM0.Stmt Γ → List (Rule (Sym Γ Λ))
  | (q', .write a) => [mk [Sym.state q, Sym.sym s] [Sym.state q', Sym.sym a]]
  | (q', .move Dir.right) => [mk [Sym.state q, Sym.sym s] [Sym.sym s, Sym.state q']]
  | (q', .move Dir.left) =>
      (Finset.univ.toList.map fun x : Γ =>
        mk [Sym.sym x, Sym.state q, Sym.sym s]
           [Sym.state q', Sym.sym x, Sym.sym s]) ++
      [mk [Sym.end_, Sym.state q, Sym.sym s]
          [Sym.end_, Sym.state q', Sym.sym default, Sym.sym s]]

/-- All step productions, enumerated over `(q, s) : Λ × Γ`. -/
noncomputable def stepProds (M : TM0.Machine Γ Λ) : List (Rule (Sym Γ Λ)) :=
  (Finset.univ (α := Λ × Γ)).toList.flatMap fun p =>
    match M p.1 p.2 with
    | none => []
    | some v => entryProds p.1 p.2 v

/-- Right blank-extension productions, one per state. -/
noncomputable def blankProds : List (Rule (Sym Γ Λ)) :=
  Finset.univ.toList.map fun q : Λ =>
    mk [Sym.state q, Sym.end_] [Sym.state q, Sym.sym default, Sym.end_]

/-- The full normal algorithm simulating `M`. -/
noncomputable def sim (M : TM0.Machine Γ Λ) : Program (Sym Γ Λ) := stepProds M ++ blankProds

/-! ## Step 4: one-step simulation (write case)

The heart of the simulation.  We show that when `M q s = some (q', .write a)`,
one `step` of `sim M` rewrites `encodeCfg q L (s :: R')` to
`encodeCfg q' L (a :: R')`.

The argument rests on a *uniqueness* fact: the encoded word contains the
letter `state q` exactly once, immediately followed by `sym s`.  Every
production of `sim M` has some `state q₂` in its left side; if `q₂ ≠ q` the
rule is inert (that letter is absent), and the `(q,s)`-write rule is the one
whose prefix actually matches.  We package the non-interference through
`step`'s program-order scan. -/

/-- `state` letters occurring in an encoded word: only `state q`. -/
theorem state_mem_encode {L : List Γ} {q : Λ} {R : List Γ} {q₂ : Λ}
    (h : Sym.state q₂ ∈ encodeCfg q L R) : q₂ = q := by
  unfold encodeCfg encodeLSR at h
  simp only [List.mem_cons, List.mem_append, List.mem_map] at h
  rcases h with h | h | h | h
  · exact absurd h (by simp)
  · obtain ⟨x, _, hx⟩ := h; exact absurd hx (by simp)
  · exact (Sym.state.injEq .. ).mp h
  · rcases h with ⟨x, _, hx⟩ | h
    · exact absurd hx (by simp)
    · exact absurd h (by simp)

/-- The encoded word, split at the state marker: everything left of `state q`
is `end_ :: L.reverse.map sym`, which does not contain `state q`. -/
theorem encode_split (L : List Γ) (q : Λ) (R : List Γ) :
    encodeCfg q L R
      = (Sym.end_ :: L.reverse.map Sym.sym) ++
          (Sym.state q :: (R.map Sym.sym ++ [Sym.end_])) := by
  unfold encodeCfg encodeLSR; simp

/-- `state q` does not occur in the left part `end_ :: L.reverse.map sym`. -/
theorem state_notin_left (L : List Γ) (q : Λ) :
    Sym.state q ∉ (Sym.end_ :: L.reverse.map Sym.sym) := by
  simp only [List.mem_cons, List.mem_map]
  rintro (h | ⟨x, _, hx⟩)
  · exact absurd h (by simp)
  · exact absurd hx (by simp)

/-- One `step` of the write production, in isolation: the rule
`[state q, sym s] → [state q', sym a]` rewrites the encoded word by changing
the state marker and the head symbol.  (Reasoning at the `rewriteFirst?`
level; the program-order scan is handled by the caller.) -/
theorem write_rewriteFirst (L : List Γ) (q q' : Λ) (s a : Γ) (R' : List Γ) :
    rewriteFirst? [Sym.state q, Sym.sym s] [Sym.state q', Sym.sym a]
        (encodeCfg q L (s :: R'))
      = some (encodeCfg q' L (a :: R')) := by
  have hL := state_notin_left L q
  have hrest : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by
    intro hmem
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hmem
    rcases hmem with h | ⟨x, _, hx⟩ | h
    · exact absurd h (by simp)
    · exact absurd hx (by simp)
    · exact absurd h (by simp)
  have hinner : rewriteFirst? [Sym.state q, Sym.sym s]
      [Sym.state q', Sym.sym a]
      (Sym.state q :: (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])))
      = some (Sym.state q' :: Sym.sym a :: (R'.map Sym.sym ++ [Sym.end_])) := by
    rw [rewriteFirst?_anchor [Sym.sym s] [Sym.state q', Sym.sym a] hrest]
    simp [startsWith]
  rw [show encodeCfg q L (s :: R')
        = (Sym.end_ :: L.reverse.map Sym.sym) ++
            (Sym.state q :: (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) by
      unfold encodeCfg encodeLSR; simp]
  rw [rewriteFirst?_skip [Sym.sym s]
        [Sym.state q', Sym.sym a] (Sym.end_ :: L.reverse.map Sym.sym) hL]
  rw [hinner]
  simp only [Option.map_some]
  unfold encodeCfg encodeLSR; simp

/-! ### move-right (into a written cell)

Production `[state q, sym s] → [sym s, state q']`.  When the right list is
non-empty (`R = t :: R''`), the head moves onto the written cell `t`; the
symbol `s` joins the left list and the marker lands left of `t`. -/

theorem moveRight_rewriteFirst (L : List Γ) (q q' : Λ) (s t : Γ)
    (R'' : List Γ) :
    rewriteFirst? [Sym.state q, Sym.sym s] [Sym.sym s, Sym.state q']
        (encodeCfg q L (s :: t :: R''))
      = some (encodeCfg q' (s :: L) (t :: R'')) := by
  have hL := state_notin_left L q
  have hrest : Sym.state q ∉
      (Sym.sym s :: (Sym.sym t :: R''.map Sym.sym ++ [Sym.end_])) := by
    simp
  have hinner : rewriteFirst? [Sym.state q, Sym.sym s]
      [Sym.sym s, Sym.state q']
      (Sym.state q :: (Sym.sym s :: (Sym.sym t :: R''.map Sym.sym ++ [Sym.end_])))
      = some (Sym.sym s :: Sym.state q' ::
          (Sym.sym t :: R''.map Sym.sym ++ [Sym.end_])) := by
    rw [rewriteFirst?_anchor [Sym.sym s] [Sym.sym s, Sym.state q'] hrest]
    simp [startsWith]
  rw [show encodeCfg q L (s :: t :: R'')
        = (Sym.end_ :: L.reverse.map Sym.sym) ++
            (Sym.state q :: (Sym.sym s ::
              (Sym.sym t :: R''.map Sym.sym ++ [Sym.end_]))) by
      unfold encodeCfg encodeLSR; simp]
  rw [rewriteFirst?_skip [Sym.sym s]
        [Sym.sym s, Sym.state q'] (Sym.end_ :: L.reverse.map Sym.sym) hL]
  rw [hinner]
  simp only [Option.map_some]
  unfold encodeCfg encodeLSR
  simp [List.reverse_cons]

/-! ### move-left (interior)

Production `[sym x, state q, sym s] → [state q', sym x, sym s]` where `x` is
the left-neighbour.  Uses `rewriteFirst?_pre1`: the *second* lhs letter
`state q` is the unique marker, so no spurious earlier `sym x` can anchor a
match. -/

theorem moveLeft_interior_rewriteFirst (L' : List Γ) (q q' : Λ) (x s : Γ)
    (R' : List Γ) :
    rewriteFirst? [Sym.sym x, Sym.state q, Sym.sym s]
        [Sym.state q', Sym.sym x, Sym.sym s]
        (encodeCfg q (x :: L') (s :: R'))
      = some (encodeCfg q' L' (x :: s :: R')) := by
  have hLw : Sym.state q ∉ (Sym.end_ :: L'.reverse.map Sym.sym) :=
    state_notin_left L' q
  have hRw : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by simp
  have hword : encodeCfg q (x :: L') (s :: R')
      = (Sym.end_ :: L'.reverse.map Sym.sym) ++
          (Sym.sym x :: Sym.state q ::
            (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
    unfold encodeCfg encodeLSR
    simp [List.reverse_cons]
  rw [hword, rewriteFirst?_pre1 [Sym.sym s] [Sym.state q', Sym.sym x, Sym.sym s]
      (M := Sym.state q) (a := Sym.sym x) (b := Sym.sym x)
      (by simp) (by simp) _ _ hLw hRw]
  rw [if_pos ⟨rfl, by simp [startsWith]⟩]
  unfold encodeCfg encodeLSR
  simp [List.reverse_cons, List.drop]

/-! ### blank extension (right boundary)

Production `[state q, end_] → [state q, sym default, end_]`.  Fires when the
head marker is immediately left of the right sentinel — i.e. the right list is
empty, so the head is reading a blank that has not yet been materialised.
Materialising it as `sym default` lets the actual `(q, default)` production
act on the next step. -/

theorem blank_rewriteFirst (L : List Γ) (q : Λ) :
    rewriteFirst? [Sym.state q, Sym.end_]
        [Sym.state q, Sym.sym (default : Γ), Sym.end_]
        (encodeCfg q L [])
      = some (encodeCfg q L [(default : Γ)]) := by
  have hL := state_notin_left L q
  have hrest : Sym.state q ∉ ([Sym.end_] : Word (Sym Γ Λ)) := by simp
  have hinner : rewriteFirst? [Sym.state q, Sym.end_]
      [Sym.state q, Sym.sym (default : Γ), Sym.end_]
      (Sym.state q :: [Sym.end_])
      = some (Sym.state q :: Sym.sym (default : Γ) :: [Sym.end_]) := by
    rw [rewriteFirst?_anchor [Sym.end_]
        [Sym.state q, Sym.sym (default : Γ), Sym.end_] hrest]
    simp [startsWith]
  rw [show encodeCfg q L []
        = (Sym.end_ :: L.reverse.map Sym.sym) ++
            (Sym.state q :: [Sym.end_]) by
      unfold encodeCfg encodeLSR; simp]
  rw [rewriteFirst?_skip [Sym.end_]
        [Sym.state q, Sym.sym (default : Γ), Sym.end_]
        (Sym.end_ :: L.reverse.map Sym.sym) hL]
  rw [hinner]
  simp only [Option.map_some]
  unfold encodeCfg encodeLSR
  simp

/-! ### move-left (left boundary)

Production `[end_, state q, sym s] → [end_, state q', sym default, sym s]`.
Fires when the head is on the leftmost written cell and moves left: there is
no left neighbour, so a blank is materialised and the marker lands on it
(hence `state q'` sits immediately left of the new head symbol `sym default`).
Uses `rewriteFirst?_pre1` with `state q` as the unique 2nd-letter anchor and
`end_` as the (matching) first letter. -/

theorem moveLeft_boundary_rewriteFirst (q q' : Λ) (s : Γ) (R' : List Γ) :
    rewriteFirst? [Sym.end_, Sym.state q, Sym.sym s]
        [Sym.end_, Sym.state q', Sym.sym (default : Γ), Sym.sym s]
        (encodeCfg q [] (s :: R'))
      = some (encodeCfg q' [] ((default : Γ) :: s :: R')) := by
  have hLw : Sym.state q ∉ ([] : Word (Sym Γ Λ)) := by simp
  have hRw : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by simp
  have hword : encodeCfg q [] (s :: R')
      = ([] : Word (Sym Γ Λ)) ++
          (Sym.end_ :: Sym.state q ::
            (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
    unfold encodeCfg encodeLSR; simp
  rw [hword, rewriteFirst?_pre1 [Sym.sym s]
      [Sym.end_, Sym.state q', Sym.sym (default : Γ), Sym.sym s]
      (M := Sym.state q) (a := Sym.end_) (b := Sym.end_)
      (by simp) (by simp) _ _ hLw hRw]
  rw [if_pos ⟨rfl, by simp [startsWith]⟩]
  unfold encodeCfg encodeLSR
  simp [List.drop]

/-! ## Step 5: program-order scan lemmas

`step` applies the first rule (in list order) whose left side occurs.  If
exactly one rule of the program fires on `w`, the scan returns its result
regardless of where the rule sits; if none fires, the word is terminal. -/

/-- If `r₀ ∈ p` fires (non-terminally) and every other rule is inert, the
scan yields `r₀`'s result. -/
theorem step_eq_of_unique {α : Type} [DecidableEq α] {p : Program α}
    {w w' : Word α} {r₀ : Rule α}
    (hmem : r₀ ∈ p) (hr₀ : rewriteFirst? r₀.lhs r₀.rhs w = some w')
    (hterm : r₀.terminal = false)
    (hothers : ∀ r ∈ p, r ≠ r₀ → rewriteFirst? r.lhs r.rhs w = none) :
    step p w = .next w' := by
  induction p with
  | nil => exact absurd hmem (List.not_mem_nil)
  | cons r rs ih =>
      by_cases hr : r = r₀
      · subst hr
        simp only [step, hr₀, hterm, Bool.false_eq_true, if_false]
      · have hnone : rewriteFirst? r.lhs r.rhs w = none :=
          hothers r (List.mem_cons_self ..) hr
        have hmem' : r₀ ∈ rs := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h.symm hr
          · exact h
        simp only [step, hnone]
        exact ih hmem' fun r' hr' hne =>
          hothers r' (List.mem_cons_of_mem _ hr') hne

/-- If no rule fires, the word is terminal. -/
theorem step_eq_halt_of_all_none {α : Type} [DecidableEq α] {p : Program α}
    {w : Word α}
    (hall : ∀ r ∈ p, rewriteFirst? r.lhs r.rhs w = none) :
    step p w = .halt w := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
      have hnone := hall r (List.mem_cons_self ..)
      simp only [step, hnone]
      exact ih fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')

/-! ## Step 6: membership shapes and inertness

To run `step_eq_of_unique` over `sim M`, we characterise its rules and show
every non-matching one is inert on the encoded word.  All rules carry a
`state` letter, so the state-marker uniqueness (`state_mem_encode`) does the
heavy lifting: rules for other states are absent-anchored, and rules for the
current state but the wrong read-symbol fail their prefix test. -/

/-- Membership in `blankProds`: exactly the per-state extension rules. -/
theorem mem_blankProds {r : Rule (Sym Γ Λ)} (hr : r ∈ (blankProds : Program (Sym Γ Λ))) :
    ∃ q₂ : Λ, r = mk [Sym.state q₂, Sym.end_]
        [Sym.state q₂, Sym.sym (default : Γ), Sym.end_] := by
  unfold blankProds at hr
  simp only [List.mem_map] at hr
  obtain ⟨q₂, _, rfl⟩ := hr
  exact ⟨q₂, rfl⟩

/-- Membership in `stepProds`: a rule comes from some defined table entry. -/
theorem mem_stepProds {M : TM0.Machine Γ Λ} {r : Rule (Sym Γ Λ)}
    (hr : r ∈ stepProds M) :
    ∃ q₂ s₂ v, M q₂ s₂ = some v ∧ r ∈ entryProds q₂ s₂ v := by
  unfold stepProds at hr
  simp only [List.mem_flatMap] at hr
  obtain ⟨⟨q₂, s₂⟩, -, hr⟩ := hr
  cases hMv : M q₂ s₂ with
  | none => rw [hMv] at hr; exact absurd hr (List.not_mem_nil)
  | some v => rw [hMv] at hr; exact ⟨q₂, s₂, v, hMv, hr⟩

/-- Shape analysis of a rule from one table entry. -/
theorem entryProds_shape {q₂ : Λ} {s₂ : Γ} {v : Λ × TM0.Stmt Γ}
    {r : Rule (Sym Γ Λ)} (hr : r ∈ entryProds q₂ s₂ v) :
    (∃ q₂' a, v = (q₂', .write a) ∧
      r = mk [Sym.state q₂, Sym.sym s₂] [Sym.state q₂', Sym.sym a]) ∨
    (∃ q₂', v = (q₂', .move .right) ∧
      r = mk [Sym.state q₂, Sym.sym s₂] [Sym.sym s₂, Sym.state q₂']) ∨
    (∃ q₂' x, v = (q₂', .move .left) ∧
      r = mk [Sym.sym x, Sym.state q₂, Sym.sym s₂]
             [Sym.state q₂', Sym.sym x, Sym.sym s₂]) ∨
    (∃ q₂', v = (q₂', .move .left) ∧
      r = mk [Sym.end_, Sym.state q₂, Sym.sym s₂]
             [Sym.end_, Sym.state q₂', Sym.sym (default : Γ), Sym.sym s₂]) := by
  obtain ⟨q₂', act⟩ := v
  cases act with
  | write a =>
      simp only [entryProds, List.mem_cons, List.not_mem_nil, or_false] at hr
      exact Or.inl ⟨q₂', a, rfl, hr⟩
  | move d =>
      cases d with
      | right =>
          simp only [entryProds, List.mem_cons, List.not_mem_nil,
            or_false] at hr
          exact Or.inr (Or.inl ⟨q₂', rfl, hr⟩)
      | left =>
          simp only [entryProds, List.mem_append, List.mem_map,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with ⟨x, -, rfl⟩ | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨q₂', x, rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨q₂', rfl, rfl⟩))

/-- Inertness A: a rule carrying a foreign state letter is inert. -/
theorem none_of_state_absent {q q₂ : Λ} (hne : q₂ ≠ q) {lhs rhs : Word (Sym Γ Λ)}
    (hmem : Sym.state q₂ ∈ lhs) {L R : List Γ} :
    rewriteFirst? lhs rhs (encodeCfg q L R) = none :=
  rewriteFirst?_not_mem rhs hmem _
    (fun h => hne (state_mem_encode h))

/-- Inertness B: `[state q, y]` with `y` differing from the actual head
symbol is inert. -/
theorem pair_none_of_wrong_follower {q : Λ} {y : Sym Γ Λ} {s : Γ}
    (hy : y ≠ Sym.sym s) (rhs : Word (Sym Γ Λ)) (L R' : List Γ) :
    rewriteFirst? [Sym.state q, y] rhs (encodeCfg q L (s :: R')) = none := by
  have hL := state_notin_left L q
  have hrest : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by
    simp
  rw [show encodeCfg q L (s :: R')
        = (Sym.end_ :: L.reverse.map Sym.sym) ++
            (Sym.state q :: (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) by
      unfold encodeCfg encodeLSR; simp]
  rw [rewriteFirst?_skip [y] rhs (Sym.end_ :: L.reverse.map Sym.sym) hL]
  rw [rewriteFirst?_anchor [y] rhs hrest]
  have hsw : startsWith [Sym.state q, y]
      (Sym.state q :: Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) = false := by
    simp [startsWith, hy]
  simp [hsw]

/-- Inertness C: `[x, state q, y]` with `y` differing from the actual head
symbol is inert (regardless of `x`). -/
theorem triple_none_of_wrong_follower {q : Λ} {x y : Sym Γ Λ} {s : Γ}
    (hx : Sym.state q ≠ x) (hy : y ≠ Sym.sym s)
    (rhs : Word (Sym Γ Λ)) (L R' : List Γ) :
    rewriteFirst? [x, Sym.state q, y] rhs (encodeCfg q L (s :: R')) = none := by
  have hRw : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by
    simp
  cases L with
  | nil =>
      have hword : encodeCfg q [] (s :: R')
          = ([] : Word (Sym Γ Λ)) ++
              (Sym.end_ :: Sym.state q ::
                (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
        unfold encodeCfg encodeLSR; simp
      rw [hword, rewriteFirst?_pre1 [y] rhs
          (M := Sym.state q) (a := x) (b := Sym.end_)
          hx (by simp) _ _ (by simp) hRw]
      have hsw : startsWith [y]
          (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) = false := by
        simp [startsWith, hy]
      simp [hsw]
  | cons x₀ L₀ =>
      have hword : encodeCfg q (x₀ :: L₀) (s :: R')
          = (Sym.end_ :: L₀.reverse.map Sym.sym) ++
              (Sym.sym x₀ :: Sym.state q ::
                (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
        unfold encodeCfg encodeLSR
        simp [List.reverse_cons]
      rw [hword, rewriteFirst?_pre1 [y] rhs
          (M := Sym.state q) (a := x) (b := Sym.sym x₀)
          hx (by simp) _ _ (state_notin_left L₀ q) hRw]
      have hsw : startsWith [y]
          (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) = false := by
        simp [startsWith, hy]
      simp [hsw]

/-! ## Step 7: program-level one-step simulation (write case)

Combining the scan lemma with the inertness family: on the encoded
configuration, exactly the production of the current table entry fires. -/

theorem step_sim_write {M : TM0.Machine Γ Λ} {q q' : Λ} {s a : Γ}
    (hM : M q s = some (q', .write a)) (L R' : List Γ) :
    step (sim M) (encodeCfg q L (s :: R'))
      = .next (encodeCfg q' L (a :: R')) := by
  refine step_eq_of_unique
    (r₀ := mk [Sym.state q, Sym.sym s] [Sym.state q', Sym.sym a])
    ?_ (write_rewriteFirst L q q' s a R') rfl ?_
  · -- the write rule is in the program
    unfold sim
    refine List.mem_append_left _ ?_
    unfold stepProds
    simp only [List.mem_flatMap]
    refine ⟨(q, s), by simp, ?_⟩
    rw [hM]
    simp [entryProds, mk]
  · -- every other rule is inert
    intro r hr hne
    unfold sim at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨q₂, s₂, v, hMv, hrv⟩ := mem_stepProds hr
      rcases entryProds_shape hrv with ⟨q₂', a₂, hv, rfl⟩ | ⟨q₂', hv, rfl⟩ |
        ⟨q₂', x, hv, rfl⟩ | ⟨q₂', hv, rfl⟩
      · -- write-shaped rule
        by_cases hq : q₂ = q
        · subst hq
          by_cases hs : s₂ = s
          · subst hs
            rw [hM] at hMv
            rw [hv] at hMv
            injection hMv with h
            injection h with h1 h2
            injection h2 with h3
            subst h1; subst h3
            exact absurd rfl hne
          · exact pair_none_of_wrong_follower
              (fun h => hs (Sym.sym.inj h)) _ L R'
        · exact none_of_state_absent hq (by simp [mk])
      · -- move-right-shaped rule
        by_cases hq : q₂ = q
        · subst hq
          by_cases hs : s₂ = s
          · subst hs
            rw [hM] at hMv
            rw [hv] at hMv
            injection hMv with h
            injection h with h1 h2
            simp at h2
          · exact pair_none_of_wrong_follower
              (fun h => hs (Sym.sym.inj h)) _ L R'
        · exact none_of_state_absent hq (by simp [mk])
      · -- move-left interior-shaped rule
        by_cases hq : q₂ = q
        · subst hq
          by_cases hs : s₂ = s
          · subst hs
            rw [hM] at hMv
            rw [hv] at hMv
            injection hMv with h
            injection h with h1 h2
            simp at h2
          · exact triple_none_of_wrong_follower (by simp)
              (fun h => hs (Sym.sym.inj h)) _ L R'
        · exact none_of_state_absent hq (by simp [mk])
      · -- move-left boundary-shaped rule
        by_cases hq : q₂ = q
        · subst hq
          by_cases hs : s₂ = s
          · subst hs
            rw [hM] at hMv
            rw [hv] at hMv
            injection hMv with h
            injection h with h1 h2
            simp at h2
          · exact triple_none_of_wrong_follower (by simp)
              (fun h => hs (Sym.sym.inj h)) _ L R'
        · exact none_of_state_absent hq (by simp [mk])
    · -- blank-extension rule
      obtain ⟨q₂, rfl⟩ := mem_blankProds hr
      by_cases hq : q₂ = q
      · subst hq
        exact pair_none_of_wrong_follower (by simp) _ L R'
      · exact none_of_state_absent hq (by simp [mk])

/-! ## Step 6: shape characterization of `sim M`'s rules

Every rule of `sim M` is one of five explicit shapes, each carrying its
table-entry provenance.  This is the case split the inertness argument runs
on: shapes with `state q₂` for `q₂ ≠ q` are inert because the letter is
absent; shapes with `state q` but the wrong follower/left-neighbour are inert
by the positioning lemmas. -/

theorem mem_sim_shape {M : TM0.Machine Γ Λ} {r : Rule (Sym Γ Λ)}
    (hr : r ∈ sim M) :
    (∃ q₂ s₂ q₂' a, M q₂ s₂ = some (q₂', .write a) ∧
        r = mk [Sym.state q₂, Sym.sym s₂] [Sym.state q₂', Sym.sym a]) ∨
    (∃ q₂ s₂ q₂', M q₂ s₂ = some (q₂', .move Dir.right) ∧
        r = mk [Sym.state q₂, Sym.sym s₂] [Sym.sym s₂, Sym.state q₂']) ∨
    (∃ q₂ s₂ q₂' x, M q₂ s₂ = some (q₂', .move Dir.left) ∧
        r = mk [Sym.sym x, Sym.state q₂, Sym.sym s₂]
               [Sym.state q₂', Sym.sym x, Sym.sym s₂]) ∨
    (∃ q₂ s₂ q₂', M q₂ s₂ = some (q₂', .move Dir.left) ∧
        r = mk [Sym.end_, Sym.state q₂, Sym.sym s₂]
               [Sym.end_, Sym.state q₂', Sym.sym (default : Γ), Sym.sym s₂]) ∨
    (∃ q₂, r = mk [Sym.state q₂, Sym.end_]
               [Sym.state q₂, Sym.sym (default : Γ), Sym.end_]) := by
  unfold sim stepProds blankProds at hr
  rcases List.mem_append.mp hr with hr | hr
  · -- a step production
    rcases List.mem_flatMap.mp hr with ⟨pr, _, hin⟩
    obtain ⟨q₂, s₂⟩ := pr
    revert hin
    rcases hM : M q₂ s₂ with _ | ⟨q₂', act⟩
    · intro hin; exact absurd hin (List.not_mem_nil)
    · intro hin
      unfold entryProds at hin
      rcases act with d | a
      · rcases d with _ | _
        · -- move left: interior family or boundary singleton
          rcases List.mem_append.mp hin with hin | hin
          · rcases List.mem_map.mp hin with ⟨x, _, rfl⟩
            exact Or.inr (Or.inr (Or.inl ⟨q₂, s₂, q₂', x, hM, rfl⟩))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q₂, s₂, q₂', hM, hin⟩)))
        · -- move right
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
          exact Or.inr (Or.inl ⟨q₂, s₂, q₂', hM, hin⟩)
      · -- write
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
        exact Or.inl ⟨q₂, s₂, q₂', a, hM, hin⟩
  · -- a blank production
    rcases List.mem_map.mp hr with ⟨q₂, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q₂, rfl⟩)))

/-! ## Step 7: `step`-level write simulation -/

/-- A width-2 rule `state q :: c :: rest` with `c ≠ sym s` is inert. -/
theorem inert_wf {L : List Γ} {q : Λ} {s : Γ} {R' : List Γ}
    {c : Sym Γ Λ} (hc : c ≠ Sym.sym s) (rest rhs : Word (Sym Γ Λ)) :
    rewriteFirst? (Sym.state q :: c :: rest) rhs (encodeCfg q L (s :: R'))
      = none := by
  have hL := state_notin_left L q
  have hword : encodeCfg q L (s :: R')
      = (Sym.end_ :: L.reverse.map Sym.sym) ++
          (Sym.state q :: (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
    unfold encodeCfg encodeLSR; simp
  have hrest : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by
    simp
  rw [hword, rewriteFirst?_skip (c :: rest) rhs
      (Sym.end_ :: L.reverse.map Sym.sym) hL,
    rewriteFirst?_anchor (c :: rest) rhs hrest]
  have hsw : startsWith (Sym.state q :: c :: rest)
      (Sym.state q :: Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) = false := by
    show (decide (Sym.state q = Sym.state q) &&
      startsWith (c :: rest)
        (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) = false
    rw [show startsWith (c :: rest)
          (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))
        = (decide (c = Sym.sym s) && startsWith rest
            (R'.map Sym.sym ++ [Sym.end_])) from rfl, decide_eq_false hc]
    simp
  rw [hsw]; simp

/-- A width-3 rule `d :: state q :: sym s₂ :: rest` with `s₂ ≠ s` is inert for
*any* left context: `pre1` positions on `state q`, then the follower test
`sym s₂ = sym s` fails.  We split on whether the encoded left part is empty
(`d`'s slot is `end_`) or headed by a `sym`. -/
theorem inert_wf3 {L : List Γ} {q : Λ} {d : Sym Γ Λ} {s s₂ : Γ} {R' : List Γ}
    (hd : Sym.state q ≠ d) (hs : s₂ ≠ s) (rhs : Word (Sym Γ Λ)) :
    rewriteFirst? [d, Sym.state q, Sym.sym s₂] rhs (encodeCfg q L (s :: R'))
      = none := by
  have hRw : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by
    simp
  -- left context list (all `sym`, prefixed by `end_`), with `d`'s slot = its head
  cases L with
  | nil =>
    have hword : encodeCfg q [] (s :: R')
        = ([] : Word (Sym Γ Λ)) ++
            (Sym.end_ :: Sym.state q ::
              (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
      unfold encodeCfg encodeLSR; simp
    rw [hword, rewriteFirst?_pre1 [Sym.sym s₂] rhs
        (M := Sym.state q) (a := d) (b := Sym.end_)
        hd (by simp) _ _ (by simp) hRw]
    rw [if_neg]; rintro ⟨-, hstart⟩
    rw [show startsWith [Sym.sym s₂]
          (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))
        = (decide (Sym.sym s₂ = Sym.sym s) && startsWith
            ([] : Word (Sym Γ Λ)) (R'.map Sym.sym ++ [Sym.end_])) from rfl,
      decide_eq_false (by simp [hs])] at hstart
    simp at hstart
  | cons x L' =>
    have hword : encodeCfg q (x :: L') (s :: R')
        = (Sym.end_ :: L'.reverse.map Sym.sym) ++
            (Sym.sym x :: Sym.state q ::
              (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
      unfold encodeCfg encodeLSR; simp [List.reverse_cons]
    rw [hword, rewriteFirst?_pre1 [Sym.sym s₂] rhs
        (M := Sym.state q) (a := d) (b := Sym.sym x)
        hd (by simp) _ _ (state_notin_left L' q) hRw]
    rw [if_neg]; rintro ⟨-, hstart⟩
    rw [show startsWith [Sym.sym s₂]
          (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))
        = (decide (Sym.sym s₂ = Sym.sym s) && startsWith
            ([] : Word (Sym Γ Λ)) (R'.map Sym.sym ++ [Sym.end_])) from rfl,
      decide_eq_false (by simp [hs])] at hstart
    simp at hstart

theorem step_write (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ) (s a : Γ)
    (R' : List Γ) (hM : M q s = some (q', .write a)) :
    step (sim M) (encodeCfg q L (s :: R'))
      = .next (encodeCfg q' L (a :: R')) := by
  set w := encodeCfg q L (s :: R') with hw
  set r₀ : Rule (Sym Γ Λ) :=
    mk [Sym.state q, Sym.sym s] [Sym.state q', Sym.sym a] with hr₀def
  have hr₀mem : r₀ ∈ sim M := by
    unfold sim stepProds
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(q, s),
      Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩)
    rw [hM]; unfold entryProds; simp [hr₀def, mk]
  have hfires : rewriteFirst? r₀.lhs r₀.rhs w
      = some (encodeCfg q' L (a :: R')) := by
    rw [hr₀def]; exact write_rewriteFirst L q q' s a R'
  refine step_eq_of_unique hr₀mem hfires (by rw [hr₀def]; rfl) ?_
  intro r hr hne
  have habs : ∀ q₂ : Λ, q₂ ≠ q → Sym.state q₂ ∉ w := by
    intro q₂ hq₂ hmem; exact hq₂ (state_mem_encode (hw ▸ hmem))
  rcases mem_sim_shape hr with
    ⟨q₂, s₂, q₂', b, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ |
    ⟨q₂, s₂, q₂', x, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ | ⟨q₂, rfl⟩
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; cases hMe; exact absurd rfl hne
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf3 (d := Sym.sym x) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.sym x, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf3 (d := Sym.end_) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.end_, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]; exact inert_wf (c := Sym.end_) (by simp) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.end_])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)

/-! ## Step 8: `step`-level move-right, blank, move-left simulations

Same skeleton as `step_write`: the fired rule is a member of `sim M`, it
rewrites via the corresponding `rewriteFirst?` lemma, and every other rule is
inert.  The inertness case split is identical (via `mem_sim_shape`); only the
"same `(q,s)`, correct action" branch differs, matching the table value. -/

theorem step_moveRight (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ) (s t : Γ)
    (R'' : List Γ) (hM : M q s = some (q', .move Dir.right)) :
    step (sim M) (encodeCfg q L (s :: t :: R''))
      = .next (encodeCfg q' (s :: L) (t :: R'')) := by
  set w := encodeCfg q L (s :: t :: R'') with hw
  set r₀ : Rule (Sym Γ Λ) :=
    mk [Sym.state q, Sym.sym s] [Sym.sym s, Sym.state q'] with hr₀def
  have hr₀mem : r₀ ∈ sim M := by
    unfold sim stepProds
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(q, s),
      Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩)
    rw [hM]; unfold entryProds; simp [hr₀def, mk]
  have hfires : rewriteFirst? r₀.lhs r₀.rhs w
      = some (encodeCfg q' (s :: L) (t :: R'')) := by
    rw [hr₀def]; exact moveRight_rewriteFirst L q q' s t R''
  refine step_eq_of_unique hr₀mem hfires (by rw [hr₀def]; rfl) ?_
  intro r hr hne
  have habs : ∀ q₂ : Λ, q₂ ≠ q → Sym.state q₂ ∉ w := by
    intro q₂ hq₂ hmem; exact hq₂ (state_mem_encode (hw ▸ hmem))
  rcases mem_sim_shape hr with
    ⟨q₂, s₂, q₂', b, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ |
    ⟨q₂, s₂, q₂', x, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ | ⟨q₂, rfl⟩
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; cases hMe; exact absurd rfl hne
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf3 (d := Sym.sym x) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.sym x, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf3 (d := Sym.end_) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.end_, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]
      exact inert_wf (c := Sym.end_) (by simp) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.end_])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)

/-- A width-3 rule `[d, state q, sym s]` whose left letter `d` differs from
the word's actual left neighbour `sym x` is inert (interior config): `pre1`
positions on `state q`, and the first-letter test `d = sym x` fails. -/
theorem inert_ml_wrongleft {L' : List Γ} {q : Λ} {x s : Γ} {R' : List Γ}
    {d : Sym Γ Λ} (hstate : Sym.state q ≠ d) (hd : d ≠ Sym.sym x)
    (rhs : Word (Sym Γ Λ)) :
    rewriteFirst? [d, Sym.state q, Sym.sym s] rhs
        (encodeCfg q (x :: L') (s :: R')) = none := by
  have hRw : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by
    simp
  have hword : encodeCfg q (x :: L') (s :: R')
      = (Sym.end_ :: L'.reverse.map Sym.sym) ++
          (Sym.sym x :: Sym.state q ::
            (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
    unfold encodeCfg encodeLSR; simp [List.reverse_cons]
  rw [hword, rewriteFirst?_pre1 [Sym.sym s] rhs
      (M := Sym.state q) (a := d) (b := Sym.sym x)
      hstate (by simp) _ _ (state_notin_left L' q) hRw]
  rw [if_neg]
  rintro ⟨heq, -⟩
  exact hd heq

theorem step_moveLeft_interior (M : TM0.Machine Γ Λ) (L' : List Γ)
    (q q' : Λ) (x s : Γ) (R' : List Γ)
    (hM : M q s = some (q', .move Dir.left)) :
    step (sim M) (encodeCfg q (x :: L') (s :: R'))
      = .next (encodeCfg q' L' (x :: s :: R')) := by
  set w := encodeCfg q (x :: L') (s :: R') with hw
  set r₀ : Rule (Sym Γ Λ) :=
    mk [Sym.sym x, Sym.state q, Sym.sym s]
       [Sym.state q', Sym.sym x, Sym.sym s] with hr₀def
  have hr₀mem : r₀ ∈ sim M := by
    unfold sim stepProds
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(q, s),
      Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩)
    rw [hM]; unfold entryProds
    refine List.mem_append_left _ (List.mem_map.mpr ⟨x,
      Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩)
    simp [hr₀def, mk]
  have hfires : rewriteFirst? r₀.lhs r₀.rhs w
      = some (encodeCfg q' L' (x :: s :: R')) := by
    rw [hr₀def]; exact moveLeft_interior_rewriteFirst L' q q' x s R'
  refine step_eq_of_unique hr₀mem hfires (by rw [hr₀def]; rfl) ?_
  intro r hr hne
  have habs : ∀ q₂ : Λ, q₂ ≠ q → Sym.state q₂ ∉ w := by
    intro q₂ hq₂ hmem; exact hq₂ (state_mem_encode (hw ▸ hmem))
  rcases mem_sim_shape hr with
    ⟨q₂, s₂, q₂', b, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ |
    ⟨q₂, s₂, q₂', y, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ | ⟨q₂, rfl⟩
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs
        -- same (q,s) move-left interior: either same neighbour y=x (=r₀) or not
        by_cases hxy : y = x
        · subst hxy
          rw [hM] at hMe; cases hMe
          exact absurd rfl hne
        · rw [hw]
          -- different left neighbour y ≠ x: word has sym x left of state q,
          -- so pattern [sym y, state q, sym s] mismatches on the left letter
          exact inert_ml_wrongleft (by simp) (by simp [hxy]) _
      · rw [hw]; exact inert_wf3 (d := Sym.sym y) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.sym y, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hw]
        -- boundary move-left [end_, state q, sym s]: word has sym x left of
        -- state q (interior config), not end_ -> mismatch on left letter
        exact inert_ml_wrongleft (d := Sym.end_) (by simp) (by simp) _
      · rw [hw]; exact inert_wf3 (d := Sym.end_) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.end_, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]; exact inert_wf (c := Sym.end_) (by simp) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.end_])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)

/-! ### `step`-level blank extension and boundary move-left -/

/-- Inertness on the *empty-right* word `encodeCfg q L []` for a rule whose
lhs is `state q :: c :: rest` with `c ≠ end_`: the head marker's follower is
`end_`, so the prefix test fails. -/
theorem inert_wf_empty {L : List Γ} {q : Λ} {c : Sym Γ Λ}
    (hc : c ≠ Sym.end_) (rest rhs : Word (Sym Γ Λ)) :
    rewriteFirst? (Sym.state q :: c :: rest) rhs (encodeCfg q L [])
      = none := by
  have hL := state_notin_left L q
  have hword : encodeCfg q L []
      = (Sym.end_ :: L.reverse.map Sym.sym) ++
          (Sym.state q :: ([Sym.end_] : Word (Sym Γ Λ))) := by
    unfold encodeCfg encodeLSR; simp
  have hrest : Sym.state q ∉ ([Sym.end_] : Word (Sym Γ Λ)) := by simp
  rw [hword, rewriteFirst?_skip (c :: rest) rhs
      (Sym.end_ :: L.reverse.map Sym.sym) hL,
    rewriteFirst?_anchor (c :: rest) rhs hrest]
  have hsw : startsWith (Sym.state q :: c :: rest)
      (Sym.state q :: [Sym.end_]) = false := by
    show (decide (Sym.state q = Sym.state q) &&
      startsWith (c :: rest) [Sym.end_]) = false
    rw [show startsWith (c :: rest) ([Sym.end_] : Word (Sym Γ Λ))
        = (decide (c = Sym.end_) && startsWith rest
            ([] : Word (Sym Γ Λ))) from rfl, decide_eq_false hc]
    simp
  rw [hsw]; simp

/-- Width-3 rule `[d, state q, sym s₂]` on the empty-right word
`encodeCfg q L []`: `pre1` positions on `state q`, whose follower is `end_`,
so the trailing prefix test (needing `sym s₂`) fails. -/
theorem inert_ml_empty {L : List Γ} {q : Λ} {d : Sym Γ Λ} {s₂ : Γ}
    (hd : Sym.state q ≠ d) (rhs : Word (Sym Γ Λ)) :
    rewriteFirst? [d, Sym.state q, Sym.sym s₂] rhs (encodeCfg q L [])
      = none := by
  cases L with
  | nil =>
    have hword : encodeCfg q [] []
        = ([] : Word (Sym Γ Λ)) ++
            (Sym.end_ :: Sym.state q :: ([Sym.end_] : Word (Sym Γ Λ))) := by
      unfold encodeCfg encodeLSR; simp
    rw [hword, rewriteFirst?_pre1 [Sym.sym s₂] rhs
        (M := Sym.state q) (a := d) (b := Sym.end_)
        hd (by simp) _ _ (by simp) (by simp)]
    rw [if_neg]; rintro ⟨-, hstart⟩
    simp only [startsWith, decide_eq_true_eq, Bool.and_true] at hstart
    exact absurd hstart (by simp)
  | cons x L' =>
    have hword : encodeCfg q (x :: L') []
        = (Sym.end_ :: L'.reverse.map Sym.sym) ++
            (Sym.sym x :: Sym.state q :: ([Sym.end_] : Word (Sym Γ Λ))) := by
      unfold encodeCfg encodeLSR; simp [List.reverse_cons]
    rw [hword, rewriteFirst?_pre1 [Sym.sym s₂] rhs
        (M := Sym.state q) (a := d) (b := Sym.sym x)
        hd (by simp) _ _ (state_notin_left L' q) (by simp)]
    rw [if_neg]; rintro ⟨-, hstart⟩
    simp only [startsWith, decide_eq_true_eq, Bool.and_true] at hstart
    exact absurd hstart (by simp)

/-- `step`-level blank extension: at the right boundary (`R = []`), one step
materialises a blank. -/
theorem step_blank (M : TM0.Machine Γ Λ) (L : List Γ) (q : Λ) :
    step (sim M) (encodeCfg q L [])
      = .next (encodeCfg q L [(default : Γ)]) := by
  set w := encodeCfg q L [] with hw
  set r₀ : Rule (Sym Γ Λ) :=
    mk [Sym.state q, Sym.end_] [Sym.state q, Sym.sym (default : Γ), Sym.end_]
    with hr₀def
  have hr₀mem : r₀ ∈ sim M := by
    unfold sim blankProds
    refine List.mem_append_right _ (List.mem_map.mpr ⟨q,
      Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩)
    simp [hr₀def, mk]
  have hfires : rewriteFirst? r₀.lhs r₀.rhs w
      = some (encodeCfg q L [(default : Γ)]) := by
    rw [hr₀def]; exact blank_rewriteFirst L q
  refine step_eq_of_unique hr₀mem hfires (by rw [hr₀def]; rfl) ?_
  intro r hr hne
  have habs : ∀ q₂ : Λ, q₂ ≠ q → Sym.state q₂ ∉ w := by
    intro q₂ hq₂ hmem; exact hq₂ (state_mem_encode (hw ▸ hmem))
  rcases mem_sim_shape hr with
    ⟨q₂, s₂, q₂', b, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ |
    ⟨q₂, s₂, q₂', x, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ | ⟨q₂, rfl⟩
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]; exact inert_wf_empty (by simp) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]; exact inert_wf_empty (by simp) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      -- width-3 [sym x, state q, sym s₂] on empty-right word: pre1 positions
      -- on state q, follower is end_ ≠ sym s₂
      rw [hw]; exact inert_ml_empty (d := Sym.sym x) (by simp) _
    · exact rewriteFirst?_not_mem (l := [Sym.sym x, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]; exact inert_ml_empty (d := Sym.end_) (by simp) _
    · exact rewriteFirst?_not_mem (l := [Sym.end_, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; exact absurd hr₀def.symm hne
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.end_])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)

/-- Interior move-left shape `[sym x, state q, sym s]` on the *empty-left*
word `encodeCfg q [] (s :: R')`: the left neighbour of `state q` is `end_`,
not `sym x`, so `pre1`'s first-letter test fails. -/
theorem inert_ml_wrongleft_empty {q : Λ} {x s : Γ} {R' : List Γ}
    (hstate : Sym.state q ≠ Sym.sym x) (rhs : Word (Sym Γ Λ)) :
    rewriteFirst? [Sym.sym x, Sym.state q, Sym.sym s] rhs
        (encodeCfg q [] (s :: R')) = none := by
  have hRw : Sym.state q ∉ (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_])) := by
    simp
  have hword : encodeCfg q [] (s :: R')
      = ([] : Word (Sym Γ Λ)) ++
          (Sym.end_ :: Sym.state q ::
            (Sym.sym s :: (R'.map Sym.sym ++ [Sym.end_]))) := by
    unfold encodeCfg encodeLSR; simp
  rw [hword, rewriteFirst?_pre1 [Sym.sym s] rhs
      (M := Sym.state q) (a := Sym.sym x) (b := Sym.end_)
      hstate (by simp) _ _ (by simp) hRw]
  rw [if_neg]
  rintro ⟨heq, -⟩
  exact absurd heq (by simp)

/-- `step`-level boundary move-left: head on the leftmost written cell
(`L = []`), moves left onto a materialised blank. -/
theorem step_moveLeft_boundary (M : TM0.Machine Γ Λ) (q q' : Λ) (s : Γ)
    (R' : List Γ) (hM : M q s = some (q', .move Dir.left)) :
    step (sim M) (encodeCfg q [] (s :: R'))
      = .next (encodeCfg q' [] ((default : Γ) :: s :: R')) := by
  set w := encodeCfg q [] (s :: R') with hw
  set r₀ : Rule (Sym Γ Λ) :=
    mk [Sym.end_, Sym.state q, Sym.sym s]
       [Sym.end_, Sym.state q', Sym.sym (default : Γ), Sym.sym s] with hr₀def
  have hr₀mem : r₀ ∈ sim M := by
    unfold sim stepProds
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(q, s),
      Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩)
    rw [hM]; unfold entryProds
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    right; rfl
  have hfires : rewriteFirst? r₀.lhs r₀.rhs w
      = some (encodeCfg q' [] ((default : Γ) :: s :: R')) := by
    rw [hr₀def]; exact moveLeft_boundary_rewriteFirst q q' s R'
  refine step_eq_of_unique hr₀mem hfires (by rw [hr₀def]; rfl) ?_
  intro r hr hne
  have habs : ∀ q₂ : Λ, q₂ ≠ q → Sym.state q₂ ∉ w := by
    intro q₂ hq₂ hmem; exact hq₂ (state_mem_encode (hw ▸ hmem))
  rcases mem_sim_shape hr with
    ⟨q₂, s₂, q₂', b, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ |
    ⟨q₂, s₂, q₂', x, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ | ⟨q₂, rfl⟩
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      -- interior move-left shape [sym x, state q, sym s₂]: on L=[] word the
      -- left neighbour of state q is end_ ≠ sym x, so inert by wrong-left
      by_cases hs : s₂ = s
      · subst hs; rw [hw]
        exact inert_ml_wrongleft_empty (x := x) (by simp) _
      · rw [hw]; exact inert_wf3 (d := Sym.sym x) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.sym x, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs
        -- boundary move-left shape at (q,s): this IS r₀
        rw [hM] at hMe; cases hMe
        exact absurd hr₀def.symm hne
      · rw [hw]; exact inert_wf3 (d := Sym.end_) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.end_, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]; exact inert_wf (c := Sym.end_) (by simp) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.end_])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)

/-! ## Step 8: bridge to `TM0.step` on `Cfg`

We connect the list-representative encoding to Mathlib's `TM0.step` acting on
configurations of the form `⟨q, Tape.mk₂ L R⟩`.  `Tape.mk₂ L R` has head
`R.headI`, left `ListBlank.mk L`, right-tail `ListBlank.mk R.tail`; `write`
and `move` reduce on this form via the `ListBlank.mk` computation lemmas.  The
per-instruction `step`-level lemmas then apply after reassociating the tape
into the `s :: R'` / `[]` list shapes. -/

open Turing in
/-- The Markov word encoding a `mk₂`-form configuration. -/
def encodeMk (q : Λ) (L R : List Γ) : Word (Sym Γ Λ) := encodeCfg q L R

/-- Write-step bridge.  When `M q s = some (q', .write a)` and the head cell is
`s` (right list `s :: R'`), `TM0.step` writes `a`; the Markov simulation makes
the matching move. -/
theorem bridge_write (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ) (s a : Γ)
    (R' : List Γ) (hM : M q s = some (q', .write a)) :
    step (sim M) (encodeMk q L (s :: R'))
      = .next (encodeMk q' L (a :: R')) :=
  step_write M L q q' s a R' hM

/-- Move-right bridge (head not at the right boundary). -/
theorem bridge_moveRight (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ)
    (s t : Γ) (R'' : List Γ) (hM : M q s = some (q', .move Dir.right)) :
    step (sim M) (encodeMk q L (s :: t :: R''))
      = .next (encodeMk q' (s :: L) (t :: R'')) :=
  step_moveRight M L q q' s t R'' hM

/-- Move-left interior bridge. -/
theorem bridge_moveLeft_interior (M : TM0.Machine Γ Λ) (L' : List Γ)
    (q q' : Λ) (x s : Γ) (R' : List Γ)
    (hM : M q s = some (q', .move Dir.left)) :
    step (sim M) (encodeMk q (x :: L') (s :: R'))
      = .next (encodeMk q' L' (x :: s :: R')) :=
  step_moveLeft_interior M L' q q' x s R' hM

/-- Move-left boundary bridge. -/
theorem bridge_moveLeft_boundary (M : TM0.Machine Γ Λ) (q q' : Λ) (s : Γ)
    (R' : List Γ) (hM : M q s = some (q', .move Dir.left)) :
    step (sim M) (encodeMk q [] (s :: R'))
      = .next (encodeMk q' [] ((default : Γ) :: s :: R')) :=
  step_moveLeft_boundary M q q' s R' hM

/-- Blank-extension bridge (head at the right boundary). -/
theorem bridge_blank (M : TM0.Machine Γ Λ) (L : List Γ) (q : Λ) :
    step (sim M) (encodeMk q L [])
      = .next (encodeMk q L [(default : Γ)]) :=
  step_blank M L q

/-! ## Step 9: `Tape.mk₂` computation lemmas

These reduce Mathlib's `Tape` operations on the list-representative form
`Tape.mk₂ L R` to list operations, threading through the `ListBlank` quotient
via `cons_mk`/`head_cons`/`tail_cons`.  They are the last piece needed to
drive `TM0.step` on real configurations from the per-instruction Markov
lemmas. -/

open Turing in
theorem mk2_head_cons (L : List Γ) (s : Γ) (R' : List Γ) :
    (Tape.mk₂ L (s :: R')).head = s := by
  simp [Tape.mk₂, Tape.mk']

open Turing in
theorem mk2_head_nil (L : List Γ) :
    (Tape.mk₂ L ([] : List Γ)).head = (default : Γ) := by
  simp [Tape.mk₂, Tape.mk']

open Turing in
theorem mk2_write (a s : Γ) (L R' : List Γ) :
    (Tape.mk₂ L (s :: R')).write a = Tape.mk₂ L (a :: R') := by
  show (Tape.mk' (ListBlank.mk L) (ListBlank.mk (s :: R'))).write a
      = Tape.mk' (ListBlank.mk L) (ListBlank.mk (a :: R'))
  rw [Tape.write_mk']; congr 1

open Turing in
theorem mk2_moveRight (s t : Γ) (L R'' : List Γ) :
    (Tape.mk₂ L (s :: t :: R'')).move Dir.right = Tape.mk₂ (s :: L) (t :: R'') := by
  show (Tape.mk' (ListBlank.mk L) (ListBlank.mk (s :: t :: R''))).move Dir.right
      = Tape.mk' (ListBlank.mk (s :: L)) (ListBlank.mk (t :: R''))
  rw [Tape.move_right_mk']
  rw [← ListBlank.cons_mk s L, ← ListBlank.cons_mk s, ListBlank.head_cons,
    ListBlank.tail_cons]

open Turing in
theorem mk2_moveLeft (x s : Γ) (L' R' : List Γ) :
    (Tape.mk₂ (x :: L') (s :: R')).move Dir.left = Tape.mk₂ L' (x :: s :: R') := by
  show (Tape.mk' (ListBlank.mk (x :: L')) (ListBlank.mk (s :: R'))).move Dir.left
      = Tape.mk' (ListBlank.mk L') (ListBlank.mk (x :: s :: R'))
  rw [Tape.move_left_mk']
  rw [← ListBlank.cons_mk x L', ListBlank.tail_cons, ListBlank.head_cons,
    ListBlank.cons_mk x (s :: R')]

/-! ## Step 10: single-step `Cfg` bridge (write)

`TM0.step M ⟨q, Tape.mk₂ L (s :: R')⟩` reads head `s` (`mk2_head_cons`); when
`M q s = some (q', .write a)` it writes `a` (`mk2_write`), yielding
`⟨q', Tape.mk₂ L (a :: R')⟩`.  The Markov simulation matches via `step_write`. -/

open Turing in
theorem cfg_step_write (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ) (s a : Γ)
    (R' : List Γ) (hM : M q s = some (q', .write a)) :
    TM0.step M ⟨q, Tape.mk₂ L (s :: R')⟩
      = some ⟨q', Tape.mk₂ L (a :: R')⟩ ∧
    step (sim M) (encodeCfg q L (s :: R'))
      = .next (encodeCfg q' L (a :: R')) := by
  refine ⟨?_, step_write M L q q' s a R' hM⟩
  show (M q (Tape.mk₂ L (s :: R')).1).map _ = _
  rw [mk2_head_cons, hM]
  show some (⟨q', (Tape.mk₂ L (s :: R')).write a⟩ : TM0.Cfg Γ Λ) = _
  rw [mk2_write]

/-! ## Step 10 (cont): remaining single-step `Cfg` bridges -/

open Turing in
theorem cfg_step_moveRight (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ)
    (s t : Γ) (R'' : List Γ) (hM : M q s = some (q', .move Dir.right)) :
    TM0.step M ⟨q, Tape.mk₂ L (s :: t :: R'')⟩
      = some ⟨q', Tape.mk₂ (s :: L) (t :: R'')⟩ ∧
    step (sim M) (encodeCfg q L (s :: t :: R''))
      = .next (encodeCfg q' (s :: L) (t :: R'')) := by
  refine ⟨?_, step_moveRight M L q q' s t R'' hM⟩
  show (M q (Tape.mk₂ L (s :: t :: R'')).1).map _ = _
  rw [mk2_head_cons, hM]
  show some (⟨q', (Tape.mk₂ L (s :: t :: R'')).move Dir.right⟩ : TM0.Cfg Γ Λ) = _
  rw [mk2_moveRight]

open Turing in
theorem cfg_step_moveLeft_interior (M : TM0.Machine Γ Λ) (L' : List Γ)
    (q q' : Λ) (x s : Γ) (R' : List Γ)
    (hM : M q s = some (q', .move Dir.left)) :
    TM0.step M ⟨q, Tape.mk₂ (x :: L') (s :: R')⟩
      = some ⟨q', Tape.mk₂ L' (x :: s :: R')⟩ ∧
    step (sim M) (encodeCfg q (x :: L') (s :: R'))
      = .next (encodeCfg q' L' (x :: s :: R')) := by
  refine ⟨?_, step_moveLeft_interior M L' q q' x s R' hM⟩
  show (M q (Tape.mk₂ (x :: L') (s :: R')).1).map _ = _
  rw [mk2_head_cons, hM]
  show some (⟨q', (Tape.mk₂ (x :: L') (s :: R')).move Dir.left⟩ : TM0.Cfg Γ Λ) = _
  rw [mk2_moveLeft]

open Turing in
/-- Boundary move-left materialises a blank in the representative but denotes
the same tape (the left blank the head lands on is `default`). -/
theorem cfg_step_moveLeft_boundary (M : TM0.Machine Γ Λ) (q q' : Λ) (s : Γ)
    (R' : List Γ) (hM : M q s = some (q', .move Dir.left)) :
    TM0.step M ⟨q, Tape.mk₂ [] (s :: R')⟩
      = some ⟨q', Tape.mk₂ [] ((default : Γ) :: s :: R')⟩ ∧
    step (sim M) (encodeCfg q [] (s :: R'))
      = .next (encodeCfg q' [] ((default : Γ) :: s :: R')) := by
  refine ⟨?_, step_moveLeft_boundary M q q' s R' hM⟩
  show (M q (Tape.mk₂ [] (s :: R')).1).map _ = _
  rw [mk2_head_cons, hM]
  show some (⟨q', (Tape.mk₂ [] (s :: R')).move Dir.left⟩ : TM0.Cfg Γ Λ)
      = some ⟨q', Tape.mk₂ [] ((default : Γ) :: s :: R')⟩
  have htape : (Tape.mk₂ ([] : List Γ) (s :: R')).move Dir.left
      = Tape.mk₂ [] ((default : Γ) :: s :: R') := by
    show (Tape.mk' (ListBlank.mk ([] : List Γ))
        (ListBlank.mk (s :: R'))).move Dir.left
        = Tape.mk' (ListBlank.mk ([] : List Γ))
            (ListBlank.mk ((default : Γ) :: s :: R'))
    rw [Tape.move_left_mk']
    rw [show (ListBlank.mk ([] : List Γ)).tail = ListBlank.mk ([] : List Γ) by
          rw [ListBlank.tail_mk]; rfl,
      show (ListBlank.mk ([] : List Γ)).head = (default : Γ) by
          rw [ListBlank.head_mk]; rfl,
      ListBlank.cons_mk]
  rw [htape]

open Turing in
theorem cfg_step_blank (M : TM0.Machine Γ Λ) (L : List Γ) (q : Λ) :
    step (sim M) (encodeCfg q L [])
      = .next (encodeCfg q L [(default : Γ)]) :=
  step_blank M L q

/-! ## Step 10: single-step bridge to `TM0.step`

For a configuration presented as `⟨q, Tape.mk₂ L R⟩`, we relate one `TM0.step`
to `step (sim M)` on the encoded word.  We split on whether the head reads a
written cell (`R = s :: R'`) or a blank past the written tape (`R = []`, where
the simulation first performs a blank-extension stutter). -/

open Turing in
/-- Write case, head on a written cell.  `TM0.step` produces
`⟨q', (mk₂ L (s :: R')).write a⟩ = ⟨q', mk₂ L (a :: R')⟩`, matching the Markov
write step. -/
theorem bridge_step_write_cons (M : TM0.Machine Γ Λ) (q q' : Λ) (s a : Γ)
    (L R' : List Γ) (hM : M q s = some (q', .write a)) :
    step (sim M) (encodeCfg q L (s :: R'))
      = .next (encodeCfg q' L (a :: R')) := by
  exact step_write M L q q' s a R' hM

open Turing in
/-- The `TM0.step` on `⟨q, mk₂ L (s :: R')⟩` with `M q s = some (q', .write a)`
lands on `⟨q', mk₂ L (a :: R')⟩`. -/
theorem tm0_step_write (M : TM0.Machine Γ Λ) (q q' : Λ) (s a : Γ)
    (L R' : List Γ) (hM : M q s = some (q', .write a)) :
    TM0.step M ⟨q, Tape.mk₂ L (s :: R')⟩
      = some ⟨q', Tape.mk₂ L (a :: R')⟩ := by
  show (M q (Tape.mk₂ L (s :: R')).head).map _ = _
  rw [mk2_head_cons, hM]
  simp only [Option.map_some, mk2_write]

/-! ### Remaining `TM0.step` reductions (move-right, move-left, blank read) -/

open Turing in
/-- Move-right, head on a written cell with a written cell to the right. -/
theorem tm0_step_moveRight (M : TM0.Machine Γ Λ) (q q' : Λ) (s t : Γ)
    (L R'' : List Γ) (hM : M q s = some (q', .move Dir.right)) :
    TM0.step M ⟨q, Tape.mk₂ L (s :: t :: R'')⟩
      = some ⟨q', Tape.mk₂ (s :: L) (t :: R'')⟩ := by
  show (M q (Tape.mk₂ L (s :: t :: R'')).head).map _ = _
  rw [mk2_head_cons, hM]
  simp only [Option.map_some, mk2_moveRight]

open Turing in
/-- Move-left interior, head on a written cell with a written cell to the left. -/
theorem tm0_step_moveLeft (M : TM0.Machine Γ Λ) (q q' : Λ) (x s : Γ)
    (L' R' : List Γ) (hM : M q s = some (q', .move Dir.left)) :
    TM0.step M ⟨q, Tape.mk₂ (x :: L') (s :: R')⟩
      = some ⟨q', Tape.mk₂ L' (x :: s :: R')⟩ := by
  show (M q (Tape.mk₂ (x :: L') (s :: R')).head).map _ = _
  rw [mk2_head_cons, hM]
  simp only [Option.map_some, mk2_moveLeft]

open Turing in
/-- Move-left at the left boundary (`L = []`): head moves onto a blank. -/
theorem mk2_moveLeft_boundary (s : Γ) (R' : List Γ) :
    (Tape.mk₂ ([] : List Γ) (s :: R')).move Dir.left
      = Tape.mk₂ [] ((default : Γ) :: s :: R') := by
  show (Tape.mk' (ListBlank.mk []) (ListBlank.mk (s :: R'))).move Dir.left
      = Tape.mk' (ListBlank.mk []) (ListBlank.mk ((default : Γ) :: s :: R'))
  rw [Tape.move_left_mk']; congr 1

open Turing in
/-- Move-left at the left boundary, connected to `TM0.step`. -/
theorem tm0_step_moveLeft_boundary (M : TM0.Machine Γ Λ) (q q' : Λ) (s : Γ)
    (R' : List Γ) (hM : M q s = some (q', .move Dir.left)) :
    TM0.step M ⟨q, Tape.mk₂ [] (s :: R')⟩
      = some ⟨q', Tape.mk₂ [] ((default : Γ) :: s :: R')⟩ := by
  show (M q (Tape.mk₂ [] (s :: R')).head).map _ = _
  rw [mk2_head_cons, hM]
  simp only [Option.map_some, mk2_moveLeft_boundary]

/-! ## Step 13: single-`TM0`-step to Markov `Reaches`

We package each instruction case into a `Reaches` statement so that the
blank-read stutter (one `TM0` step simulated by two Markov steps) fits
uniformly.  Each conclusion says: from the encoding of `⟨q, mk₂ L R⟩`, the
simulation reaches the encoding of the successor configuration. -/

open Turing in
/-- Write case as a `Reaches`. -/
theorem reaches_write (M : TM0.Machine Γ Λ) (q q' : Λ) (s a : Γ)
    (L R' : List Γ) (hM : M q s = some (q', .write a)) :
    Reaches (sim M) (encodeCfg q L (s :: R')) (encodeCfg q' L (a :: R')) :=
  Reaches.single (step_write M L q q' s a R' hM)

open Turing in
/-- Move-right (into written cell) as a `Reaches`. -/
theorem reaches_moveRight (M : TM0.Machine Γ Λ) (q q' : Λ) (s t : Γ)
    (L R'' : List Γ) (hM : M q s = some (q', .move Dir.right)) :
    Reaches (sim M) (encodeCfg q L (s :: t :: R''))
      (encodeCfg q' (s :: L) (t :: R'')) :=
  Reaches.single (step_moveRight M L q q' s t R'' hM)

open Turing in
/-- Move-left interior as a `Reaches`. -/
theorem reaches_moveLeft_interior (M : TM0.Machine Γ Λ) (q q' : Λ) (x s : Γ)
    (L' R' : List Γ) (hM : M q s = some (q', .move Dir.left)) :
    Reaches (sim M) (encodeCfg q (x :: L') (s :: R'))
      (encodeCfg q' L' (x :: s :: R')) :=
  Reaches.single (step_moveLeft_interior M L' q q' x s R' hM)

open Turing in
/-- Move-left boundary as a `Reaches`. -/
theorem reaches_moveLeft_boundary (M : TM0.Machine Γ Λ) (q q' : Λ) (s : Γ)
    (R' : List Γ) (hM : M q s = some (q', .move Dir.left)) :
    Reaches (sim M) (encodeCfg q [] (s :: R'))
      (encodeCfg q' [] ((default : Γ) :: s :: R')) :=
  Reaches.single (step_moveLeft_boundary M q q' s R' hM)

open Turing in
/-- Blank read (`R = []`): the head reads a blank.  When
`M q default = some (q', act)`, the simulation first materialises the blank
(one Markov step) and then performs `act` (one more).  We give the *write*
sub-case; move sub-cases are analogous and assembled at the run level. -/
theorem reaches_blank_write (M : TM0.Machine Γ Λ) (q q' : Λ) (a : Γ)
    (L : List Γ) (hM : M q (default : Γ) = some (q', .write a)) :
    Reaches (sim M) (encodeCfg q L []) (encodeCfg q' L [a]) :=
  Reaches.head (step_blank M L q)
    (Reaches.single (step_write M L q q' (default : Γ) a [] hM))

/-! ### move-right onto blank (right boundary)

When the head moves right off the written region (`R = [s]`), the production
`[state q, sym s] → [sym s, state q']` still fires and leaves the marker at
the right end, encoding `⟨q', mk₂ (s :: L) []⟩`. -/

theorem moveRight_boundary_rewriteFirst (L : List Γ) (q q' : Λ) (s : Γ) :
    rewriteFirst? [Sym.state q, Sym.sym s] [Sym.sym s, Sym.state q']
        (encodeCfg q L [s])
      = some (encodeCfg q' (s :: L) []) := by
  have hL := state_notin_left L q
  have hrest : Sym.state q ∉ ([Sym.sym s, Sym.end_] : Word (Sym Γ Λ)) := by simp
  have hinner : rewriteFirst? [Sym.state q, Sym.sym s] [Sym.sym s, Sym.state q']
      (Sym.state q :: [Sym.sym s, Sym.end_])
      = some (Sym.sym s :: Sym.state q' :: [Sym.end_]) := by
    rw [rewriteFirst?_anchor [Sym.sym s] [Sym.sym s, Sym.state q'] hrest]
    simp [startsWith]
  rw [show encodeCfg q L [s]
        = (Sym.end_ :: L.reverse.map Sym.sym) ++
            (Sym.state q :: [Sym.sym s, Sym.end_]) by
      unfold encodeCfg encodeLSR; simp]
  rw [rewriteFirst?_skip [Sym.sym s] [Sym.sym s, Sym.state q']
        (Sym.end_ :: L.reverse.map Sym.sym) hL]
  rw [hinner]
  simp only [Option.map_some]
  unfold encodeCfg encodeLSR
  simp [List.reverse_cons]

/-- `step`-level move-right onto blank (right boundary, `R = [s]`). -/
theorem step_moveRight_boundary (M : TM0.Machine Γ Λ) (L : List Γ) (q q' : Λ)
    (s : Γ) (hM : M q s = some (q', .move Dir.right)) :
    step (sim M) (encodeCfg q L [s])
      = .next (encodeCfg q' (s :: L) []) := by
  set w := encodeCfg q L [s] with hw
  set r₀ : Rule (Sym Γ Λ) :=
    mk [Sym.state q, Sym.sym s] [Sym.sym s, Sym.state q'] with hr₀def
  have hr₀mem : r₀ ∈ sim M := by
    unfold sim stepProds
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(q, s),
      Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩)
    rw [hM]; unfold entryProds; simp [hr₀def, mk]
  have hfires : rewriteFirst? r₀.lhs r₀.rhs w
      = some (encodeCfg q' (s :: L) []) := by
    rw [hr₀def]; exact moveRight_boundary_rewriteFirst L q q' s
  refine step_eq_of_unique hr₀mem hfires (by rw [hr₀def]; rfl) ?_
  intro r hr hne
  have habs : ∀ q₂ : Λ, q₂ ≠ q → Sym.state q₂ ∉ w := by
    intro q₂ hq₂ hmem; exact hq₂ (state_mem_encode (hw ▸ hmem))
  rcases mem_sim_shape hr with
    ⟨q₂, s₂, q₂', b, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ |
    ⟨q₂, s₂, q₂', x, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ | ⟨q₂, rfl⟩
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (R' := []) (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; cases hMe; exact absurd rfl hne
      · rw [hw]; exact inert_wf (R' := []) (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf3 (R' := []) (d := Sym.sym x) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.sym x, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf3 (R' := []) (d := Sym.end_) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.end_, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]; exact inert_wf (R' := []) (c := Sym.end_) (by simp) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.end_])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)

/-! ## Step 15: relational encoding -/

open Turing in
/-- Every `Tape` is `Tape.mk₂` of some pair of lists. -/
theorem tape_exists_mk2 (T : Tape Γ) : ∃ L R : List Γ, T = Tape.mk₂ L R := by
  obtain ⟨L, R, rfl⟩ := T.exists_mk'
  induction L using ListBlank.induction_on with
  | _ Ll =>
    induction R using ListBlank.induction_on with
    | _ Rl => exact ⟨Ll, Rl, rfl⟩

open Turing in
/-- `w` encodes configuration `c` for some list representatives of its tape. -/
def EncCfg (c : TM0.Cfg Γ Λ) (w : Word (Sym Γ Λ)) : Prop :=
  ∃ L R : List Γ, c.Tape = Tape.mk₂ L R ∧ w = encodeCfg c.q L R

open Turing in
/-- Every configuration has an encoding. -/
theorem encCfg_exists (c : TM0.Cfg Γ Λ) : ∃ w, EncCfg c w := by
  obtain ⟨L, R, hLR⟩ := tape_exists_mk2 c.Tape
  exact ⟨encodeCfg c.q L R, L, R, hLR, rfl⟩

open Turing in
/-- A trailing blank does not change a `ListBlank`. -/
theorem lb_trailing (a : Γ) (l : List Γ) :
    (ListBlank.mk (l ++ [a]) : ListBlank Γ)
      = ListBlank.mk (l ++ [a, (default : Γ)]) := by
  apply Quotient.sound'
  exact Or.inl ⟨1, by simp⟩

open Turing in
/-- A single trailing blank on the right list gives the same tape. -/
theorem mk2_trailing (a : Γ) (L R : List Γ) :
    Tape.mk₂ L (R ++ [a]) = Tape.mk₂ L (R ++ [a, (default : Γ)]) := by
  show Tape.mk' (ListBlank.mk L) (ListBlank.mk (R ++ [a]))
      = Tape.mk' (ListBlank.mk L) (ListBlank.mk (R ++ [a, (default : Γ)]))
  rw [lb_trailing]

/-! ## Step 16: the single-`TM0`-step bridge

`TM0.step M c = some c'` and `EncCfg c w` imply
`∃ w', EncCfg c' w' ∧ Reaches (sim M) w w'`.  Case on the tape's right list
(written head vs. blank) and the action; blank reads insert a stutter. -/

open Turing in
theorem step_bridge (M : TM0.Machine Γ Λ) (c c' : TM0.Cfg Γ Λ)
    (w : Word (Sym Γ Λ))
    (hstep : TM0.step M c = some c') (henc : EncCfg c w) :
    ∃ w', EncCfg c' w' ∧ Reaches (sim M) w w' := by
  obtain ⟨L, R, hTape, rfl⟩ := henc
  obtain ⟨q, T⟩ := c
  simp only at hTape
  subst hTape
  cases R with
  | cons s R' =>
    rw [show TM0.step M ⟨q, Tape.mk₂ L (s :: R')⟩
        = (M q s).map (fun p => ⟨p.1, match p.2 with
            | .move d => (Tape.mk₂ L (s :: R')).move d
            | .write a => (Tape.mk₂ L (s :: R')).write a⟩) by
      show (M q (Tape.mk₂ L (s :: R')).head).map _ = _
      rw [mk2_head_cons]; rfl] at hstep
    rcases hMv : M q s with _ | ⟨q', act⟩
    · rw [hMv] at hstep; exact absurd hstep (by simp)
    · rw [hMv] at hstep
      simp only [Option.map_some, Option.some.injEq] at hstep
      subst hstep
      rcases act with d | a
      · rcases d with _ | _
        · cases L with
          | cons x L' =>
            exact ⟨encodeCfg q' L' (x :: s :: R'),
              ⟨L', x :: s :: R', (mk2_moveLeft x s L' R').symm, rfl⟩,
              reaches_moveLeft_interior M q q' x s L' R' hMv⟩
          | nil =>
            exact ⟨encodeCfg q' [] ((default : Γ) :: s :: R'),
              ⟨[], (default : Γ) :: s :: R',
                (mk2_moveLeft_boundary s R').symm, rfl⟩,
              reaches_moveLeft_boundary M q q' s R' hMv⟩
        · cases R' with
          | cons t R'' =>
            exact ⟨encodeCfg q' (s :: L) (t :: R''),
              ⟨s :: L, t :: R'', (mk2_moveRight s t L R'').symm, rfl⟩,
              reaches_moveRight M q q' s t L R'' hMv⟩
          | nil =>
            refine ⟨encodeCfg q' (s :: L) [],
              ⟨s :: L, [], ?_, rfl⟩,
              Reaches.single (step_moveRight_boundary M L q q' s hMv)⟩
            show (Tape.mk₂ L [s]).move Dir.right = Tape.mk₂ (s :: L) []
            rw [show ([s] : List Γ) = s :: [] from rfl]
            show (Tape.mk' (ListBlank.mk L) (ListBlank.mk [s])).move Dir.right
                = Tape.mk' (ListBlank.mk (s :: L)) (ListBlank.mk [])
            rw [Tape.move_right_mk']
            rw [← ListBlank.cons_mk s L, ← ListBlank.cons_mk s,
              ListBlank.head_cons, ListBlank.tail_cons]
      · exact ⟨encodeCfg q' L (a :: R'),
          ⟨L, a :: R', (mk2_write a s L R').symm, rfl⟩,
          reaches_write M q q' s a L R' hMv⟩
  | nil =>
    -- head reads a blank; stutter, then act on head = default
    rw [show TM0.step M ⟨q, Tape.mk₂ L ([] : List Γ)⟩
        = (M q (default : Γ)).map (fun p => ⟨p.1, match p.2 with
            | .move d => (Tape.mk₂ L ([] : List Γ)).move d
            | .write a => (Tape.mk₂ L ([] : List Γ)).write a⟩) by
      show (M q (Tape.mk₂ L ([] : List Γ)).head).map _ = _
      rw [mk2_head_nil]; rfl] at hstep
    rcases hMv : M q (default : Γ) with _ | ⟨q', act⟩
    · rw [hMv] at hstep; exact absurd hstep (by simp)
    · rw [hMv] at hstep
      simp only [Option.map_some, Option.some.injEq] at hstep
      subst hstep
      rcases act with d | a
      · rcases d with _ | _
        · -- blank read, move left: after stutter word encodes mk₂ L [default];
          -- then boundary/interior move-left with head default
          cases L with
          | cons x L' =>
            refine ⟨encodeCfg q' L' [x, (default : Γ)],
              ⟨L', [x, (default : Γ)], ?_, rfl⟩,
              Reaches.head (step_blank M (x :: L') q)
                (Reaches.single
                  (step_moveLeft_interior M L' q q' x (default : Γ) [] hMv))⟩
            show (Tape.mk₂ (x :: L') ([] : List Γ)).move Dir.left
                = Tape.mk₂ L' [x, (default : Γ)]
            show (Tape.mk' (ListBlank.mk (x :: L')) (ListBlank.mk [])).move Dir.left
                = Tape.mk' (ListBlank.mk L') (ListBlank.mk [x, (default : Γ)])
            rw [Tape.move_left_mk']
            rw [← ListBlank.cons_mk x L', ListBlank.tail_cons, ListBlank.head_cons]
            congr 1
            rw [show ([x, (default : Γ)] : List Γ) = x :: [(default : Γ)] from rfl,
              ← ListBlank.cons_mk x [(default : Γ)]]
            congr 1
            apply Quotient.sound'
            exact Or.inl ⟨1, rfl⟩
          | nil =>
            refine ⟨encodeCfg q' [] [(default : Γ), (default : Γ)],
              ⟨[], [(default : Γ), (default : Γ)], ?_, rfl⟩,
              Reaches.head (step_blank M [] q)
                (Reaches.single
                  (step_moveLeft_boundary M q q' (default : Γ) [] hMv))⟩
            show (Tape.mk₂ ([] : List Γ) ([] : List Γ)).move Dir.left
                = Tape.mk₂ [] [(default : Γ), (default : Γ)]
            show (Tape.mk' (ListBlank.mk []) (ListBlank.mk [])).move Dir.left
                = Tape.mk' (ListBlank.mk []) (ListBlank.mk [(default : Γ), (default : Γ)])
            rw [Tape.move_left_mk', ListBlank.head_mk]
            congr 1
            rw [show ([(default : Γ), (default : Γ)] : List Γ)
                  = (default : Γ) :: [(default : Γ)] from rfl,
              ← ListBlank.cons_mk (default : Γ) [(default : Γ)]]
            congr 1
            apply Quotient.sound'
            exact Or.inl ⟨1, rfl⟩
        · -- blank read, move right: after stutter, head default with R=[default],
          -- move right onto next blank -> mk₂ (default :: L) []
          refine ⟨encodeCfg q' ((default : Γ) :: L) [],
            ⟨(default : Γ) :: L, [], ?_, rfl⟩,
            Reaches.head (step_blank M L q)
              (Reaches.single
                (step_moveRight_boundary M L q q' (default : Γ) hMv))⟩
          show (Tape.mk₂ L ([] : List Γ)).move Dir.right
              = Tape.mk₂ ((default : Γ) :: L) []
          show (Tape.mk' (ListBlank.mk L) (ListBlank.mk [])).move Dir.right
              = Tape.mk' (ListBlank.mk ((default : Γ) :: L)) (ListBlank.mk [])
          rw [Tape.move_right_mk', ListBlank.head_mk,
            ← ListBlank.cons_mk (default : Γ) L]
          congr 1
      · -- blank read, write: after stutter, head default, write a -> mk₂ L [a]
        refine ⟨encodeCfg q' L [a], ⟨L, [a], ?_, rfl⟩,
          Reaches.head (step_blank M L q)
            (Reaches.single (step_write M L q q' (default : Γ) a [] hMv))⟩
        show (Tape.mk₂ L ([] : List Γ)).write a = Tape.mk₂ L [a]
        show (Tape.mk' (ListBlank.mk L) (ListBlank.mk [])).write a
            = Tape.mk' (ListBlank.mk L) (ListBlank.mk [a])
        rw [Tape.write_mk']; congr 1

/-! ## Step 17: run-level `Reaches` lift

Lifting `step_bridge` across a whole `TM0.Reaches` run by `ReflTransGen`
induction: if `TM0.Reaches M c d` and `w` encodes `c`, then the simulation
reaches an encoding of `d`. -/

open Turing in
theorem reaches_bridge (M : TM0.Machine Γ Λ) :
    ∀ {c d : TM0.Cfg Γ Λ}, TM0.Reaches M c d → ∀ {w : Word (Sym Γ Λ)},
      EncCfg c w → ∃ w', EncCfg d w' ∧ Reaches (sim M) w w' := by
  intro c d hcd
  induction hcd with
  | refl => intro w hw; exact ⟨w, hw, Reaches.refl w⟩
  | tail hbd hstep ih =>
    rename_i b' d'
    intro w hw
    obtain ⟨w', hEnc', hReach'⟩ := ih hw
    obtain ⟨w'', hEnc'', hReach''⟩ := step_bridge M b' d' w' hstep hEnc'
    exact ⟨w'', hEnc'', hReach'.trans hReach''⟩

/-! ## Step 18: halting bridge

When `TM0.step M c = none` the machine halts.  On the encoded word this means
no production fires, so the Markov word is terminal.  For a written head cell
(`R = s :: R'` with `M q s = none`) this is immediate; for a blank read
(`R = []` with `M q default = none`) the simulation first materialises the
blank (stutter) and then halts, so we conclude a `Reaches` to a terminal
word. -/

open Turing in
/-- Written-cell halt: `M q s = none` makes every rule inert on
`encodeCfg q L (s :: R')`. -/
theorem step_halt_cons (M : TM0.Machine Γ Λ) (L : List Γ) (q : Λ) (s : Γ)
    (R' : List Γ) (hM : M q s = none) :
    step (sim M) (encodeCfg q L (s :: R')) = .halt (encodeCfg q L (s :: R')) := by
  set w := encodeCfg q L (s :: R') with hw
  refine step_eq_halt_of_all_none ?_
  intro r hr
  have habs : ∀ q₂ : Λ, q₂ ≠ q → Sym.state q₂ ∉ w := by
    intro q₂ hq₂ hmem; exact hq₂ (state_mem_encode (hw ▸ hmem))
  rcases mem_sim_shape hr with
    ⟨q₂, s₂, q₂', b, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ |
    ⟨q₂, s₂, q₂', x, hMe, rfl⟩ | ⟨q₂, s₂, q₂', hMe, rfl⟩ | ⟨q₂, rfl⟩
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf (by simp [hs]) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf3 (d := Sym.sym x) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.sym x, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq
      by_cases hs : s₂ = s
      · subst hs; rw [hM] at hMe; exact absurd hMe (by simp)
      · rw [hw]; exact inert_wf3 (d := Sym.end_) (by simp) hs _
    · exact rewriteFirst?_not_mem (l := [Sym.end_, Sym.state q₂, Sym.sym s₂])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)
  · by_cases hq : q₂ = q
    · subst hq; rw [hw]; exact inert_wf (c := Sym.end_) (by simp) [] _
    · exact rewriteFirst?_not_mem (l := [Sym.state q₂, Sym.end_])
        (x := Sym.state q₂) _ (by simp) w (habs q₂ hq)

/-! ## Step 18b: unified halting bridge (as `Outputs`)

If `TM0.step M c = none` (the machine halts), the simulation from any encoding
of `c` reaches a terminal word.  Written-cell halts are immediate; blank-read
halts stutter once (materialise the blank) then halt.  We phrase the
conclusion with the `Outputs` relation, which composes with `Reaches` via
`outputs_of_reaches`. -/

open Turing in
/-- Halting bridge: `TM0.step M c = none` and `EncCfg c w` give `Outputs
(sim M) w v` for some terminal `v` that also encodes `c`. -/
theorem halt_bridge (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) (w : Word (Sym Γ Λ))
    (hstep : TM0.step M c = none) (henc : EncCfg c w) :
    ∃ v, EncCfg c v ∧ Outputs (sim M) w v := by
  obtain ⟨L, R, hTape, rfl⟩ := henc
  obtain ⟨q, T⟩ := c
  simp only at hTape
  subst hTape
  cases R with
  | cons s R' =>
    -- written-cell halt
    have hM : M q s = none := by
      have : TM0.step M ⟨q, Tape.mk₂ L (s :: R')⟩
          = (M q s).map (fun p => ⟨p.1, match p.2 with
              | .move d => (Tape.mk₂ L (s :: R')).move d
              | .write a => (Tape.mk₂ L (s :: R')).write a⟩) := by
        show (M q (Tape.mk₂ L (s :: R')).head).map _ = _
        rw [mk2_head_cons]; rfl
      rw [this] at hstep
      rcases hMv : M q s with _ | v
      · rfl
      · rw [hMv] at hstep; exact absurd hstep (by simp)
    exact ⟨encodeCfg q L (s :: R'), ⟨L, s :: R', rfl, rfl⟩,
      outputs_of_step_halt (step_halt_cons M L q s R' hM)⟩
  | nil =>
    -- blank-read halt: M q default = none; stutter then halt
    have hM : M q (default : Γ) = none := by
      have : TM0.step M ⟨q, Tape.mk₂ L ([] : List Γ)⟩
          = (M q (default : Γ)).map (fun p => ⟨p.1, match p.2 with
              | .move d => (Tape.mk₂ L ([] : List Γ)).move d
              | .write a => (Tape.mk₂ L ([] : List Γ)).write a⟩) := by
        show (M q (Tape.mk₂ L ([] : List Γ)).head).map _ = _
        rw [mk2_head_nil]; rfl
      rw [this] at hstep
      rcases hMv : M q (default : Γ) with _ | v
      · rfl
      · rw [hMv] at hstep; exact absurd hstep (by simp)
    refine ⟨encodeCfg q L [(default : Γ)], ⟨L, [(default : Γ)], ?_, ?_⟩,
      outputs_of_reaches (Reaches.single (step_blank M L q))
        (outputs_of_step_halt (step_halt_cons M L q (default : Γ) [] hM))⟩
    · -- mk₂ L [] = mk₂ L [default] (trailing blank)
      show Tape.mk₂ L ([] : List Γ) = Tape.mk₂ L [(default : Γ)]
      show Tape.mk' (ListBlank.mk L) (ListBlank.mk [])
          = Tape.mk' (ListBlank.mk L) (ListBlank.mk [(default : Γ)])
      congr 1
      apply Quotient.sound'
      exact Or.inl ⟨1, rfl⟩
    · rfl

/-! ## Step 19: run-to-output

Combining `reaches_bridge` and `halt_bridge`: a full halting `TM0` run from
`c` to a halting configuration `d` is simulated by the normal algorithm as an
`Outputs` from any encoding of `c` to an encoding of `d`. -/

open Turing in
/-- The initial configuration `TM0.init l = ⟨default, mk₁ l⟩` is encoded by
`encodeCfg default [] l` (since `mk₁ l = mk₂ [] l`). -/
theorem encCfg_init (l : List Γ) :
    EncCfg (TM0.init l) (encodeCfg (default : Λ) [] l) := by
  refine ⟨[], l, ?_, rfl⟩
  show (TM0.init l).Tape = Tape.mk₂ [] l
  rfl

open Turing in
/-- Run-to-output: if `TM0.Reaches M c d` and `TM0.step M d = none` (a halting
run), then from any encoding `w` of `c` the simulation outputs an encoding of
`d`. -/
theorem run_to_output (M : TM0.Machine Γ Λ) {c d : TM0.Cfg Γ Λ}
    (hreach : TM0.Reaches M c d) (hhalt : TM0.step M d = none)
    {w : Word (Sym Γ Λ)} (henc : EncCfg c w) :
    ∃ v, EncCfg d v ∧ Outputs (sim M) w v := by
  obtain ⟨w', hEnc', hReach'⟩ := reaches_bridge M hreach henc
  obtain ⟨v, hEncv, hOut⟩ := halt_bridge M d w' hhalt hEnc'
  exact ⟨v, hEncv, outputs_of_reaches hReach' hOut⟩

/-! ## Step 20: `TM0.eval` to Markov `Outputs`

Unpacking `TM0.eval` via `mem_eval`: an output in `TM0.eval M l` corresponds
to a halting run, which `run_to_output` turns into a Markov `Outputs`.  We
phrase the output using the *same* representatives `⟨L, R⟩` that encode the
halting configuration, so that the output tape (`right₀ = mk₂`’s right list) and
the produced word share representatives. -/

open Turing in
/-- If `TM0.eval M l` halts with output `out`, then for some state `q` and
representatives `L, R` we have `out = ListBlank.mk R` and the simulation
outputs `encodeCfg q L R` from the encoded initial configuration. -/
theorem eval_to_outputs (M : TM0.Machine Γ Λ) (l : List Γ) (out : ListBlank Γ)
    (hout : out ∈ TM0.eval M l) :
    ∃ (q : Λ) (L R : List Γ),
      out = ListBlank.mk R ∧
      Outputs (sim M) (encodeCfg (default : Λ) [] l) (encodeCfg q L R) := by
  simp only [TM0.eval, Part.mem_map_iff] at hout
  obtain ⟨d, hd_mem, hd_out⟩ := hout
  rw [StateTransition.mem_eval] at hd_mem
  obtain ⟨hreach, hhalt⟩ := hd_mem
  obtain ⟨q, T⟩ := d
  obtain ⟨v, hEncv, hOut⟩ :=
    run_to_output M hreach hhalt (encCfg_init l)
  -- v encodes ⟨q, T⟩ via some representatives L', R' with T = mk₂ L' R'
  obtain ⟨L', R', hTape', hv⟩ := hEncv
  subst hv
  refine ⟨q, L', R', ?_, hOut⟩
  -- out = T.right₀ = (mk₂ L' R').right₀ = mk R'
  rw [← hd_out, hTape']
  show (Tape.mk' (ListBlank.mk L') (ListBlank.mk R')).right₀ = ListBlank.mk R'
  rw [Tape.mk'_right₀]

/-! ## Step 21: capstone for finite-label TM0 machines

The `TM0 → Markov` simulation, packaged: for any finite-alphabet, finite-label
TM0 machine `M`, whenever `M` halts on input `l` with output tape `out`, the
normal algorithm `sim M` outputs the encoding of `out`’s underlying list from
the encoded input.  This is the complete correctness statement for the
mathematically novel step of `Partrec → Markov`; extending it from finite-label
machines to the (support-bounded, infinite-label) machine produced by the
Mathlib `Partrec → TM2 → TM1 → TM0` chain is a separate relabelling step
(`Machine.map_respects`). -/

open Turing in
/-- Capstone: a halting finite-label TM0 computation is simulated by `sim M` as
a Markov `Outputs`, with the output word encoding the halting tape’s right
list. -/
theorem tm0_simulated_by_markov (M : TM0.Machine Γ Λ) (l : List Γ)
    (out : ListBlank Γ) (hout : out ∈ TM0.eval M l) :
    ∃ (q : Λ) (L R : List Γ),
      out = ListBlank.mk R ∧
      Outputs (sim M) (encodeCfg (default : Λ) [] l) (encodeCfg q L R) :=
  eval_to_outputs M l out hout

/-! ## Step 22: concrete instantiation (regression guard)

A sanity check that the whole finite-label pipeline instantiates on a concrete
machine (alphabet `Bool`, labels `Fin 2`): `sim` produces a well-formed
program and the capstone applies with all instances resolved.  This guards
against latent breakage in the composition of the preceding steps. -/

open Turing in
/-- A trivial finite machine that halts immediately. -/
def exampleHaltMachine : TM0.Machine Bool (Fin 2) := fun _ _ => none

open Turing in
/-- The capstone instantiates on the concrete machine. -/
theorem exampleHalt_simulated (l : List Bool) (out : ListBlank Bool)
    (hout : out ∈ TM0.eval exampleHaltMachine l) :
    ∃ (q : Fin 2) (L R : List Bool),
      out = ListBlank.mk R ∧
      Outputs (sim exampleHaltMachine)
        (encodeCfg (default : Fin 2) [] l) (encodeCfg q L R) :=
  tm0_simulated_by_markov exampleHaltMachine l out hout

end ComputabilityEquivalence.MarkovTM0
