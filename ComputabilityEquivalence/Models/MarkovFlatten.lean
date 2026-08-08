import ComputabilityEquivalence.Models.MarkovBasic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

/-!
# Flattening a finite Markov alphabet to `Fin (k + 1)`

`MarkovComputes` (`ComputabilityEquivalence.MarkovPartrec`) quantifies over programs whose
alphabet is **literally** `Fin (k + 1)` for some `k`, with the designated unary tally letter
`(0 : Fin (k + 1))`.  Machine-derived programs instead naturally live over ad hoc finite
alphabets — sums of tape symbols, control states, sentinels, support subtypes, ....

This file supplies the general-purpose "last mechanical step": given *any* finite,
decidable-equality alphabet `α` and a chosen letter `a₀ : α`, there is an injective
`φ : α → Fin (Fintype.card α - 1 + 1)` with `φ a₀ = 0`, and relabelling a program along it
preserves `Outputs` **exactly** — this is `Markov.outputs_map_iff`, already proved, applied to
an explicit injection rather than an abstract one.  Composed with `outputs_map_iff`, unary
numerals over `a₀` transport to the literal `Fin (k + 1)` numerals `MarkovComputes` wants.

This is the alphabet-flattening step of both compilation routes, as a
standalone, reusable mechanism.  It does **not** by itself finish `PartrecToMarkovStatement`:
applying it to the machine-derived program also needs (a) the output-decode bridge translating
`PartrecToTM2.trList`-encoded values into unary, and (b) a completeness/non-halting-transport
fact for the `TM0 → Markov` simulation (`Models/MarkovTM0.lean` only proves the forward
direction — "the source machine halting implies the simulated Markov program halts with the
corresponding output" — not the converse "the Markov program halting implies the source
machine halts").

`exists_flatten_unary_strict` additionally carries *total divergence* across the relabelling —
"the flattened program has no output word at all", including words outside the image of the
relabelling — which `outputs_map_iff` cannot express and which the textbook inapplicability
convention for normal algorithms needs.  It rests on `Markov.not_outputs_relabel_of_not_outputs`
(`Models/MarkovBasic.lean`).

Both were open when this file was written and have since been closed: (b) by
`Models/MarkovTM0Completeness.lean` (`tm0_eval_dom_of_markov_outputs`) together with
`Models/MarkovTM0Support.lean`'s `eval_restrict_rev`, and (a) by the replicate-I/O route of
`Models/ReplicateCode.lean` plus the Markov-level encoder and decoder of
`Models/PartrecIOWrap.lean` and `Models/PartrecDecoder.lean`.  The flattening is applied, as the
last step of the whole development, in `Models/PartrecMarkovFinal.lean`: the capstone chain
`markovSpoke` ← `partrecToMarkovStatement` ← `partrec_to_markovComputes` ←
`partrec_to_markovComputesStrict` ← `markovComputesStrict_of_glued` goes through
`exists_flatten_unary_strict`.  (`exists_flatten_unary` and the corresponding
`markovComputes_of_glued_unary_iff` are the non-strict variants, kept as the minimal statement of
the step; they are not on that chain.)
-/

namespace ComputabilityEquivalence.Markov

variable {α : Type} [Fintype α] [DecidableEq α]

/-- An injective map from a finite alphabet into `Fin (Fintype.card α)`, sending a chosen letter
`a₀` to `0`: Mathlib's canonical bijection `Fintype.equivFinOfCardEq`, post-composed with the
transposition swapping `0` and the image of `a₀`. -/
noncomputable def flattenEquiv (a₀ : α) {k : ℕ} (hk : Fintype.card α = k + 1) : α ≃ Fin (k + 1) :=
  (Fintype.equivFinOfCardEq hk).trans
    (Equiv.swap (Fintype.equivFinOfCardEq hk a₀) 0)

@[simp] theorem flattenEquiv_apply_self (a₀ : α) {k : ℕ} (hk : Fintype.card α = k + 1) :
    flattenEquiv a₀ hk a₀ = 0 := by
  simp [flattenEquiv, Equiv.swap_apply_left]

/-- `Fintype.card α` is a successor whenever `α` has a distinguished element `a₀`. -/
theorem card_eq_succ (a₀ : α) : ∃ k, Fintype.card α = k + 1 :=
  Nat.exists_eq_succ_of_ne_zero (@Fintype.card_ne_zero α _ ⟨a₀⟩)

/-- **Alphabet flattening.**  Given a finite-alphabet Markov program `p` and a designated letter
`a₀`, there is a `k` and an injective relabelling into `Fin (k + 1)` — sending `a₀` to the unary
tally letter `0` — under which `Outputs` transports exactly (in particular, unary numerals over
`a₀` transport to the literal `Fin (k+1)` unary numerals of `MarkovComputes`). -/
theorem exists_flatten (p : Program α) (a₀ : α) :
    ∃ (k : ℕ) (φ : α → Fin (k + 1)), φ a₀ = 0 ∧
      ∀ w v : Word α,
        Outputs (relabel φ p) (w.map φ) (v.map φ) ↔ Outputs p w v := by
  obtain ⟨k, hk⟩ := card_eq_succ a₀
  refine ⟨k, flattenEquiv a₀ hk, flattenEquiv_apply_self a₀ hk, fun w v => ?_⟩
  exact outputs_map_iff (fun _ _ h => (flattenEquiv a₀ hk).injective h) p w v

/-- **Flattening, strict edition: the graph condition *plus* divergence transport.**

`exists_flatten_unary` only transports `Outputs` between words that are literally in the image of
the relabelling, so on its own it says nothing about what the flattened program does on inputs
where the original program diverges: *a priori* the flattened program could output some word over
`Fin (k+1)` that is not `φ`-image of anything.  `Markov.not_outputs_relabel_of_not_outputs` rules
that out, because `run_map` makes the flattened run the pointwise image of the original run.

The second conjunct is what makes the `MarkovComputes` "unary in, unary out" convention faithful:
on a divergent input the constructed program produces **no output whatsoever**, not merely no
*unary* output. -/
theorem exists_flatten_unary_strict (p : Program α) (a₀ : α) :
    ∃ (k : ℕ) (φ : α → Fin (k + 1)),
      (∀ n m : ℕ,
        Outputs (relabel φ p) (List.replicate n (0 : Fin (k + 1)))
            (List.replicate m (0 : Fin (k + 1)))
          ↔ Outputs p (List.replicate n a₀) (List.replicate m a₀)) ∧
      (∀ n : ℕ, (∀ v : Word α, ¬ Outputs p (List.replicate n a₀) v) →
        ∀ w : Word (Fin (k + 1)),
          ¬ Outputs (relabel φ p) (List.replicate n (0 : Fin (k + 1))) w) := by
  obtain ⟨k, hk⟩ := card_eq_succ a₀
  refine ⟨k, flattenEquiv a₀ hk, fun n m => ?_, fun n hno w => ?_⟩
  · have hn : (List.replicate n a₀).map (flattenEquiv a₀ hk)
        = List.replicate n (0 : Fin (k + 1)) := by simp
    have hm : (List.replicate m a₀).map (flattenEquiv a₀ hk)
        = List.replicate m (0 : Fin (k + 1)) := by simp
    rw [← hn, ← hm]
    exact outputs_map_iff (fun _ _ h => (flattenEquiv a₀ hk).injective h) p _ _
  · have hn : (List.replicate n a₀).map (flattenEquiv a₀ hk)
        = List.replicate n (0 : Fin (k + 1)) := by simp
    rw [← hn]
    exact not_outputs_relabel_of_not_outputs
      (fun _ _ h => (flattenEquiv a₀ hk).injective h) p hno w

/-- Specialised to unary numerals: flattening turns the program's behaviour on `a₀`-unary words
into behaviour on literal `Fin (k+1)`-unary words, which is exactly the shape `MarkovComputes`
quantifies over.  This is `exists_flatten_unary_strict` with the divergence clause forgotten; the
final assembly (`Models/PartrecMarkovFinal.lean`) uses the strict form. -/
theorem exists_flatten_unary (p : Program α) (a₀ : α) :
    ∃ (k : ℕ) (φ : α → Fin (k + 1)),
      ∀ n m : ℕ,
        Outputs (relabel φ p) (List.replicate n (0 : Fin (k + 1)))
            (List.replicate m (0 : Fin (k + 1)))
          ↔ Outputs p (List.replicate n a₀) (List.replicate m a₀) :=
  let ⟨k, φ, hiff, _⟩ := exists_flatten_unary_strict p a₀
  ⟨k, φ, hiff⟩

end ComputabilityEquivalence.Markov
