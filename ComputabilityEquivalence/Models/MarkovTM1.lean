import ComputabilityEquivalence.Models.MarkovTM0Support

/-!
# `TM1 → Markov` for finitely-supported machines

Composing the support-bounded `TM0 → Markov` capstone
(`tm0_supportBounded_simulated_by_markov`) with Mathlib's `TM1 → TM0`
translation gives the simulation of an arbitrary **finitely-supported TM1
machine** by a Markov normal algorithm.

The two Mathlib facts used are both already proved there:

* `Turing.TM1to0.tr_eval` — `TM0.eval (tr M) l = TM1.eval M l` (eval preserved);
* `Turing.TM1to0.tr_supports` — a `TM1.Supports M S` machine translates to a TM0
  machine supported by the **finite** `Finset` `trStmts M S`, even though the
  target label type `Λ' M = Option (TM1.Stmt …) × σ` is infinite.

`Λ' M` carries host functions (`Γ → σ → Γ`, …) so it has no `DecidableEq`; the
alphabet decidability required by the Markov `step` is supplied classically.
This is harmless: `MarkovComputes`/`Markov.Outputs` are `Prop`s, so no
computation is performed on the simulating program at this layer (the final
flattening to `Fin (k+1)` restores a decidable, honest alphabet).

This is the last machine-model reduction before the `Partrec → TM2 → TM1`
Mathlib chain: with it in hand, `Partrec → Markov` reduces to (i) obtaining a
finitely-supported TM1 machine for a partial recursive function and (ii)
matching the tape/`List ℕ` input–output encodings.
-/

namespace ComputabilityEquivalence.MarkovTM0

open Turing
open ComputabilityEquivalence.Markov

section TM1

variable {Γ Λ σ : Type} [Fintype Γ] [DecidableEq Γ] [Inhabited Γ] [Inhabited Λ]
  [Inhabited σ] [Fintype σ]

/-- **`TM1 → Markov` (support-bounded).**  For any TM1 machine `M` over a finite
tape alphabet and finite variable store, confined to a finite `Finset S` of
labels (`TM1.Supports M S`), every halting run on input `l` is a Markov
`Outputs` of `sim` applied to the finite relabelling of the Mathlib translation
`TM1to0.tr M`.  Assembled from `TM1to0.tr_eval`, `TM1to0.tr_supports`, and
`tm0_supportBounded_simulated_by_markov`. -/
theorem tm1_supportBounded_simulated_by_markov
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (ss : TM1.Supports M S)
    (l : List Γ) (out : ListBlank Γ) (hout : out ∈ TM1.eval M l) :
    letI : DecidableEq (TM1to0.Λ' M) := Classical.decEq _
    letI : Inhabited {x // x ∈ TM1to0.trStmts M S} :=
      ⟨⟨default, Finset.mem_coe.mp (TM1to0.tr_supports M ss).1⟩⟩
    ∃ (q : {x // x ∈ TM1to0.trStmts M S}) (L R : List Γ),
      out = ListBlank.mk R ∧
      Outputs
        (sim (restrictToSupport (TM1to0.tr M) (TM1to0.trStmts M S)
          (Finset.mem_coe.mp (TM1to0.tr_supports M ss).1)))
        (encodeCfg default [] l) (encodeCfg q L R) := by
  letI : DecidableEq (TM1to0.Λ' M) := Classical.decEq _
  have hout0 : out ∈ TM0.eval (TM1to0.tr M) l := by
    rw [TM1to0.tr_eval]; exact hout
  exact tm0_supportBounded_simulated_by_markov (TM1to0.tr M) (TM1to0.trStmts M S)
    (Finset.mem_coe.mp (TM1to0.tr_supports M ss).1) (TM1to0.tr_supports M ss) l out hout0

end TM1

end ComputabilityEquivalence.MarkovTM0
