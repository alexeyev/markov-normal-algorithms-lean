import ComputabilityEquivalence.Models.PartrecGlue
import ComputabilityEquivalence.Models.MarkovFlatten
import ComputabilityEquivalence.MarkovPartrec
import Mathlib.Data.Fintype.Sum

/-!
# `PartrecToMarkovStatement`: every partial recursive function is a Markov normal algorithm

The final assembly.  `Models/PartrecGlue.lean` proved that the glued program `gluedProg coreSim`
carries `unary n` to `unary m` whenever the core simulation carries the machine's encoded input
for `n` to a halted configuration whose output stack has `m` cells, and that it diverges wherever
the core simulation does.  `Models/ReplicateCode.lean` produced, for each partial recursive `f`, a
concrete machine whose core simulation does exactly that.  This file joins them and flattens the
resulting ad-hoc alphabet into `Fin (k + 1)` with `Markov.exists_flatten_unary_strict`.

## Why the backward direction needs its own argument

`MarkovComputes f` is an **iff**: `m ∈ f n ↔ Outputs p (unary n) (unary m)`.  The forward half is
`gluedProg_outputs`.  The backward half splits on `(f n).Dom`:

* if `f n` converges, its value `m'` also satisfies the forward half, so the program outputs both
  `unary m` and `unary m'`; `Markov.outputs_unique` forces `unary m = unary m'`, and comparing
  lengths gives `m = m'`;
* if `f n` diverges, `Models/ReplicateCode.lean`'s halting iff says the core simulation has no
  output at all, so `not_outputs_gluedProg_of_not_outputs` (`Models/PartrecGlue.lean`) says the
  glued program has none from the relabelled initial configuration — which is exactly the encoder's
  target word, and `Markov.outputs_of_reaches_of_outputs` (`Models/MarkovFrame.lean`) moves the
  assumed output there along `gluedProg_reaches_target`.  That composite is packaged below as
  `not_outputs_gluedProg_of_diverges`.

Only the first bullet uses determinism; the second is where the halting **iff** of the spine (as
opposed to a mere halting implication) is finally consumed.
-/

namespace ComputabilityEquivalence

open Turing
open ComputabilityEquivalence.Markov
open ComputabilityEquivalence.MarkovTM0

variable {Λ1to0 : Type} [Fintype Λ1to0] [DecidableEq Λ1to0] [Inhabited Λ1to0]

/-! ## The graph condition over the machine's own alphabet -/

/-- **Total divergence of the glued program, from the unary input word.**

When the core simulation has no output at all from its encoded initial configuration, the glued
program has no output at all from `List.replicate n tallyL` — for *any* candidate output word `w`,
not merely for unary ones.

`not_outputs_gluedProg_of_not_outputs` states this from the encoder's *target* word
`(init n).map Sum.inl`; `gluedProg_reaches_target` plus `Markov.outputs_of_reaches_of_outputs`
pull it back along the encoder phase to the unary input word. -/
theorem not_outputs_gluedProg_of_diverges (coreSim : Program (FullSym Λ1to0))
    (hlhs : ∀ r ∈ coreSim, r.lhs ≠ [])
    (init : ℕ → Word (FullSym Λ1to0))
    (hinit : ∀ n, init n = MarkovTM0.encodeCfg (default : Λ1to0) [] (machTapeInit n))
    (n : ℕ) (hdiv : ¬ ∃ v, Outputs coreSim (init n) v) (w : Word (Λfull Λ1to0)) :
    ¬ Outputs (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0)) w := by
  intro hout
  have htgt : (target n : Word (Λfull Λ1to0))
      = (init n).map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) := by
    rw [hinit n]; exact target_eq_map_encodeCfg n
  have hmoved : Outputs (gluedProg coreSim) (target n) w :=
    outputs_of_reaches_of_outputs (gluedProg_reaches_target hlhs n) hout
  rw [htgt] at hmoved
  exact not_outputs_gluedProg_of_not_outputs hdiv _ hmoved

/-- **The glued program's unary graph is exactly `f`.**  The machine's *behaviour* has been
abstracted away into the two semantic hypotheses `hval` (whenever `f n = m`, the core simulation
halts with an `m`-cell output stack) and `hdom` (the core simulation halts *iff* `f n` converges),
which correspond to the two clauses `markov_outputs_iff_of_partrec_replicate`
(`Models/ReplicateCode.lean`) supplies — `hdom` verbatim, `hval` after `getI_main_of_hproj` and
`trList_replicate_zero` turn that clause's abstract stack projection into a pointwise
`K'.main`-`cons` count.

Three *syntactic* hypotheses about the core simulation remain, and are discharged for the concrete
program by `sim_rules_terminal_false` / `sim_rules_lhs_ne_nil` / `trInit_replicate_one`: `hterm`
(no terminal rules), `hlhs` (no empty left sides) and `hinit` (the initial word is the encoded
initial configuration). -/
theorem gluedProg_unary_iff (coreSim : Program (FullSym Λ1to0)) (f : ℕ →. ℕ)
    (hterm : ∀ r ∈ coreSim, r.terminal = false) (hlhs : ∀ r ∈ coreSim, r.lhs ≠ [])
    (init : ℕ → Word (FullSym Λ1to0))
    (hinit : ∀ n, init n = MarkovTM0.encodeCfg (default : Λ1to0) [] (machTapeInit n))
    (hval : ∀ n m : ℕ, f n = Part.some m →
      ∃ (q : Λ1to0) (L R : List BigΓ'),
        (∀ i, (R.getI i).2 PartrecToTM2.K'.main =
          if i < m then some PartrecToTM2.Γ'.cons else none) ∧
        Outputs coreSim (init n) (MarkovTM0.encodeCfg q L R))
    (hdom : ∀ n, (f n).Dom ↔ ∃ v, Outputs coreSim (init n) v) :
    ∀ n m : ℕ, m ∈ f n ↔
      Outputs (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0))
        (List.replicate m tallyL) := by
  -- The forward half, isolated because the backward half re-uses it at the value `(f n).get _`.
  have forward : ∀ n m : ℕ, m ∈ f n →
      Outputs (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0))
        (List.replicate m tallyL) := by
    intro n m hmem
    obtain ⟨q, L, R, hm, hout⟩ := hval n m (Part.eq_some_iff.mpr hmem)
    rw [hinit n] at hout
    exact gluedProg_outputs coreSim hterm hlhs n m q L R hm hout
  intro n m
  refine ⟨forward n m, fun hout => ?_⟩
  by_cases hd : (f n).Dom
  · -- Convergent case: determinism pins `m` to the actual value.
    have hmem' : (f n).get hd ∈ f n := Part.get_mem hd
    have hlen := outputs_unique hout (forward n ((f n).get hd) hmem')
    have : m = (f n).get hd := by simpa using congrArg List.length hlen
    rw [this]
    exact hmem'
  · -- Divergent case: the glued program cannot have produced anything.
    exact absurd hout
      (not_outputs_gluedProg_of_diverges coreSim hlhs init hinit n
        (fun h => hd ((hdom n).mpr h)) _)

/-- **`MarkovComputes` over a genuinely finite alphabet.**  `Markov.exists_flatten_unary` performs
the mechanical alphabet step: `Λfull Λ1to0` is finite with decidable equality, so it injects into
`Fin (k + 1)` sending the tally letter to `0`, and `Markov.outputs_map_iff` transports the graph
condition exactly.

This is the non-strict variant, kept as the minimal statement of the step; the final assembly goes
through `markovComputesStrict_of_glued` below instead, which also carries inapplicability. -/
theorem markovComputes_of_glued_unary_iff (coreSim : Program (FullSym Λ1to0)) (f : NatPFun)
    (h : ∀ n m : ℕ, m ∈ f n ↔
      Outputs (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0))
        (List.replicate m tallyL)) :
    MarkovComputes f := by
  obtain ⟨k, φ, hφ⟩ :=
    Markov.exists_flatten_unary (gluedProg coreSim) (tallyL : Λfull Λ1to0)
  exact ⟨k, relabel φ (gluedProg coreSim), fun n m => (h n m).trans (hφ n m).symm⟩

/-- **`MarkovComputesStrict` over a genuinely finite alphabet.**  As
`markovComputes_of_glued_unary_iff`, but additionally carrying inapplicability across the
flattening: `Markov.exists_flatten_unary_strict` transports "no output word at all", which
`Markov.exists_flatten_unary` alone cannot do (it only relates output words that are `φ`-images). -/
theorem markovComputesStrict_of_glued (coreSim : Program (FullSym Λ1to0)) (f : NatPFun)
    (h : ∀ n m : ℕ, m ∈ f n ↔
      Outputs (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0))
        (List.replicate m tallyL))
    (hdiv : ∀ n : ℕ, ¬ (f n).Dom →
      ∀ w : Word (Λfull Λ1to0),
        ¬ Outputs (gluedProg coreSim) (List.replicate n (tallyL : Λfull Λ1to0)) w) :
    MarkovComputesStrict f := by
  obtain ⟨k, φ, hgraph, hno⟩ :=
    Markov.exists_flatten_unary_strict (gluedProg coreSim) (tallyL : Λfull Λ1to0)
  exact ⟨k, relabel φ (gluedProg coreSim),
    fun n m => (h n m).trans (hgraph n m).symm,
    fun n hn w => hno n (hdiv n hn) w⟩

/-! ## The compilation direction

The four `letI`s below are exactly the ones `markov_outputs_iff_of_partrec_replicate`'s statement
carries: the code `c` fixes a default `PartrecToTM2.Λ'`, the `TM1to0` state type has no decidable
equality except classically, `hSupports` is the support proof the restriction needs, and the
support subtype is inhabited because the machine's initial state lies in its own support.  They are
re-introduced here so the concrete `Λ1to0 := {x // x ∈ TM1to0.trStmts …}` picks up the instances
`gluedProg` demands. -/

/-- **Every partial recursive function is computed by a Markov normal algorithm, in the strict
(inapplicability) convention.**

Besides the graph condition, the constructed program has *no output word at all* on the unary
numeral of every `n` outside `f`'s domain.  Both goals consume the `←` half of the spine's halting
**iff** (`(hstmt n).2`): `gluedProg_unary_iff` uses it in its divergent branch to rule out a
*unary* output, and the second goal here uses it again to rule out *every* output word, which
`markovComputesStrict_of_glued` then carries across the alphabet flattening.  (Determinism, not
the halting iff, is what pins the value in the convergent branch.) -/
theorem partrec_to_markovComputesStrict (f : NatPFun) (hf : Nat.Partrec f) :
    MarkovComputesStrict f := by
  obtain ⟨c, hstmt⟩ := markov_outputs_iff_of_partrec_replicate f hf
  letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  letI : DecidableEq (TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr)) := Classical.decEq _
  letI hSupports : TM1.Supports (TM2to1.tr PartrecToTM2.tr)
      (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)) :=
    TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt)
  letI : Inhabited {x // x ∈ TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
      (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))} :=
    ⟨⟨default, Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1⟩⟩
  refine markovComputesStrict_of_glued
    (sim (restrictToSupport (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
      (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
      (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1)))
    f ?_ ?_
  · refine gluedProg_unary_iff _ f (sim_rules_terminal_false _) (sim_rules_lhs_ne_nil _)
      (fun n => MarkovTM0.encodeCfg default []
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1))))
      (fun n => by rw [trInit_replicate_one]) ?_ (fun n => (hstmt n).2)
    intro n m hm
    obtain ⟨S, L', q, L, R, hS, hproj, hR, hout⟩ := (hstmt n).1 m hm
    exact ⟨q, L, R,
      getI_main_of_hproj S L' R m (by rw [hS]; exact trList_replicate_zero m) hproj hR, hout⟩
  · exact fun n hn w =>
      not_outputs_gluedProg_of_diverges _ (sim_rules_lhs_ne_nil _)
        (fun n => MarkovTM0.encodeCfg default []
          (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1))))
        (fun n => by rw [trInit_replicate_one]) n
        (fun h => hn ((hstmt n).2.mpr h)) w

/-- **Every partial recursive function is computed by a Markov normal algorithm.**  This is
`PartrecToMarkovStatement` — the direction left open by `ComputabilityEquivalence.MarkovPartrec`.
It is `partrec_to_markovComputesStrict` with the inapplicability clause forgotten. -/
theorem partrec_to_markovComputes (f : NatPFun) (hf : Nat.Partrec f) : MarkovComputes f :=
  MarkovComputes.of_strict (partrec_to_markovComputesStrict f hf)

/-- The Markov spoke of the equivalence graph, now unconditional. -/
theorem partrecToMarkovStatement : PartrecToMarkovStatement :=
  partrec_to_markovComputes

/-- **`MarkovComputes` is exactly `Nat.Partrec`.**  Combining the compilation direction proved here
with `markov_to_partrec` (`ComputabilityEquivalence/MarkovPartrec.lean`) closes the spoke. -/
theorem markovSpoke : PartrecSpoke MarkovComputes :=
  markovSpoke_of_partrecToMarkov partrecToMarkovStatement

/-- **The spoke also holds at the strict, textbook-convention level.**  The interpretation
direction factors through `MarkovComputes.of_strict` (a strict program is in particular a graph
program) and `markov_to_partrec`; the compilation direction is `partrec_to_markovComputesStrict`
itself.  So requiring inapplicability off the domain changes nothing extensionally. -/
theorem markovSpokeStrict : PartrecSpoke MarkovComputesStrict :=
  ⟨fun {f} =>
    ⟨fun h => markov_to_partrec (MarkovComputes.of_strict h),
     fun hf => partrec_to_markovComputesStrict f hf⟩⟩

/-- **The graph convention and the strict convention agree extensionally**: a function is
computed by *some* Markov program under the loose "unary graph" reading iff it is computed by
*some* (possibly different) program that is moreover inapplicable off the domain.  Both classes
are exactly the partial recursive functions, so the "Convention caveat" documented at
`MarkovComputes` (`ComputabilityEquivalence/MarkovPartrec.lean`) costs no generality. -/
theorem markovComputes_iff_strict (f : NatPFun) :
    MarkovComputes f ↔ MarkovComputesStrict f :=
  markovSpoke.iff_partrec.trans markovSpokeStrict.iff_partrec.symm

end ComputabilityEquivalence
