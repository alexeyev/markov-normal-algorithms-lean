import ComputabilityEquivalence.Models.PartrecTM2ToTM1
import ComputabilityEquivalence.Models.MarkovTM0Completeness

/-!
# The `Partrec → Markov` spine as an **iff**

`markov_outputs_of_partrec` (`Models/PartrecTM2ToTM1.lean`) is one-directional: whenever
`f n = m`, the compiled Markov normal algorithm produces an output.  `MarkovComputes f`
(`ComputabilityEquivalence/MarkovPartrec.lean`) is an *iff*, so the compiled program must also
be shown **not** to halt when `f n` is undefined.  This file closes that gap at the spine
level:

  `markov_outputs_iff_of_partrec` — for every partial recursive `f : ℕ →. ℕ` there is a single
  code `c` such that, for every `n`, the compiled Markov program **halts on the encoded input
  if and only if `f n` is defined** (and when it is, the forward direction of
  `markov_outputs_of_partrec` pins the output word and its `trList`-encoded value).

Every link of the chain is now two-directional:

* `Markov ← TM0` (restricted machine): `tm0_eval_dom_of_markov_outputs`
  (`Models/MarkovTM0Completeness.lean`) — a Markov output forces a halting `TM0` run.
* restricted `TM0` ← support-bounded `TM0`: `eval_restrict_rev`
  (`Models/MarkovTM0Support.lean`) — the relabelling preserves `Part`-outputs both ways.
* `TM0 ← TM1`: Mathlib's `TM1to0.tr_eval` is an eval-level **equality**, so it transports
  halting in both directions for free.
* `TM1 ← TM2`: Mathlib's `TM2to1.tr_eval_dom` is a domain **iff**.
* `TM2 ← Code`: `tm2_eval_eq` (`Models/PartrecTM2ToTM1.lean`) is an eval-level equality
  (built on Mathlib's `PartrecToTM2.tr_eval`, also an equality).

What this does *not* yet give is `MarkovComputes f` itself: the input word is still the
machine-tape encoding `encodeCfg default [] (trInit K'.main (trList [n]))` rather than
`unary n`, and the output word an `encodeCfg`-shaped machine word rather than `unary m`.
Converting between those (the I/O wrapping, now the *only* remaining gap) is Markov-program
engineering (`Models/PartrecIOWrap.lean`, `Models/PartrecDecoder.lean`),
made radically easier by the replicate trick
(`trList_replicate_zero`, `Models/TrListDecode.lean`): with a code arranged for
`List.replicate · 0` values, both tape encodings are already unary in `Γ'.cons`.
-/

namespace ComputabilityEquivalence

open Turing
open PartrecMiddleJoin
open ComputabilityEquivalence.MarkovTM0
open ComputabilityEquivalence.Markov

/-- **The `Partrec → Markov` spine, both directions.**  For every partial recursive
`f : ℕ →. ℕ` there is a code `c` whose compiled Markov normal algorithm — the *same* program
as in `markov_outputs_of_partrec` — halts on the encoded input for `n` **iff** `f n` is
defined.  The forward direction (with the output value pinned as `trList [m]`) is
`markov_outputs_of_partrec`; the new content here is the converse, assembled from
`tm0_eval_dom_of_markov_outputs`, `eval_restrict_rev`, `TM1to0.tr_eval`,
`TM2to1.tr_eval_dom`, and `tm2_eval_eq`. -/
theorem markov_outputs_iff_of_partrec (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c : ToPartrec.Code,
      letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
      letI : DecidableEq (TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr)) := Classical.decEq _
      letI hSupports : TM1.Supports (TM2to1.tr PartrecToTM2.tr)
          (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)) :=
        TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt)
      letI : Inhabited {x // x ∈ TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
          (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))} :=
        ⟨⟨default, Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr)
          hSupports).1⟩⟩
      ∀ n : ℕ,
        (f n).Dom ↔
          ∃ v, Outputs
            (sim (restrictToSupport (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
              (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
                (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
              (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1)))
            (encodeCfg default [] (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])))
            v := by
  obtain ⟨c, hc⟩ := tm2_eval_eq f hf
  refine ⟨c, ?_⟩
  letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  letI : DecidableEq (TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr)) := Classical.decEq _
  letI hSupports : TM1.Supports (TM2to1.tr PartrecToTM2.tr)
      (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)) :=
    TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt)
  letI : Inhabited {x // x ∈ TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
      (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))} :=
    ⟨⟨default, Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr)
      hSupports).1⟩⟩
  intro n
  constructor
  · -- `f n` defined ⟹ the compiled Markov program halts (forward simulation).
    intro hdom
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.mp hdom
    have hmEq : f n = Part.some m := Part.eq_some_iff.mpr hm
    have hL2 : PartrecToTM2.trList [m] ∈
        TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n]) := by
      rw [hc n, hmEq]
      exact Part.mem_map _ (Part.mem_some m)
    have hdom2 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList [n])).Dom :=
      Part.dom_iff_mem.mpr ⟨_, hL2⟩
    have hdom1 : (TM1.eval (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom :=
      (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList [n])).mpr hdom2
    obtain ⟨L₁, hL₁⟩ := Part.dom_iff_mem.mp hdom1
    obtain ⟨S, L', hadd, _hproj, _hS⟩ :=
      TM2to1.tr_eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n]) hL₁ hL2
    obtain ⟨q, L, R, _hR, hOut⟩ :=
      tm1_supportBounded_simulated_by_markov (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))
        (TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt))
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]))
        (TM2to1.addBottom L') (hadd ▸ hL₁)
    exact ⟨encodeCfg q L R, hOut⟩
  · -- The compiled Markov program halts ⟹ `f n` defined (completeness).
    rintro ⟨v, hout⟩
    obtain ⟨q, L, R, _hv, hmem⟩ :=
      tm0_eval_dom_of_markov_outputs
        (restrictToSupport (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
          (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
            (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
          (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1))
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])) v hout
    have hmem' : ListBlank.mk R ∈ TM0.eval (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])) :=
      eval_restrict_rev (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
        (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
          (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
        (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1)
        (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports)
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]))
        (ListBlank.mk R) hmem
    rw [TM1to0.tr_eval] at hmem'
    have hdom1 : (TM1.eval (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom :=
      Part.dom_iff_mem.mpr ⟨_, hmem'⟩
    have hdom2 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList [n])).Dom :=
      (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList [n])).mp hdom1
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hdom2
    rw [hc n, Part.mem_map_iff] at hw
    obtain ⟨mv, hmv, -⟩ := hw
    exact Part.dom_iff_mem.mpr ⟨mv, hmv⟩

end ComputabilityEquivalence
