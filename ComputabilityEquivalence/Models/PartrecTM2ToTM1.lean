import ComputabilityEquivalence.Models.PartrecToTM2
import ComputabilityEquivalence.Models.MarkovTM1

/-!
# The `TM2 → TM1` middle join for `PartrecToTM2`

`PartrecToTM2` fixes one universal TM2 machine `tr : Λ' → Stmt'` and runs a specific code `c`
by entering at the **code-specific** label `trNormal c Cont'.halt`, not at `Λ'`'s own
`default`.  Mathlib's generic `TM2 → TM1` translation lemmas (`TM2to1.tr_eval`,
`TM2to1.tr_eval_dom`, `TM2to1.tr_supports`, `TM2to1.trCfg_init`) are all stated against
`TM2.init`/`TM2.eval`, which always start at `default`.  The standard fix — the one Mathlib's
own `PartrecToTM2.tr_supports` proof uses internally — is to **locally override**
`Inhabited Λ'` to `⟨trNormal c Cont'.halt⟩` for the code `c` at hand; under that local
instance, `PartrecToTM2.init c v` and `PartrecToTM2.halt`'s stack projection become literally
`TM2.init`/`TM2.eval` at the designated input/output stack `K'.main`, and all of Mathlib's
generic machinery applies unmodified.

This file supplies the one missing instance (`Fintype PartrecToTM2.K'` — `TM2`'s own semantics
never need to enumerate the stack index type, but the finite-alphabet side of `TM2 → TM1`
does), establishes the `init`/`halt` identifications, and composes through to a TM1-level
eval fact and finally to a Markov `Outputs` fact via `tm1_supportBounded_simulated_by_markov`.

The output value is carried through only as far as `PartrecToTM2.trList [m]` (a `List Γ'`,
Mathlib's internal encoding of the numeral `m`) sitting on the `K'.main`-projected stack of the
halting configuration — decoding that encoding into the Markov project's own `unary`
convention is the separate, harder "output decode" problem (`Models/TrListDecode.lean`,
`Models/PartrecDecoder.lean`), deliberately not attempted here.
-/

namespace ComputabilityEquivalence

open Turing

/-- `PartrecToTM2.K'` (the four-element stack-index type) is finite.  Mathlib derives
`DecidableEq`/`Inhabited` for it but not `Fintype`, since `TM2`'s own semantics only ever
*index* stacks by `k : K`, never enumerate `K` itself.  The `TM2 → TM1` translation's tape
alphabet `TM2to1.Γ' K Γ := Bool × ∀ k, Option (Γ k)` does need `Fintype K` (to get
`Fintype (TM2to1.Γ' K Γ)`, and from there the finite tape alphabet the rest of the Markov
bridge requires). -/
instance instFintypePartrecToTM2K' : Fintype Turing.PartrecToTM2.K' where
  elems := {Turing.PartrecToTM2.K'.main, Turing.PartrecToTM2.K'.rev,
    Turing.PartrecToTM2.K'.aux, Turing.PartrecToTM2.K'.stack}
  complete := by intro k; cases k <;> decide

/-- `DecidableEq` for the composed `TM2 → TM1` tape alphabet at `PartrecToTM2`'s concrete `K'`
and `Γ'`.  This *should* follow automatically from `Fintype K'`/`DecidableEq K'`/`DecidableEq Γ'`
via the generic Pi-type instance, but instance search does not see through the unreduced
family application `(fun _ => Γ') k`; supplying it via `inferInstanceAs` (which elaborates,
rather than pattern-matches, the target type) sidesteps that. -/
instance instDecidableEqPartrecToTM2Γ' :
    DecidableEq (Turing.TM2to1.Γ' Turing.PartrecToTM2.K'
      (fun _ : Turing.PartrecToTM2.K' => Turing.PartrecToTM2.Γ')) :=
  inferInstanceAs (DecidableEq (Bool × ∀ _ : Turing.PartrecToTM2.K', Option Turing.PartrecToTM2.Γ'))

namespace PartrecMiddleJoin

open PartrecToTM2

/-- Under the code-specific entry point `trNormal c Cont'.halt`, `PartrecToTM2.init` coincides
with Mathlib's generic `TM2.init` at the designated input/output stack `K'.main`. -/
theorem init_eq (c : ToPartrec.Code) (v : List ℕ) :
    letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
    init c v = TM2.init (Γ := fun _ : K' => Γ') K'.main (trList v) := by
  letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  show init c v = TM2.init (Γ := fun _ : K' => Γ') K'.main (trList v)
  unfold TM2.init init
  congr 1
  funext k
  cases k <;> rfl

/-- The `K'.main` stack of a halting configuration is exactly the `trList`-encoded output. -/
theorem halt_stk_main (v : List ℕ) : (halt v).stk K'.main = trList v := rfl

/-- `PartrecToTM2.tr`'s per-code eval fact, restated through Mathlib's generic `TM2.eval`
(the projected-stack evaluator that `TM2to1.tr_eval`/`tr_eval_dom` are stated against). -/
theorem tm2_eval_eq (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c : ToPartrec.Code,
      letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
      ∀ n : ℕ, TM2.eval tr K'.main (trList [n]) = Part.map (fun m => trList [m]) (f n) := by
  obtain ⟨c, hc⟩ := tm2_eval_of_partrec f hf
  refine ⟨c, ?_⟩
  letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  intro n
  show (StateTransition.eval (TM2.step tr) (TM2.init K'.main (trList [n]))).map
      (fun cfg => cfg.stk K'.main) = Part.map (fun m => trList [m]) (f n)
  rw [← init_eq c [n], hc n]
  show Part.map (fun cfg => cfg.stk K'.main) (Part.map (fun m => halt [m]) (f n))
      = Part.map (fun m => trList [m]) (f n)
  rw [Part.map_map]
  congr 1

end PartrecMiddleJoin

open PartrecMiddleJoin

/-- **`TM2 → TM1` for `PartrecToTM2`.**  The Mathlib translation `TM2to1.tr PartrecToTM2.tr`,
started on the code-specific initial tape `TM2to1.trInit K'.main (trList [n])`, has a defined
`TM1.eval` output whenever `f n` is, and that output's `K'.main`-projected stack (after peeling
off the `addBottom` stack-bottom marker) is `trList [m]`. -/
theorem tm1_eval_of_partrec (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c : ToPartrec.Code,
      letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
      ∀ n m, f n = Part.some m →
        ∃ (S : ∀ _ : PartrecToTM2.K', List PartrecToTM2.Γ')
          (L' : ListBlank (∀ _ : PartrecToTM2.K', Option PartrecToTM2.Γ')),
          TM2to1.addBottom L' ∈ TM1.eval (TM2to1.tr PartrecToTM2.tr)
              (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])) ∧
          (∀ k, L'.map (Turing.proj k) = ListBlank.mk ((S k).map some).reverse) ∧
          S PartrecToTM2.K'.main = PartrecToTM2.trList [m] := by
  obtain ⟨c, hc⟩ := tm2_eval_eq f hf
  refine ⟨c, ?_⟩
  letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  intro n m hm
  have hL2 : PartrecToTM2.trList [m] ∈
      TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n]) := by
    rw [hc n, hm]
    exact Part.mem_map _ (Part.mem_some m)
  have hdom : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom :=
    Part.dom_iff_mem.mpr ⟨_, hL2⟩
  have hdom1 : (TM1.eval (TM2to1.tr PartrecToTM2.tr)
      (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom :=
    (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n])).mpr hdom
  obtain ⟨L₁, hL₁⟩ := Part.dom_iff_mem.mp hdom1
  obtain ⟨S, L', hadd, hproj, hS⟩ :=
    TM2to1.tr_eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n]) hL₁ hL2
  exact ⟨S, L', hadd ▸ hL₁, hproj, hS⟩

open ComputabilityEquivalence.MarkovTM0
open ComputabilityEquivalence.Markov

/-- **`Partrec → Markov`, machine spine complete.**  For every partial recursive `f`, some
code `c`'s translated machine — run through the *entire* `TM2 → TM1 → TM0` Mathlib spine and
then the support-bounded `TM0 → Markov` capstone — is Markov-simulated: whenever `f n = m`,
the resulting Markov normal algorithm reaches an output configuration whose halting state
carries (via `L'`'s stack projection) the `trList`-encoded value `[m]` on the `K'.main` stack.

This is the middle machine-spine join: the sole
missing ingredient was the `Fintype PartrecToTM2.K'` instance plus the code-specific
`Inhabited Λ'` override that makes `PartrecToTM2.init`/`.halt` line up with Mathlib's generic
`TM2.init`/`TM2.eval`.  What remains beyond this (deliberately not attempted here) is decoding
`trList`/`S K'.main` into the project's own `unary` convention, and flattening the (finite but
unwieldy) alphabet `TM2to1.Γ' K' (fun _ => Γ')` down to `Fin (k+1)`. -/
theorem markov_outputs_of_partrec (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c : ToPartrec.Code,
      letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
      ∀ n m, f n = Part.some m →
        ∃ (S : ∀ _ : PartrecToTM2.K', List PartrecToTM2.Γ')
          (L' : ListBlank (∀ _ : PartrecToTM2.K', Option PartrecToTM2.Γ')),
          S PartrecToTM2.K'.main = PartrecToTM2.trList [m] ∧
          letI : DecidableEq (TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr)) := Classical.decEq _
          letI hSupports : TM1.Supports (TM2to1.tr PartrecToTM2.tr)
              (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)) :=
            TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt)
          letI : Inhabited {x // x ∈ TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
              (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))} :=
            ⟨⟨default, Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr)
              hSupports).1⟩⟩
          ∃ (q : {x // x ∈ TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
                (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))})
            (L R : List (TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ'))),
            TM2to1.addBottom L' = ListBlank.mk R ∧
            Outputs
              (sim (restrictToSupport (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
                (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
                  (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
                (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1)))
              (encodeCfg default [] (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])))
              (encodeCfg q L R) := by
  obtain ⟨c, hc⟩ := tm1_eval_of_partrec f hf
  refine ⟨c, ?_⟩
  letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  intro n m hm
  obtain ⟨S, L', hout, _hproj, hS⟩ := hc n m hm
  refine ⟨S, L', hS, ?_⟩
  exact tm1_supportBounded_simulated_by_markov (TM2to1.tr PartrecToTM2.tr)
    (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))
    (TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt))
    (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]))
    (TM2to1.addBottom L') hout

end ComputabilityEquivalence
