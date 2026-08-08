import ComputabilityEquivalence.Models.PartrecMarkovIff

/-!
# Replicate-I/O codes: making the machine tape's I/O values unary

`markov_outputs_iff_of_partrec` runs the spine on the input value `[n]`, whose tape encoding
`trList [n]` is *binary* (`trNat n`).  Converting `unary n` to that tape by a Markov program
would mean implementing binary arithmetic as string rewriting.  The **replicate trick**
(`trList_replicate_zero`, `Models/TrListDecode.lean`) avoids this: value lists of the shape
`List.replicate · k` have tape encodings made of `n` identical letter-blocks.

This file builds, in the `ToPartrec.Code` language (so the conversion runs *inside the
machine*, for free, rather than as a Markov program):

* `lengthOnesCode` — on input `List.replicate n 1`, returns `[n]`.  (Input elements are `1`,
  not `0`, because `Code.case` branches on the head *value* and `[].headI = 0` — a list of
  zeros cannot be distinguished from the empty list by this language's only branching
  primitive.  A block of ones is still unary at the tape level: `trList (replicate n 1)` is
  `n` copies of the two-letter block `[Γ'.bit1, Γ'.cons]` — `trList_replicate_one`,
  `Models/TrListDecode.lean`.)
* `replicateZerosCode` — on input `[m]`, returns `List.replicate m 0` (tape: `m` copies of
  the single letter `Γ'.cons`).
* `exists_code_replicate` — composing these around `exists_code_unary`'s code: every partial
  recursive `f` has a code `c'` with
  `c'.eval (List.replicate n 1) = Part.map (fun m => List.replicate m 0) (f n)`.
* `tm2_eval_eq_replicate`, `markov_outputs_iff_of_partrec_replicate` — the spine iff of
  `Models/PartrecMarkovIff.lean` re-instantiated at `c'`: the compiled Markov program halts on
  the (now unary-block) encoded input iff `(f n).Dom`, and when `f n = m` the halting
  configuration's `K'.main` stack is `trList (List.replicate m 0) = List.replicate m Γ'.cons`
  — unary.  The remaining Markov-side I/O work therefore never touches binary numerals.

Loop protocol reminder (`Code.fix f`): run `f`, inspect the head of its output — `0` means
stop and return the tail, nonzero means recurse on the tail.
-/

namespace ComputabilityEquivalence

open Turing Turing.ToPartrec

/-! ## The length loop (for lists of ones) -/

/-- Emit `[0]` if the input's *tail* is empty (head of tail = 0), `[t.headI]` (nonzero) if the
tail starts with a positive number.  Used as the continue/stop flag on states
`counter :: rest` with `rest` a list of ones. -/
def flagCode : Code := .comp (.case .zero .succ) .tail

/-- Loop body for `lengthOnesCode`.  On state `counter :: rest` (all elements of `rest`
positive), produces `flag :: (counter+1) :: rest.tail` where `flag = 0` iff `rest` is
exhausted. -/
def lengthBody : Code := .cons flagCode (.cons .succ (.comp .tail .tail))

/-- `lengthOnesCode` computes the length of a list of ones: start the loop at
`0 :: input` (via `zero'`), count one element per round, and correct the final
off-by-one with `pred`. -/
def lengthOnesCode : Code := .comp .pred (.comp (.fix lengthBody) .zero')

theorem lengthBody_eval_stop (k : ℕ) : lengthBody.eval [k] = pure [0, k + 1] := by
  simp [lengthBody, flagCode]

theorem lengthBody_eval_go (k y : ℕ) (rest : List ℕ) :
    lengthBody.eval (k :: (y + 1) :: rest) = pure ((y + 1) :: (k + 1) :: rest) := by
  simp [lengthBody, flagCode]

theorem fix_lengthBody_mem : ∀ (n k : ℕ),
    [k + n + 1] ∈ (Code.fix lengthBody).eval (k :: List.replicate n 1)
  | 0, k => by
      rw [Code.fix_eval]
      apply PFun.fix_stop
      simp [lengthBody_eval_stop]
  | n + 1, k => by
      have hstep : Sum.inr ((k + 1) :: List.replicate n 1) ∈
          (fun v => (lengthBody.eval v).map fun v =>
            if v.headI = 0 then Sum.inl v.tail else Sum.inr v.tail)
          (k :: List.replicate (n + 1) 1) := by
        rw [List.replicate_succ]
        simp [lengthBody_eval_go]
      rw [Code.fix_eval, PFun.fix_fwd_eq hstep]
      have h := fix_lengthBody_mem n (k + 1)
      rw [Code.fix_eval] at h
      have heq : k + (n + 1) + 1 = k + 1 + n + 1 := by omega
      rw [heq]
      exact h

theorem lengthOnesCode_eval (n : ℕ) :
    lengthOnesCode.eval (List.replicate n 1) = pure [n] := by
  rw [Part.pure_eq_some, Part.eq_some_iff]
  have h := fix_lengthBody_mem n 0
  simp only [lengthOnesCode, Code.comp_eval, Code.zero'_eval, Code.pred_eval,
    Part.pure_eq_some, Part.bind_eq_bind, Part.mem_bind_iff]
  refine ⟨[0 + n + 1], ⟨0 :: List.replicate n 1, ?_, h⟩, ?_⟩
  · simp
  · simp

/-! ## The replicate loop (building a list of zeros) -/

/-- The constant-`[1]` code. -/
def oneCode : Code := .comp .succ .nil

theorem oneCode_eval (v : List ℕ) : oneCode.eval v = pure [1] := by
  simp [oneCode]

/-- Loop body for `replicateZerosCode`.  On state `counter :: acc`: if `counter = 0`, emit
`0 :: acc` (stop, result `acc`); if `counter = y+1`, emit `1 :: y :: 0 :: acc` (continue with
counter `y` and one more `0` accumulated). -/
def replicateBody : Code := .case .zero' (.cons oneCode (.cons .head (.cons .zero .tail)))

/-- `replicateZerosCode` on `[m]` builds `List.replicate m 0`. -/
def replicateZerosCode : Code := .fix replicateBody

theorem replicateBody_eval_stop (acc : List ℕ) :
    replicateBody.eval (0 :: acc) = pure (0 :: acc) := by
  simp [replicateBody]

theorem replicateBody_eval_go (y : ℕ) (acc : List ℕ) :
    replicateBody.eval ((y + 1) :: acc) = pure (1 :: y :: 0 :: acc) := by
  simp [replicateBody, oneCode_eval]

theorem fix_replicateBody_mem : ∀ (k : ℕ) (acc : List ℕ),
    (List.replicate k 0 ++ acc) ∈ (Code.fix replicateBody).eval (k :: acc)
  | 0, acc => by
      rw [Code.fix_eval]
      apply PFun.fix_stop
      simp [replicateBody_eval_stop]
  | k + 1, acc => by
      have hstep : Sum.inr (k :: 0 :: acc) ∈
          (fun v => (replicateBody.eval v).map fun v =>
            if v.headI = 0 then Sum.inl v.tail else Sum.inr v.tail)
          ((k + 1) :: acc) := by
        simp [replicateBody_eval_go]
      rw [Code.fix_eval, PFun.fix_fwd_eq hstep]
      have h := fix_replicateBody_mem k (0 :: acc)
      rw [Code.fix_eval] at h
      have heq : List.replicate (k + 1) 0 ++ acc = List.replicate k 0 ++ (0 :: acc) := by
        rw [List.replicate_succ']
        simp
      rw [heq]
      exact h

theorem replicateZerosCode_eval (m : ℕ) :
    replicateZerosCode.eval [m] = pure (List.replicate m 0) := by
  rw [Part.pure_eq_some, Part.eq_some_iff]
  have h := fix_replicateBody_mem m []
  rw [List.append_nil] at h
  exact h

/-! ## The replicate-I/O code for a partial recursive function -/

/-- **Replicate-I/O code.**  Every partial recursive `f : ℕ →. ℕ` is computed by a code
consuming `List.replicate n 1` and producing `List.replicate m 0` — value shapes whose tape
encodings are unary letter-blocks (`trList_replicate_one`, `trList_replicate_zero`). -/
theorem exists_code_replicate (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c' : ToPartrec.Code, ∀ n : ℕ,
      c'.eval (List.replicate n 1) = Part.map (fun m => List.replicate m 0) (f n) := by
  obtain ⟨c, hc⟩ := exists_code_unary f hf
  refine ⟨.comp replicateZerosCode (.comp c lengthOnesCode), fun n => ?_⟩
  have hpre : (Code.comp replicateZerosCode (Code.comp c lengthOnesCode)).eval
      (List.replicate n 1) = c.eval [n] >>= fun w => replicateZerosCode.eval w := by
    simp only [Code.comp_eval, Part.bind_eq_bind]
    rw [lengthOnesCode_eval, Part.pure_eq_some, Part.bind_some]
  rw [hpre, hc n]
  apply Part.ext
  intro b
  simp only [Part.bind_eq_bind, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨w, ⟨k, hk, rfl⟩, hb⟩
    rw [replicateZerosCode_eval, Part.pure_eq_some, Part.mem_some_iff] at hb
    exact ⟨k, hk, hb.symm⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨[k], ⟨k, hk, rfl⟩, ?_⟩
    rw [replicateZerosCode_eval, Part.pure_eq_some, Part.mem_some_iff]

/-! ## The spine, re-instantiated with unary-block I/O -/

open PartrecMiddleJoin
open ComputabilityEquivalence.MarkovTM0
open ComputabilityEquivalence.Markov

/-- `tm2_eval_eq` (`Models/PartrecTM2ToTM1.lean`) for the replicate-I/O code: the universal
TM2 machine, entered at `c'`'s label on the unary-block input tape
`trList (List.replicate n 1)`, evaluates (projected at `K'.main`) to the unary-block output
tape `trList (List.replicate m 0)` exactly on `f`'s graph. -/
theorem tm2_eval_eq_replicate (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c : ToPartrec.Code,
      letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
      ∀ n : ℕ, TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
          (PartrecToTM2.trList (List.replicate n 1))
        = Part.map (fun m => PartrecToTM2.trList (List.replicate m 0)) (f n) := by
  obtain ⟨c, hc⟩ := exists_code_replicate f hf
  refine ⟨c, ?_⟩
  letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  intro n
  have h1 : StateTransition.eval (TM2.step PartrecToTM2.tr)
      (PartrecToTM2.init c (List.replicate n 1))
      = Part.map (fun m => PartrecToTM2.halt (List.replicate m 0)) (f n) := by
    rw [PartrecToTM2.tr_eval c (List.replicate n 1), hc n]
    show Part.map PartrecToTM2.halt (Part.map (fun m => List.replicate m 0) (f n))
        = Part.map (fun m => PartrecToTM2.halt (List.replicate m 0)) (f n)
    rw [Part.map_map]
    rfl
  show (StateTransition.eval (TM2.step PartrecToTM2.tr)
      (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1)))).map
      (fun cfg => cfg.stk PartrecToTM2.K'.main)
    = Part.map (fun m => PartrecToTM2.trList (List.replicate m 0)) (f n)
  rw [← init_eq c (List.replicate n 1), h1]
  show Part.map (fun cfg => cfg.stk PartrecToTM2.K'.main)
      (Part.map (fun m => PartrecToTM2.halt (List.replicate m 0)) (f n))
    = Part.map (fun m => PartrecToTM2.trList (List.replicate m 0)) (f n)
  rw [Part.map_map]
  congr 1

/-- **The spine iff, unary-block I/O edition.**  For every partial recursive `f : ℕ →. ℕ`
there is one code `c` such that, for all `n`, over the input tape
`trList (List.replicate n 1)` (which is `n` copies of the block `[Γ'.bit1, Γ'.cons]`):

* *(value)* whenever `f n = m`, the compiled Markov program outputs a machine word whose
  underlying halting stack dump has `S K'.main = trList (List.replicate m 0)`
  `= List.replicate m Γ'.cons` — unary; and
* *(halting iff)* the compiled Markov program halts at all **iff** `(f n).Dom`.

Both clauses concern the *same* program and code, so downstream I/O wrapping can consume them
jointly.  No binary numeral appears in either the input or the output tape values. -/
theorem markov_outputs_iff_of_partrec_replicate (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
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
        (∀ m : ℕ, f n = Part.some m →
          ∃ (S : ∀ _ : PartrecToTM2.K', List PartrecToTM2.Γ')
            (L' : ListBlank (∀ _ : PartrecToTM2.K', Option PartrecToTM2.Γ'))
            (q : {x // x ∈ TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
              (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))})
            (L R : List (TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ'))),
            S PartrecToTM2.K'.main = PartrecToTM2.trList (List.replicate m 0) ∧
            (∀ k, L'.map (Turing.proj k) = ListBlank.mk ((S k).map some).reverse) ∧
            TM2to1.addBottom L' = ListBlank.mk R ∧
            Outputs
              (sim (restrictToSupport (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
                (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
                  (TM2to1.trSupp PartrecToTM2.tr
                    (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
                (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr)
                  hSupports).1)))
              (encodeCfg default []
                (TM2to1.trInit PartrecToTM2.K'.main
                  (PartrecToTM2.trList (List.replicate n 1))))
              (encodeCfg q L R)) ∧
        ((f n).Dom ↔
          ∃ v, Outputs
            (sim (restrictToSupport (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
              (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
                (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
              (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1)))
            (encodeCfg default []
              (TM2to1.trInit PartrecToTM2.K'.main
                (PartrecToTM2.trList (List.replicate n 1))))
            v) := by
  obtain ⟨c, hc⟩ := tm2_eval_eq_replicate f hf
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
  refine ⟨fun m hm => ?_, ⟨fun hdom => ?_, ?_⟩⟩
  · -- value clause
    have hL2 : PartrecToTM2.trList (List.replicate m 0) ∈
        TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
          (PartrecToTM2.trList (List.replicate n 1)) := by
      rw [hc n, hm]
      exact Part.mem_map _ (Part.mem_some m)
    have hdom2 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList (List.replicate n 1))).Dom :=
      Part.dom_iff_mem.mpr ⟨_, hL2⟩
    have hdom1 : (TM1.eval (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trInit PartrecToTM2.K'.main
          (PartrecToTM2.trList (List.replicate n 1)))).Dom :=
      (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList (List.replicate n 1))).mpr hdom2
    obtain ⟨L₁, hL₁⟩ := Part.dom_iff_mem.mp hdom1
    obtain ⟨S, L', hadd, hproj, hS⟩ :=
      TM2to1.tr_eval PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList (List.replicate n 1)) hL₁ hL2
    obtain ⟨q, L, R, hR, hOut⟩ :=
      tm1_supportBounded_simulated_by_markov (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))
        (TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt))
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1)))
        (TM2to1.addBottom L') (hadd ▸ hL₁)
    exact ⟨S, L', q, L, R, hS, hproj, hR, hOut⟩
  · -- halting iff, forward
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.mp hdom
    have hmEq : f n = Part.some m := Part.eq_some_iff.mpr hm
    have hL2 : PartrecToTM2.trList (List.replicate m 0) ∈
        TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
          (PartrecToTM2.trList (List.replicate n 1)) := by
      rw [hc n, hmEq]
      exact Part.mem_map _ (Part.mem_some m)
    have hdom2 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList (List.replicate n 1))).Dom :=
      Part.dom_iff_mem.mpr ⟨_, hL2⟩
    have hdom1 : (TM1.eval (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trInit PartrecToTM2.K'.main
          (PartrecToTM2.trList (List.replicate n 1)))).Dom :=
      (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList (List.replicate n 1))).mpr hdom2
    obtain ⟨L₁, hL₁⟩ := Part.dom_iff_mem.mp hdom1
    obtain ⟨S, L', hadd, _hproj, _hS⟩ :=
      TM2to1.tr_eval PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList (List.replicate n 1)) hL₁ hL2
    obtain ⟨q, L, R, _hR, hOut⟩ :=
      tm1_supportBounded_simulated_by_markov (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))
        (TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt))
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1)))
        (TM2to1.addBottom L') (hadd ▸ hL₁)
    exact ⟨encodeCfg q L R, hOut⟩
  · -- halting iff, converse
    rintro ⟨v, hout⟩
    obtain ⟨q, L, R, _hv, hmem⟩ :=
      tm0_eval_dom_of_markov_outputs
        (restrictToSupport (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
          (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
            (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
          (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1))
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1))) v hout
    have hmem' : ListBlank.mk R ∈ TM0.eval (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1))) :=
      eval_restrict_rev (TM1to0.tr (TM2to1.tr PartrecToTM2.tr))
        (TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr)
          (TM2to1.trSupp PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)))
        (Finset.mem_coe.mp (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports).1)
        (TM1to0.tr_supports (TM2to1.tr PartrecToTM2.tr) hSupports)
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1)))
        (ListBlank.mk R) hmem
    rw [TM1to0.tr_eval] at hmem'
    have hdom1 : (TM1.eval (TM2to1.tr PartrecToTM2.tr)
        (TM2to1.trInit PartrecToTM2.K'.main
          (PartrecToTM2.trList (List.replicate n 1)))).Dom :=
      Part.dom_iff_mem.mpr ⟨_, hmem'⟩
    have hdom2 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList (List.replicate n 1))).Dom :=
      (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList (List.replicate n 1))).mp hdom1
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hdom2
    rw [hc n, Part.mem_map_iff] at hw
    obtain ⟨mv, hmv, -⟩ := hw
    exact Part.dom_iff_mem.mpr ⟨mv, hmv⟩

end ComputabilityEquivalence
