import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.PartrecBasis

/-!
# `Partrec → TM2`: the input side of `Partrec → Markov`

The `Partrec → Markov` compilation goes through Mathlib's Turing-machine stack.
This file assembles the **input half** — from a partial recursive function to the
fixed universal TM2 machine `Turing.PartrecToTM2.tr` — as a clean equation, with
no `sorry` and axioms `[propext, Classical.choice, Quot.sound]`.

* `exists_code_unary` — a partial recursive `f : ℕ →. ℕ` is computed in
  unary-list form by some `Turing.ToPartrec.Code`: `c.eval [n] = [·] <$> f n`.
  (`Partrec.nat_iff` + `Nat.Partrec'.part_iff₁` + `ToPartrec.Code.exists_code`.)
* `tm2_eval_of_partrec` — consequently the universal TM2 machine started on
  `PartrecToTM2.init c [n]` evaluates to `PartrecToTM2.halt [f n]`:
  `eval (TM2.step tr) (init c [n]) = (fun m => halt [m]) <$> f n`
  (composing the above with `PartrecToTM2.tr_eval`).

Together with `PartrecToTM2.tr_supports` (the machine is supported by the finite
`codeSupp c Cont'.halt`), this is everything the downstream
`TM2 → TM1 → TM0 → Markov` reduction needs from the `Partrec` side.
-/

namespace ComputabilityEquivalence

open Turing

/-- A partial recursive `f : ℕ →. ℕ` is computed in unary-list form by some
`ToPartrec.Code`: `c.eval [n] = [·] <$> f n`. -/
theorem exists_code_unary (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c : ToPartrec.Code, ∀ n : ℕ, c.eval [n] = Part.map (fun k => [k]) (f n) := by
  have hp' : Nat.Partrec' (fun v : List.Vector ℕ 1 => f v.head) :=
    Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hf)
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code hp'
  exact ⟨c, fun n => hc (⟨[n], rfl⟩ : List.Vector ℕ 1)⟩

/-- The fixed universal TM2 machine `PartrecToTM2.tr`, started on input `[n]`
via `init c [n]`, evaluates to the halting configuration `halt [f n]`. -/
theorem tm2_eval_of_partrec (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c : ToPartrec.Code, ∀ n : ℕ,
      StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c [n])
        = Part.map (fun m => PartrecToTM2.halt [m]) (f n) := by
  obtain ⟨c, hc⟩ := exists_code_unary f hf
  refine ⟨c, fun n => ?_⟩
  rw [PartrecToTM2.tr_eval c [n], hc n]
  show Part.map PartrecToTM2.halt (Part.map (fun k => [k]) (f n))
      = Part.map (fun m => PartrecToTM2.halt [m]) (f n)
  rw [Part.map_map]
  rfl

/-- The universal TM2 machine `tr` is finitely supported by `codeSupp c Cont'.halt`
for every code `c` — the finite `Finset` of labels the downstream reduction
relabels onto.  (Restatement of `PartrecToTM2.tr_supports` at `Cont'.halt`, with
the same `Inhabited Λ'` witness Mathlib uses there.) -/
theorem tr_supports_codeSupp (c : ToPartrec.Code) :
    letI : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
    TM2.Supports PartrecToTM2.tr (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt) :=
  PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt

end ComputabilityEquivalence
