import Mathlib.Computability.TuringMachine.ToPartrec
import ComputabilityEquivalence.Hub

/-!
# Mathlib's constructive partial-recursive-code to TM2 compiler

This packages the existing Mathlib translation from `Turing.ToPartrec.Code`
to `Turing.TM2`. This is the forward spoke: partial recursion to a finitely
supported TM2. The converse for arbitrary finite TM2 machines is not postulated.
-/

namespace ComputabilityEquivalence
namespace TuringCanonical

open Turing

abbrev Code := Turing.ToPartrec.Code

/-- Evaluation of the TM2 program emitted by Mathlib's compiler. -/
def eval (c : Code) (v : List ℕ) :=
  StateTransition.eval
    (Turing.TM2.step Turing.PartrecToTM2.tr)
    (Turing.PartrecToTM2.init c v)

/-- Exact semantic preservation for the Mathlib code-to-TM2 compiler. -/
theorem eval_eq (c : Code) (v : List ℕ) :
    eval c v = Turing.PartrecToTM2.halt <$> c.eval v := by
  exact Turing.PartrecToTM2.tr_eval c v

/-- The emitted program for a fixed code uses only a finite support of states. -/
theorem finite_support (c : Code) :
    @Turing.TM2.Supports _ _ _ _
      ⟨Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt⟩
      Turing.PartrecToTM2.tr
      (Turing.PartrecToTM2.codeSupp c Turing.PartrecToTM2.Cont'.halt) := by
  exact Turing.PartrecToTM2.tr_supports c Turing.PartrecToTM2.Cont'.halt

/-- Every function in Mathlib's structural basis has a semantics-preserving compiled TM2. -/
theorem partrec'_has_compiled_tm
    {n : ℕ}
    {f : List.Vector ℕ n →. ℕ}
    (hf : Nat.Partrec' f) :
    ∃ c : Code,
      (∀ v : List.Vector ℕ n, c.eval v.1 = pure <$> f v) ∧
      (∀ v : List.Vector ℕ n,
        eval c v.1 = Turing.PartrecToTM2.halt <$> c.eval v.1) := by
  rcases Turing.ToPartrec.Code.exists_code hf with ⟨c, hc⟩
  refine ⟨c, hc, ?_⟩
  intro v
  exact eval_eq c v.1

end TuringCanonical
end ComputabilityEquivalence
