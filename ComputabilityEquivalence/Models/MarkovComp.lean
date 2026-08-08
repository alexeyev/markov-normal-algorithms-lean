import ComputabilityEquivalence.Models.MarkovBounds

/-!
# `comp_correct`: the first recursive constructor

`compileAt base (.comp f g) = compPre base gb ++ compileAt fb f
  ++ compileAt gb g ++ compPost base fb gb` with `fb = leftBase base`,
`gb = rightBase base f`.

`evalb (k+1) (.comp f g) v = (evalb k g v) >>= (evalb k f)`, so `g` runs
first (started by `compPre`'s `[debt,enter] → [debt,start_g]`), its output
`x` is handed to `f` (seam `[debt,done_g] → [debt,start_f]`), and `f`'s
output is the result (`[debt,done_f] → [done, stick]`).  Failure of either
child propagates through the two `failAt` seam rules.

The proof takes the two child correctness facts as hypotheses; the top-level
`Code`-recursion discharges them.
-/

namespace ComputabilityEquivalence.MarkovCompiler.TotalUnit

open ComputabilityEquivalence.Markov
open Turing.ToPartrec

/-- The `compileAt cb g` run, framed left by `[debtAt base]`, lifts to
`compPre base gb ++ compileAt fb f ++ compileAt gb g ++ compPost base fb gb`
provided `compPost` is inert on every word the child reaches.  This is the
program-lift half; framing is by `reaches_lift_LR`. -/
theorem child_run_lift {P Q S : Program Nat} {u v : Word Nat}
    (hpre_inert : ∀ w, Reaches (Q ++ S) u w → ¬ Applies P w)
    (h : Reaches Q u v) :
    Reaches (P ++ (Q ++ S)) u v := by
  have h1 : Reaches (Q ++ S) u v := reaches_append_left (q := S) h
  exact reaches_append_right_of_inert (p := P) (q := Q ++ S) hpre_inert h1

end ComputabilityEquivalence.MarkovCompiler.TotalUnit
