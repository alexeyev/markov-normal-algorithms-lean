import ComputabilityEquivalence.Models.PartrecMarkovFinal
import Mathlib.Computability.Halting

/-!
# Classical corollaries of the Markov spoke

With `markovSpoke : PartrecSpoke MarkovComputes` proved
(`Models/PartrecMarkovFinal.lean`), the classical payoffs of the equivalence transfer to Markov
normal algorithms in a few lines each: move the question across
`MarkovComputes f ↔ Nat.Partrec f` and use Mathlib's recursion theory on the other side.

* `markov_universal` — **a universal normal algorithm exists**: one single Markov program (over
  one fixed alphabet `Fin (k + 1)`) whose unary outputs on the unary numeral of `Nat.pair c n`
  are exactly the unary numerals of the values of the `c`-th partial recursive function at `n`.
  By `markovComputes_iff_strict` the universal function is moreover computed by a (possibly
  different) program meeting the strict convention — *no* output at all where it diverges.

* `markov_halting_undecidable` — **no normal algorithm decides halting**: there is no total
  Markov-computable function answering `1` exactly on the pairs `Nat.pair c n` for which the
  `c`-th partial recursive function halts on `n`.  Via the spoke this is Mathlib's
  `ComputablePred.halting_problem`, i.e. ultimately Rice's theorem.

Both are stated in terms of `MarkovComputes` and standard Mathlib vocabulary only
(`Nat.Partrec.Code.eval`, the pairing `Nat.pair`/`Nat.unpair`, and the code enumeration
`Denumerable.ofNat Nat.Partrec.Code`) — no new machinery.  That is the point of the exercise:
the spoke works as an interface, so recursion-theoretic facts about normal algorithms no longer
require reasoning about rewriting.
-/

namespace ComputabilityEquivalence

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- Smoke test: the successor function, as a normal algorithm. -/
example : MarkovComputes ↑Nat.succ :=
  markovSpoke.iff_partrec.mpr Nat.Partrec.succ

/-- Smoke test: the nowhere-defined function, as a normal algorithm computing it. -/
example : MarkovComputes fun _ => Part.none :=
  markovSpoke.iff_partrec.mpr Nat.Partrec.none

/-- **There is a universal Markov normal algorithm.**  A single Markov program (over a single
alphabet) computes the function `Nat.pair c n ↦ (the c-th partial recursive function) n`, where
codes are enumerated by Mathlib's `Denumerable.ofNat Nat.Partrec.Code`.  Unfolding
`MarkovComputes`: there are `k` and a program `p` over `Fin (k + 1)` such that for all `c n m`,
`p` outputs `List.replicate m (0 : Fin (k + 1))` on input
`List.replicate (Nat.pair c n) (0 : Fin (k + 1))` — the unary numerals over `p`'s own alphabet —
iff the `c`-th partial recursive function maps `n` to `m`. -/
theorem markov_universal :
    MarkovComputes fun x : ℕ => eval (Denumerable.ofNat Code x.unpair.1) x.unpair.2 :=
  markovSpoke.iff_partrec.mpr <| Partrec.nat_iff.mp <|
    eval_part.comp
      ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)

/-- **No Markov normal algorithm decides the halting problem.**  There is no *total*
Markov-computable `h` that answers `1` on `Nat.pair c n` exactly when the `c`-th partial
recursive function halts on `n`.  (Stated with a bare `↔` so no decidability instance appears in
the statement; any other answer-value convention for "no" is subsumed, since only the fibre of
`1` matters.)  The proof moves `h` across the spoke and hands the resulting computable
characteristic function to Mathlib's `ComputablePred.halting_problem` at input `0`. -/
theorem markov_halting_undecidable :
    ¬ ∃ h : ℕ → ℕ, MarkovComputes ↑h ∧
      ∀ c n : ℕ, h (Nat.pair c n) = 1 ↔ (eval (Denumerable.ofNat Code c) n).Dom := by
  rintro ⟨h, hM, hspec⟩
  have hcomp : Computable h := Partrec.nat_iff.mpr (markovSpoke.iff_partrec.mp hM)
  refine ComputablePred.halting_problem 0 ?_
  have hf : Computable fun c : Code => h (Nat.pair (Encodable.encode c) 0) :=
    hcomp.comp (Primrec₂.natPair.to_comp.comp Computable.encode (Computable.const 0))
  have he' : Primrec fun p : ℕ × ℕ => decide (p.1 = p.2) := by
    obtain ⟨_, he⟩ := Primrec.eq (α := ℕ)
    exact he.of_eq fun p => decide_eq_decide.mpr Iff.rfl
  have hb : Computable fun c : Code => decide (h (Nat.pair (Encodable.encode c) 0) = 1) :=
    he'.to_comp.comp (hf.pair (Computable.const 1))
  have hdec : ComputablePred fun c : Code => h (Nat.pair (Encodable.encode c) 0) = 1 :=
    Computable.computablePred hb
  exact hdec.of_eq fun c => by
    simpa [Denumerable.ofNat_encode] using hspec (Encodable.encode c) 0

end ComputabilityEquivalence
