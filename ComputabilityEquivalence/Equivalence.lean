import ComputabilityEquivalence.Hub
import ComputabilityEquivalence.TuringCanonical
import ComputabilityEquivalence.Models.Lambda
import ComputabilityEquivalence.Models.Register
import ComputabilityEquivalence.MarkovPartrec
import ComputabilityEquivalence.Models.MarkovFrame
import ComputabilityEquivalence.Models.MarkovEncoding
import ComputabilityEquivalence.Models.MarkovPrimitives
import ComputabilityEquivalence.Models.MarkovCompile

/-!
# Equivalence graph

`PartrecSpoke.equivalent` is the final pairwise-equivalence theorem schema.
A model is admitted to the graph only by constructing a `PartrecSpoke`, which
requires an actual proof of `Computes f ↔ Nat.Partrec f`.

Current status:
* the common `Nat.Partrec` hub is packaged;
* Mathlib's constructive Partrec'-code -> finitely supported TM2 compiler is packaged;
* literal lambda, URM, and Markov-normal-algorithm semantics are fixed;
* **the Markov spoke is complete**: `markov_to_partrec`
  (`ComputabilityEquivalence/MarkovPartrec.lean`) shows
  `MarkovComputes f → Nat.Partrec f`, and the converse compilation
  `partrec_to_markovComputes` (`Models/PartrecMarkovFinal.lean`) discharges
  `PartrecToMarkovStatement`, so `markovSpoke : PartrecSpoke MarkovComputes`
  holds unconditionally.  The compilation direction is in fact proved in the
  stronger `MarkovComputesStrict` form
  (`partrec_to_markovComputesStrict`), which additionally makes the compiled
  program inapplicable — no output word at all — off the domain of `f`; the
  spoke therefore also holds at the strict level
  (`markovSpokeStrict : PartrecSpoke MarkovComputesStrict`) and the two
  conventions agree extensionally (`markovComputes_iff_strict`);
* **the register-machine interpreter direction is proved**:
  `register_to_partrec` (`ComputabilityEquivalence/RegisterPartrec.lean`)
  shows `RegisterComputes f → Nat.Partrec f`; the compilation direction
  `PartrecToRegisterStatement` is open, and
  `registerSpoke_of_partrecToRegister` reduces the register spoke to it;
* the lambda spoke, and the "arbitrary finite TM2 → `Nat.Partrec`"
  interpreter, remain open;
* the missing compiler/interpreter theorems are not replaced with axioms.
-/

namespace ComputabilityEquivalence

/-- Public pairwise-equivalence theorem for any two completed model spokes. -/
theorem computation_models_equivalent
    {A B : NatPFun → Prop}
    (hA : PartrecSpoke A)
    (hB : PartrecSpoke B)
    {f : NatPFun} : A f ↔ B f :=
  hA.equivalent hB

end ComputabilityEquivalence
