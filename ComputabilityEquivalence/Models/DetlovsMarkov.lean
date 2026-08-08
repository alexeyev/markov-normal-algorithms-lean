import ComputabilityEquivalence.Models.DetlovsRfind
import ComputabilityEquivalence.Models.DetlovsAssemble
import ComputabilityEquivalence.Models.MarkovFlatten
import ComputabilityEquivalence.MarkovPartrec

-- Every binder in this file is written out; auto-bound implicits would turn a
-- mistyped or not-yet-declared name into a silent universal quantifier.
set_option autoImplicit false
set_option maxRecDepth 10000

/-!
# Detlovs-faithful compiler: the final assembly

Closing layer of the Detlovs-style constructor-induction proof of the
Markov compilation direction (design overview: `docs/ARCHITECTURE.md`).
The chain is:

* `Nat.Partrec f` presents on the vector basis as
  `@Nat.Partrec' 1 (fun v => f v.head)` (`Partrec.nat_iff`,
  `Nat.Partrec'.part_iff₁` — the same presentation the register spoke
  uses in `Models/RegisterCompile.lean`);
* the constructor induction compiles it to a block
  (`hasBlock_partrec'`, `Models/DetlovsRfind.lean`), weakened to the
  block specification (`HasBlock.toMCompiled`);
* the seven-rule wrapper turns the calling convention into bare unary
  words with strict divergence off the domain (`exists_wrapped`,
  `Models/DetlovsAssemble.lean`), over `ℕ` with all rule letters below
  an explicit bound `B`;
* the **truncation** `natToFin B : ℕ → Fin B` — a section of `Fin.val`
  below `B` — carries the program onto the genuinely finite alphabet
  `Fin B`.  Because `Fin.val` is injective, `outputs_map_iff` and
  `not_outputs_relabel_of_not_outputs` apply to the *inclusion*
  direction, and the letter bounds collapse `relabel Fin.val ∘ relabel
  (natToFin B)` to the identity (`relabel_natToFin_val`), giving exact
  run transport (`outputs_natToFin_iff`) and total-divergence transport
  (`not_outputs_natToFin`).  This is the move that avoids relabelling
  along a non-injective map `ℕ → Fin B`, which `outputs_map_iff` cannot
  license;
* the flattening `Markov.exists_flatten_unary_strict`
  (`Models/MarkovFlatten.lean`) sends `Fin B` to the literal
  `Fin (k + 1)` alphabet with the tally letter at `0`.

The result is `detlovs_partrec_to_markovComputesStrict` — every partial
recursive function is computed by a normal algorithm, with **no output
word at all** on inputs off the domain (the textbook inapplicability
convention) — and its corollaries `detlovs_partrecToMarkovStatement`
(a second inhabitant of `PartrecToMarkovStatement`, the direction
`MarkovPartrec.lean` names as the missing ingredient),
`markovSpokeDetlovs` (the Markov spoke of the equivalence graph) and
`markovSpokeStrictDetlovs` (the spoke at the strict convention).  These
re-prove, by a different method, the compilation-direction results of
`Models/PartrecMarkovFinal.lean` (`partrec_to_markovComputesStrict`,
`partrecToMarkovStatement`, `markovSpoke`, `markovSpokeStrict`).  No
Turing machine appears anywhere in this module's transitive import
closure — audited against the full closure (project and Mathlib): it
contains none of the `Mathlib.Computability.TuringMachine` modules and
none of this project's TM files, while the closure of
`Models/PartrecMarkovFinal.lean`, as a positive control on the check
itself, contains eleven.  The blocks are emitted and composed as normal
algorithms, constructor by constructor, in the manner of Detlovs'
Part II lemma schemas.
-/

namespace ComputabilityEquivalence

namespace Markov

/-! ## Truncating a letter-bounded `ℕ`-program to `Fin B` -/

/-- Truncation `ℕ → Fin B`; on letters below `B` it is a section of
`Fin.val`. -/
def natToFin (B : ℕ) (hB : 0 < B) (x : ℕ) : Fin B := ⟨x % B, Nat.mod_lt x hB⟩

theorem natToFin_val {B : ℕ} (hB : 0 < B) {x : ℕ} (hx : x < B) :
    ((natToFin B hB x) : ℕ) = x := Nat.mod_eq_of_lt hx

theorem map_natToFin_val {B : ℕ} (hB : 0 < B) :
    ∀ {w : Word ℕ}, (∀ x ∈ w, x < B) →
      (w.map (natToFin B hB)).map Fin.val = w
  | [], _ => rfl
  | a :: w, hw => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨natToFin_val hB (hw a List.mem_cons_self),
      map_natToFin_val hB fun x hx => hw x (List.mem_cons_of_mem a hx)⟩

theorem relabel_natToFin_val {B : ℕ} (hB : 0 < B) :
    ∀ {Q : Program ℕ}, (∀ r ∈ Q, (∀ x ∈ r.lhs, x < B) ∧ (∀ x ∈ r.rhs, x < B)) →
      relabel Fin.val (relabel (natToFin B hB) Q) = Q
  | [], _ => rfl
  | r :: Q, hQ => by
    have h := hQ r List.mem_cons_self
    have ih := relabel_natToFin_val hB fun r' hr' => hQ r' (List.mem_cons_of_mem r hr')
    simp only [relabel, List.map_cons] at ih ⊢
    refine List.cons_eq_cons.mpr ⟨?_, ih⟩
    obtain ⟨lhs, rhs, term⟩ := r
    simp only [relabelRule, List.map_map]
    have e1 : (lhs.map (natToFin B hB)).map Fin.val = lhs := map_natToFin_val hB h.1
    have e2 : (rhs.map (natToFin B hB)).map Fin.val = rhs := map_natToFin_val hB h.2
    rw [List.map_map] at e1 e2
    rw [e1, e2]

/-- Runs of a letter-bounded `ℕ`-program transport exactly to its `Fin B`
truncation, on letter-bounded words. -/
theorem outputs_natToFin_iff {B : ℕ} (hB : 0 < B) {Q : Program ℕ}
    (hQ : ∀ r ∈ Q, (∀ x ∈ r.lhs, x < B) ∧ (∀ x ∈ r.rhs, x < B))
    {u v : Word ℕ} (hu : ∀ x ∈ u, x < B) (hv : ∀ x ∈ v, x < B) :
    Outputs (relabel (natToFin B hB) Q)
        (u.map (natToFin B hB)) (v.map (natToFin B hB))
      ↔ Outputs Q u v := by
  have h0 := outputs_map_iff (φ := (Fin.val : Fin B → ℕ))
    (fun _ _ h => Fin.val_injective h) (relabel (natToFin B hB) Q)
    (u.map (natToFin B hB)) (v.map (natToFin B hB))
  rw [relabel_natToFin_val hB hQ, map_natToFin_val hB hu, map_natToFin_val hB hv] at h0
  exact h0.symm

/-- Total divergence also transports to the truncation: if the
`ℕ`-program has no output at all from `u`, the `Fin B` program has no
output at all — over any target word — from `u`'s image. -/
theorem not_outputs_natToFin {B : ℕ} (hB : 0 < B) {Q : Program ℕ}
    (hQ : ∀ r ∈ Q, (∀ x ∈ r.lhs, x < B) ∧ (∀ x ∈ r.rhs, x < B))
    {u : Word ℕ} (hu : ∀ x ∈ u, x < B)
    (h : ∀ v : Word ℕ, ¬ Outputs Q u v) :
    ∀ w : Word (Fin B), ¬ Outputs (relabel (natToFin B hB) Q)
      (u.map (natToFin B hB)) w := by
  intro w hw
  have h1 := (outputs_map_iff (φ := (Fin.val : Fin B → ℕ))
    (fun _ _ hxy => Fin.val_injective hxy) (relabel (natToFin B hB) Q)
    (u.map (natToFin B hB)) w).mpr hw
  rw [relabel_natToFin_val hB hQ, map_natToFin_val hB hu] at h1
  exact h (w.map Fin.val) h1

end Markov

open Markov Detlovs in
/-- **Every partial recursive function is computed by a Markov normal
algorithm, in the strict (inapplicability) convention — by the
Detlovs-faithful compiler.**  A second, method-faithful proof of
`partrec_to_markovComputesStrict`: `Nat.Partrec'` constructor induction
emits and composes normal algorithms directly (`hasBlock_partrec'`),
the seven-rule wrapper turns the calling convention into bare unary words
(`exists_wrapped`), and the letter-bounded `ℕ`-program truncates to
`Fin B` and flattens to the literal `Fin (k+1)` alphabet. -/
theorem detlovs_partrec_to_markovComputesStrict (f : NatPFun) (hf : Nat.Partrec f) :
    MarkovComputesStrict f := by
  -- present `f` on the vector basis and compile it
  have hp : @Nat.Partrec' 1 (fun v : List.Vector ℕ 1 => f v.head) :=
    Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hf)
  obtain ⟨Q, B, hB, hbound, hgraph, hdiv⟩ :=
    exists_wrapped (hasBlock_partrec' hp).toMCompiled
  have hstickB : stick < B := by
    have h0 : stick = 0 := rfl
    omega
  have hrep : ∀ n : ℕ, ∀ x ∈ List.replicate n stick, x < B := by
    intro n x hx
    rw [(List.mem_replicate.mp hx).2]
    exact hstickB
  have hmapRep : ∀ n : ℕ, (List.replicate n stick).map (natToFin B hB)
      = List.replicate n (natToFin B hB stick) := fun n => List.map_replicate ..
  -- flatten the truncated program to the literal `Fin (k+1)` alphabet
  obtain ⟨k, φ, hgr2, hno2⟩ :=
    exists_flatten_unary_strict (relabel (natToFin B hB) Q) (natToFin B hB stick)
  refine ⟨k, relabel φ (relabel (natToFin B hB) Q), fun n m => ?_, fun n hnd w => ?_⟩
  · rw [hgr2 n m, ← hmapRep n, ← hmapRep m,
      outputs_natToFin_iff hB hbound (hrep n) (hrep m)]
    exact hgraph n m
  · refine hno2 n ?_ w
    rw [← hmapRep n]
    exact not_outputs_natToFin hB hbound (hrep n) (hdiv n hnd)

/-- **`PartrecToMarkovStatement`, by the Detlovs-faithful compiler.**
The strict form with the inapplicability clause forgotten. -/
theorem detlovs_partrecToMarkovStatement : PartrecToMarkovStatement :=
  fun f hf => MarkovComputes.of_strict (detlovs_partrec_to_markovComputesStrict f hf)

/-- The Markov spoke of the equivalence graph, re-proved end to end through
the Detlovs-faithful compiler (independent of the TM0-simulation route of
`Models/PartrecMarkovFinal.lean`). -/
theorem markovSpokeDetlovs : PartrecSpoke MarkovComputes :=
  markovSpoke_of_partrecToMarkov detlovs_partrecToMarkovStatement

/-- **The spoke also holds at the strict, textbook-convention level, through
the Detlovs-faithful compiler.**  The interpretation direction factors
through `MarkovComputes.of_strict` (a strict program is in particular a
graph program) and `markov_to_partrec`; the compilation direction is
`detlovs_partrec_to_markovComputesStrict` itself. -/
theorem markovSpokeStrictDetlovs : PartrecSpoke MarkovComputesStrict :=
  ⟨fun {f} =>
    ⟨fun h => markov_to_partrec (MarkovComputes.of_strict h),
     fun hf => detlovs_partrec_to_markovComputesStrict f hf⟩⟩

end ComputabilityEquivalence
