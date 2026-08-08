# Architecture

How the development is organized, and how each of the two proofs of the
compilation direction works. Lean names in backticks; files are relative to
`ComputabilityEquivalence/`.

## The semantics and the statement

`Models/Markov.lean` is the literal ordered string-rewriting semantics of a
Markov normal algorithm: apply the first rule (in scheme order) whose left
side occurs in the word; within that rule, replace the leftmost occurrence;
a terminal rule halts after its rewrite; if no rule applies, the algorithm
halts with the word unchanged. `run` is the fuelled evaluator and
`Outputs p u v := ∃ fuel, run fuel p u = some v` the graph semantics.
An empty left side occurs at the front of every word (Markov's convention),
so an empty-lhs rule prepends its right side.

`MarkovPartrec.lean` defines the computability predicates over unary words:

- `MarkovComputes f`: some program over some finite alphabet `Fin (k+1)`
  satisfies `m ∈ f n ↔ Outputs p (replicate n 0) (replicate m 0)`;
- `MarkovComputesStrict f`: additionally, on every `n` outside `f`'s
  domain the program has **no output word at all** — the textbook
  inapplicability convention.

The same file proves the interpretation direction `markov_to_partrec`
(a primitive-recursive fuelled interpreter of the rewriting semantics,
extracted through `Nat.rfindOpt`), so the open direction is compilation:
`PartrecToMarkovStatement := ∀ f, Nat.Partrec f → MarkovComputes f`.
`Hub.lean`/`Equivalence.lean` package a completed model as a *spoke*
(`PartrecSpoke C := ∀ f, C f ↔ Nat.Partrec f`) of the equivalence graph
centred on `Nat.Partrec`.

## Shared word-rewriting substrate

Common to both routes (`Models/Markov{Basic,Frame,Position,Bounds,
Primitives,Encoding,ScanEmit,Copy}.lean`): determinism (`run_mono`,
`outputs_unique`); multi-step reachability `Reaches` and counted
reachability `ReachesN`; ordered union of rule lists
(`step_append_left/right` — first-rule priority made compositional); frame
lemmas (inert context survives a run); injective alphabet relabelling
(`relabel`, `outputs_map_iff`, and the divergence transport
`not_outputs_relabel_of_not_outputs`); the `sep`-terminated unary encoding
`encList` with a verified greedy decoder; travel/erase/scan-emit marker
gadgets with their correctness lemmas; and the alphabet flattening
`exists_flatten_unary_strict` (`Models/MarkovFlatten.lean`), which sends any
finite-alphabet program to a literal `Fin (k+1)` alphabet with the tally
letter at `0`, transporting both the graph condition and total divergence.

## Route A: machine simulation

`partrec_to_markovComputesStrict` (`Models/PartrecMarkovFinal.lean`)
composes five phases:

1. **Replicate-I/O codes** (`Models/ReplicateCode.lean`): every
   `Nat.Partrec f` has a `Turing.ToPartrec.Code` consuming
   `List.replicate n 1` and producing `List.replicate m 0`, so no binary
   numerals ever appear in I/O.
2. **Mathlib's machine spine** `Partrec → TM2 → TM1 → TM0`, joined and
   support-bounded here (`Models/PartrecToTM2.lean`,
   `Models/PartrecTM2ToTM1.lean`, `Models/MarkovTM0Support.lean` — the
   infinite TM1-to-TM0 label type is restricted to its finite reachable
   support so the alphabet is genuinely finite), with the halting
   **iff** (`Models/PartrecMarkovIff.lean`,
   `Models/MarkovTM0Completeness.lean`) rather than only the forward
   simulation.
3. **TM0 simulated by a normal algorithm**
   (`Models/MarkovTM0.lean`): a configuration is a framed word, one machine
   step is one block of rewriting steps.
4. **Markov-level I/O wrapping**: an encoder turning the bare unary input
   into the machine's tape encoding (`Models/PartrecIOWrap.lean`,
   `Models/MarkovScanEmit.lean`) and a decoder tallying the halted tape
   back into unary and halting with a terminal rule
   (`Models/PartrecDecoder.lean`, `Models/TrListDecode.lean`).
5. **Gluing and flattening** (`Models/PartrecGlue.lean`): encoder rules,
   relabelled simulation, decoder, and an unconditional bootstrap rule
   *last*, so rule order sequences the phases; then
   `exists_flatten_unary_strict`.

## Route B: the Detlovs-faithful compiler

Detlovs' original method is a direct induction on the recursive-function
constructors, composing normal-algorithm schemas — no machine model. The
compiler follows it over Mathlib's vector basis `Nat.Partrec'`
(`Nat.Primrec'.zero/succ/get/comp/prec` and `Partrec'.prim/comp/rfind`).
No Turing machine occurs in the transitive import closure of its final
module.

**Calling convention and block specification**
(`Models/DetlovsBlocks.lean`). A compiled *block* for
`f : List.Vector ℕ n →. ℕ` is a program over the data letters
`stick = 0`, `sep = 1`, `bnd = 2` and a private control interval
`[lo, hi)`, with start marker `lo` and done marker `lo + 1`. From
`cword lo v.toList suffix = lo :: encList stick sep v.toList ++ bnd ::
suffix` (any frame `suffix` avoiding the interval): if `y ∈ f v` the block
reaches `cword (lo+1) [y] suffix`; a reachable stuck word forces
`(f v).Dom`; and the **exit characterization** — a reachable word mentions
the done marker only if it *is* the exit for a genuine value. The last
clause is what makes black-box sequencing sound: a caller's seam rule keys
on the callee's done marker, and there is no program counter to prevent a
premature one. Syntactic disciplines (`LettersIn`, `LhsPinned`,
`DoneFree`, `NonTerminal`) make a block inert on words without its control
letters and terminal at its exit; all are decidable, so concrete emitted
programs discharge them by `decide`.

**The solo-control-letter discipline** (`Models/DetlovsSolo.lean`). A
unique in-interval control letter plays the role of a program counter:
`Solo` words carry at most one, `SoloProg` rules consume exactly one and
produce at most one, and the leftmost-rewrite decomposition makes `Solo` a
run invariant. Two payoffs: the exit characterization comes for free
(`mcompiled_of_solo`), and a group of rules keyed on one marker runs
inside a larger union exactly as it runs standalone
(`step_embed_phase`/`reaches_embed_phase`), defeating first-rule priority
without reasoning about rule order.

**Leaves** (`Models/DetlovsLeaves.lean`). `zero` and `succ` are one-rule
schemas; projection `getProg i` is a thirteen-rule algorithm whose single
index-dependent rule writes the index out as a countdown tape, so the
other twelve rules stay closed and `decide`-able.

**The induction predicate** (`Models/DetlovsRelocate.lean`).
`Block n f prog lo hi` bundles the specification with the disciplines;
`HasBlock n f` is its existential closure, and `Block.relocate` /
`HasBlock.exists_above` move a block into any fresh control interval, so a
caller allocates disjoint intervals for its callees greedily.

**Composition** (`Models/Detlovs{Regions,Fetch,Reflect,Widen,Comp,CompRun,
CompChain,CompAssemble}.lean`). A composite is a chain of stages. Each
stage fetches the parked arguments with the 29-rule solo-compatible copy
gadget `fetchProg`, runs its callee inside a nested control interval
(`reaches_embed_nested`), and relays the callee's done marker to the next
stage — rewriting it to a letter *outside* the callee's interval, so no
dormant callee rule can wake. `BlockChain` with `chain_reaches` and
`chain_stuck`, the run-linearity tool `reaches_to_stuck`, and the `mOfFn`
bridges give `hasBlock_comp`, exactly the `Nat.Partrec'.comp` constructor.

**Primitive recursion** (`Models/DetlovsPrec.lean`). `prec` is a stage
chain *in a loop* over the state `j :: k :: IH :: w` held in one region:
one rule decrements the loop head and opens the chain accumulator in a
single rewrite, the body chain recomputes the state componentwise, the
region-discard's exit marker doubles as the back-jump, and a twin rule
pops the spent zero into a one-stage exit chain. `loopVal_eq` folds the
loop onto `Nat.rec`, giving `hasBlock_prec` and, with the leaves and
`hasBlock_comp`, the whole `Nat.Primrec'` sub-induction `hasBlock_prim`.

**Minimization** (`Models/DetlovsRfind.lean`). The `rfind` program reuses
the `prec` shape over `t :: k :: w` with the test value at the head; the
pop rule fires exactly at the least zero. The convergent half is an
induction on the distance to the least zero (`Nat.mem_rfind`); the
divergent half goes *forwards* by descent on `ReachesN` — a stuck word
reaches only itself, but the decrement rule applies at every nonzero-test
loop word, so no reachable word is stuck and the callee is never opened.
`hasBlock_partrec' : Nat.Partrec' f → HasBlock n f` closes the induction,
every branch by a bare `exact`.

**Wrapper and finals** (`Models/DetlovsAssemble.lean`,
`Models/DetlovsMarkov.lean`). A seven-rule wrapper converts between bare
unary words and the calling convention: an empty-lhs `seedRule` placed
*last* fires exactly where every other rule is dormant — on the bare
input — planting a marker that `bootRule` turns into the start marker plus
an end-scout; `walkRule`/`frameRule` write the frame; on the block's done
word, `doneRule` sends the done marker to an eraser outside every rule
interval and the sole terminal `haltRule` leaves the bare unary answer.
Convergence composes the phase runs; the backward graph direction is
determinism; divergence is a progressing invariant, so off the domain the
wrapper has no output word at all. Finally `natToFin B` — a section of the
injective inclusion `Fin.val` below the wrapper's letter bound — carries
the program onto the finite alphabet `Fin B` with exact run and divergence
transport (no relabelling along a non-injective map anywhere), and
`exists_flatten_unary_strict` lands `Fin (k+1)`:
`detlovs_partrec_to_markovComputesStrict`,
`detlovs_partrecToMarkovStatement`, `markovSpokeDetlovs`,
`markovSpokeStrictDetlovs`.

## The register-machine spoke

`Models/Register*.lean` and `RegisterPartrec.lean` prove
`registerSpoke : PartrecSpoke RegisterComputes` for a literal
Shepherdson–Sturgis/Cutland URM (`zero`, `succ`, `copy`, `jumpEq`,
register-0 I/O): a primitive-recursive fuelled interpreter with no
instruction encoding, and a compiler by the same `Nat.Partrec'` induction
— relocatable code (`reaches_embed`), a `Compiled` block specification,
straight-line gadgets `copyRange`/`zeroRange`, and the `comp`/`prec`/
`rfind` cases with the divergent halves proved forwards via progressing
invariants (`not_halted_of_progressing`).

## Corollaries

Through the spoke (`MarkovCorollaries.lean`): a universal normal algorithm
exists (`markov_universal`), and no normal algorithm decides halting
(`markov_halting_undecidable`).

## Validation methodology

Beyond the kernel-checked proofs themselves: every nontrivial emitted
program shape was first machine-validated on an independent Python
implementation of the rewriting semantics (`scripts/*.py`, committed);
concrete programs are executed *inside Lean* by kernel-reduced `run`
fixtures with fuel-exact positive checks (`run (N) … = some out` next to
`run (N−1) … = none`); constructor matches close by bare `exact` against
Mathlib's inductives; and axiom hygiene is enforced per declaration — see
the Verification section of the README.
