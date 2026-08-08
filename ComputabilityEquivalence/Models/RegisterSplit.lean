import ComputabilityEquivalence.Models.RegisterStraight

/-!
# Reverse simulation: reading a run of `seq A B` back as runs of `A` and `B`

`Models/RegisterReaches.lean` provides the *forward* direction of sequential
composition (`reaches_seq`): given runs of `A` and of `B`, build a run of
`seq A B`.  That is all the *convergent* half of the compiler needs.  The
*divergent* half needs the converse, and it is the harder direction: the
`Compiled` specification demands that a block whose function diverges never
halts, and to establish that for a composite one must argue that a halting run
of the composite could only have arisen from halting runs of its parts.

This file supplies that reverse reading:

* `stepRel_of_seq_left` / `stepRel_of_seq_right` — a single step of `seq A B`
  is a step of `A` (below the boundary) or a relocated step of `B` (at or
  above it), the latter never falling back below the boundary;
* `reaches_seq_split` — **reverse simulation**: a run of `seq A B` started at
  or before the boundary either stays inside `A`, or crosses the boundary
  exactly once, and is then an `A`-run to `A`'s canonical exit followed by a
  `B`-run;
* `reaches_seq_exit` — the packaged consequence: the composite's canonical
  exit is reached only *through* `A`'s canonical exit, so a halting run of
  `seq A B` decomposes into halting runs of `A` and of `B`.

Combined with `reaches_halted_eq` (determinism, `Models/RegisterBlocks.lean`),
`reaches_seq_exit` is what lets both clauses of `Compiled` be transported
across sequencing.  The last section packages exactly that: the relation

* `BlockTrans prog R S` — "started at `⟨0, R⟩`, `prog` reaches its canonical
  exit with register file `S`" —

is single-valued (`blockTrans_unique`); captures halting exactly, under the
target discipline (`halted_iff_blockTrans`); composes over `seq` in *both*
directions, again under the target discipline for both blocks
(`blockTrans_seq_iff`); and is computed outright for branch-free code
(`blockTrans_jumpFree_iff`, with the two gadgets of
`Models/RegisterStraight.lean` spelled out pointwise in
`blockTrans_copyRange_iff` and `blockTrans_zeroRange_iff`).  `Compiled.mk'`
and `Compiled.exists_block'` restate the block specification in this
vocabulary.

This does *not* banish `Reaches` from the remaining cases, and the claim
should not be overstated: `Compiled.mk'` still takes the target discipline
`TargetsLE prog.length prog` as an explicit obligation, and the back-jumps of
`prec` and `rfind` are not `seq`s of two blocks, so their loop analyses — in
particular the divergent half of `rfind` — must still be carried out at the
`Reaches`/`StepRel` level.  What the vocabulary does remove is program-counter
bookkeeping from all the *sequential* plumbing, which is the whole of `comp`
and the body of each loop iteration.
-/

namespace ComputabilityEquivalence.Register

/-! ## A step can only happen inside the program text -/

theorem pc_lt_of_stepRel {p : Program} {c c' : Config} (h : StepRel p c c') :
    c.pc < p.length := by
  by_contra hlt
  have hh : Halted p c := halted_iff_length_le.mpr (by omega)
  unfold Halted at hh
  unfold StepRel at h
  rw [hh] at h
  simp at h

/-! ## Fetching on either side of the boundary -/

theorem fetch_append_left {A B : Program} {k : ℕ} (h : k < A.length) :
    fetch (A ++ B) k = fetch A k := by
  rw [fetch_eq_getElem?, fetch_eq_getElem?, List.getElem?_append_left h]

theorem fetch_seq_left {A B : Program} {k : ℕ} (h : k < A.length) :
    fetch (seq A B) k = fetch A k := by
  rw [seq, fetch_append_left h]

theorem fetch_seq_right (A B : Program) (k : ℕ) :
    fetch (seq A B) (k + A.length) = (fetch B k).map (Instr.shift A.length) := by
  rw [fetch_eq_getElem?, fetch_eq_getElem?, seq,
    List.getElem?_append_right (by omega : A.length ≤ k + A.length)]
  simp [shiftProg, List.getElem?_map]

/-! ## Reverse simulation, one step -/

/-- Below the boundary, a step of the composite is a step of the first block. -/
theorem stepRel_of_seq_left {A B : Program} {c d : Config}
    (hlt : c.pc < A.length) (h : StepRel (seq A B) c d) : StepRel A c d := by
  unfold StepRel step at h ⊢
  rwa [fetch_seq_left hlt] at h

/-- At or above the boundary, a step of the composite is a relocated step of
the second block — and it cannot fall back below the boundary. -/
theorem stepRel_of_seq_right {A B : Program} {pc pc' : ℕ} {R R' : Registers}
    (hge : A.length ≤ pc) (h : StepRel (seq A B) ⟨pc, R⟩ ⟨pc', R'⟩) :
    StepRel B ⟨pc - A.length, R⟩ ⟨pc' - A.length, R'⟩ ∧ A.length ≤ pc' := by
  obtain ⟨k, rfl⟩ : ∃ k, pc = k + A.length := ⟨pc - A.length, by omega⟩
  unfold StepRel step at h
  rw [show (Config.mk (k + A.length) R).pc = k + A.length from rfl,
    fetch_seq_right] at h
  cases hf : fetch B k with
  | none => rw [hf] at h; simp at h
  | some i =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hEq : execInstr (Instr.shift A.length i) ⟨k + A.length, R⟩
        = (execInstr i ⟨k, R⟩).offset A.length := execInstr_shift A.length i ⟨k, R⟩
    rw [hEq] at h
    have hpc' : pc' = (execInstr i ⟨k, R⟩).pc + A.length :=
      (congrArg Config.pc h).symm
    have hregs' : R' = (execInstr i ⟨k, R⟩).regs :=
      (congrArg Config.regs h).symm
    refine ⟨?_, by omega⟩
    show StepRel B ⟨k + A.length - A.length, R⟩ ⟨pc' - A.length, R'⟩
    rw [Nat.add_sub_cancel, hpc', hregs', Nat.add_sub_cancel]
    exact stepRel_of_fetch hf

/-! ## Reverse simulation, whole runs -/

/-- **Reverse simulation for `seq`.**  A run of `seq A B` started at or before
the boundary either never leaves the first block, or crosses the boundary
exactly once: it is an `A`-run to `A`'s canonical exit followed by a `B`-run,
at program counters offset by `A.length`. -/
theorem reaches_seq_split {A B : Program} (hA : TargetsLE A.length A)
    {c d : Config} (h0 : c.pc ≤ A.length) (h : Reaches (seq A B) c d) :
    (Reaches A c d ∧ d.pc ≤ A.length) ∨
    (∃ R', Reaches A c ⟨A.length, R'⟩ ∧
      Reaches B ⟨0, R'⟩ ⟨d.pc - A.length, d.regs⟩ ∧ A.length ≤ d.pc) := by
  induction h with
  | refl => exact Or.inl ⟨Relation.ReflTransGen.refl, h0⟩
  | @tail e d _ hstep ih =>
    rcases ih with ⟨hAe, hle⟩ | ⟨R', hAc, hBe, hge⟩
    · rcases Nat.lt_or_ge e.pc A.length with hlt | hgee
      · -- the step is still inside `A`
        have hs : StepRel A e d := stepRel_of_seq_left hlt hstep
        exact Or.inl ⟨hAe.tail hs, pc_le_of_stepRel hA (Nat.le_refl _) hs⟩
      · -- the step crosses the boundary
        have hpc : e.pc = A.length := by omega
        have hs := stepRel_of_seq_right (A := A) (B := B) (pc := e.pc) (R := e.regs)
          (pc' := d.pc) (R' := d.regs) (by omega) hstep
        refine Or.inr ⟨e.regs, ?_, ?_, hs.2⟩
        · rw [← hpc]; exact hAe
        · have hs1 := hs.1
          rw [hpc, Nat.sub_self] at hs1
          exact Relation.ReflTransGen.single hs1
    · -- already past the boundary; extend the `B`-run
      have hs := stepRel_of_seq_right (A := A) (B := B) (pc := e.pc) (R := e.regs)
        (pc' := d.pc) (R' := d.regs) hge hstep
      exact Or.inr ⟨R', hAc, hBe.tail hs.1, hs.2⟩

/-- **Halting runs of a composite decompose.**  If `seq A B` halts, then it
reached `A`'s canonical exit first and `B`'s canonical exit second. -/
theorem reaches_seq_exit {A B : Program} (hA : TargetsLE A.length A)
    (hB : TargetsLE B.length B) {R : Registers} {d : Config}
    (h : Reaches (seq A B) ⟨0, R⟩ d) (hh : Halted (seq A B) d) :
    ∃ R', Reaches A ⟨0, R⟩ ⟨A.length, R'⟩ ∧
      Reaches B ⟨0, R'⟩ ⟨B.length, d.regs⟩ := by
  have hpc : d.pc = A.length + B.length := by
    have := halted_pc_eq (targetsLE_seq hA hB) (by simp) h hh
    rwa [seq_length] at this
  rcases reaches_seq_split hA (by simp) h with ⟨hAd, hle⟩ | ⟨R', hAc, hBd, _⟩
  · -- `B` is empty: the composite's exit is `A`'s exit
    have hB0 : B.length = 0 := by omega
    have hdpc : d.pc = A.length := by omega
    refine ⟨d.regs, ?_, ?_⟩
    · rw [← hdpc]; exact hAd
    · rw [hB0]; exact Relation.ReflTransGen.refl
  · refine ⟨R', hAc, ?_⟩
    have : d.pc - A.length = B.length := by omega
    rwa [this] at hBd

/-! ## Block transformations

The compiler never needs to talk about program counters: a well-formed block
is completely described by the partial map its runs induce on register files.
-/

/-- **The register transformation of a block.**  `BlockTrans prog R S` says
that `prog`, started at its entry with register file `R`, reaches its
canonical exit with register file `S`.  The canonical exit is halted
(`halted_exit`) and the machine is deterministic (`reaches_halted_eq`), so
this relation is single-valued in `S` — a partial function of `R`. -/
def BlockTrans (prog : Program) (R S : Registers) : Prop :=
  Reaches prog ⟨0, R⟩ ⟨prog.length, S⟩

theorem blockTrans_unique {prog : Program} {R S S' : Registers}
    (h : BlockTrans prog R S) (h' : BlockTrans prog R S') : S = S' :=
  congrArg Config.regs
    (reaches_halted_eq h (halted_exit prog S) h' (halted_exit prog S'))

/-- Under the target discipline, halting at all and reaching the canonical
exit are the same thing. -/
theorem halted_iff_blockTrans {prog : Program} (ht : TargetsLE prog.length prog)
    {R : Registers} :
    (∃ d, Reaches prog ⟨0, R⟩ d ∧ Halted prog d) ↔ ∃ S, BlockTrans prog R S := by
  constructor
  · rintro ⟨d, hr, hh⟩
    have hpc : d.pc = prog.length := halted_pc_eq ht (by simp) hr hh
    refine ⟨d.regs, ?_⟩
    show Reaches prog ⟨0, R⟩ ⟨prog.length, d.regs⟩
    rw [← hpc]
    exact hr
  · rintro ⟨S, hS⟩
    exact ⟨⟨prog.length, S⟩, hS, halted_exit prog S⟩

/-- A block leaves every register `≥ ρ` untouched. -/
theorem blockTrans_frame {prog : Program} {ρ : ℕ} (hm : MentionsLT ρ prog)
    {R S : Registers} (h : BlockTrans prog R S) {j : ℕ} (hj : ρ ≤ j) :
    S j = R j :=
  regs_eq_of_reaches hm h hj

theorem blockTrans_seq {A B : Program} {R S T : Registers}
    (hA : BlockTrans A R S) (hB : BlockTrans B S T) : BlockTrans (seq A B) R T :=
  reaches_seq hA hB

/-- **Sequencing, both ways.**  For well-formed blocks the transformation of
`seq A B` is exactly the relational composite of the two transformations. -/
theorem blockTrans_seq_iff {A B : Program} (hA : TargetsLE A.length A)
    (hB : TargetsLE B.length B) {R T : Registers} :
    BlockTrans (seq A B) R T ↔ ∃ S, BlockTrans A R S ∧ BlockTrans B S T := by
  constructor
  · intro h
    exact reaches_seq_exit hA hB h (halted_exit _ _)
  · rintro ⟨S, h1, h2⟩
    exact blockTrans_seq h1 h2

theorem blockTrans_of_jumpFree {p : Program} (h : JumpFree p) (R : Registers) :
    BlockTrans p R (actProg p R) :=
  reaches_of_jumpFree h R

/-- Branch-free code has a *total*, explicitly computed transformation. -/
theorem blockTrans_jumpFree_iff {p : Program} (h : JumpFree p) {R S : Registers} :
    BlockTrans p R S ↔ S = actProg p R := by
  constructor
  · intro hS
    exact blockTrans_unique hS (blockTrans_of_jumpFree h R)
  · rintro rfl
    exact blockTrans_of_jumpFree h R

/-! ## The gadgets as block transformations

`blockTrans_jumpFree_iff` composed with the `actProg` computations of
`Models/RegisterStraight.lean`, stated pointwise — the form the compiler
cases actually consume. -/

/-- The bank copy, as a block transformation. -/
theorem blockTrans_copyRange_iff {a b len : ℕ}
    (hd : a + len ≤ b ∨ b + len ≤ a ∨ a = b) {R S : Registers} :
    BlockTrans (copyRange a b len) R S ↔
      ∀ j, S j = if b ≤ j ∧ j < b + len then R (a + (j - b)) else R j := by
  rw [blockTrans_jumpFree_iff (jumpFree_copyRange a b len), funext_iff]
  exact forall_congr' fun j => by rw [actProg_copyRange len hd R j]

/-- The bank clear, as a block transformation. -/
theorem blockTrans_zeroRange_iff {a len : ℕ} {R S : Registers} :
    BlockTrans (zeroRange a len) R S ↔
      ∀ j, S j = if a ≤ j ∧ j < a + len then 0 else R j := by
  rw [blockTrans_jumpFree_iff (jumpFree_zeroRange a len), funext_iff]
  exact forall_congr' fun j => by rw [actProg_zeroRange a len R j]

/-! ## The block specification in transformation vocabulary -/

/-- Introduction rule for `Compiled` phrased with `BlockTrans`: the
convergence clause produces an exit register file with the answer in
register `n`, and the divergence clause becomes "if the block reaches its
exit at all, the function converges". -/
theorem Compiled.mk' {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    (prog : Program) (ρ : ℕ) (hn : n < ρ)
    (ht : TargetsLE prog.length prog) (hm : MentionsLT ρ prog)
    (hspec : ∀ (v : List.Vector ℕ n) (R : Registers),
      (∀ i : Fin n, R i = v.get i) →
      (∀ j, n ≤ j → j < ρ → R j = 0) →
      (∀ y, y ∈ f v → ∃ S, BlockTrans prog R S ∧ S n = y) ∧
      (∀ S, BlockTrans prog R S → (f v).Dom)) :
    Compiled n f := by
  refine ⟨prog, ρ, hn, ht, hm, ?_⟩
  intro v R hin hzero
  obtain ⟨hconv, hdiv⟩ := hspec v R hin hzero
  refine ⟨hconv, ?_⟩
  intro d hr hh
  obtain ⟨S, hS⟩ := (halted_iff_blockTrans ht).mp ⟨d, hr, hh⟩
  exact hdiv S hS

/-- Elimination rule for `Compiled` phrased with `BlockTrans`. -/
theorem Compiled.exists_block' {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    (h : Compiled n f) :
    ∃ (prog : Program) (ρ : ℕ),
      n < ρ ∧
      TargetsLE prog.length prog ∧
      MentionsLT ρ prog ∧
      (∀ (v : List.Vector ℕ n) (R : Registers),
        (∀ i : Fin n, R i = v.get i) →
        (∀ j, n ≤ j → j < ρ → R j = 0) →
        (∀ y, y ∈ f v → ∃ S, BlockTrans prog R S ∧ S n = y) ∧
        (∀ S, BlockTrans prog R S → (f v).Dom)) := by
  obtain ⟨prog, ρ, hn, ht, hm, hspec⟩ := h.exists_block
  refine ⟨prog, ρ, hn, ht, hm, ?_⟩
  intro v R hin hzero
  obtain ⟨hconv, hdiv⟩ := hspec v R hin hzero
  refine ⟨hconv, ?_⟩
  intro S hS
  exact hdiv ⟨prog.length, S⟩ hS (halted_exit prog S)

end ComputabilityEquivalence.Register
