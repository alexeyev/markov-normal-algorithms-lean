import ComputabilityEquivalence.Models.RegisterSplit

/-!
# The `comp` case of the register compiler

Fourth layer of the compilation direction of the register spoke (design overview: `docs/ARCHITECTURE.md`).  This file compiles

```
| comp {m n f} (g : Fin n → List.Vector ℕ m →. ℕ) :
  Partrec' f → (∀ i, Partrec' (g i)) →
    Partrec' fun v => (List.Vector.mOfFn fun i => g i v) >>= f
```

with `m` the arity of the composite (and of each `g i`) and `n` the number of
subfunctions (and the arity of `f`) — Mathlib's own naming.

## The difficulty, and the layout that solves it

`Compiled` does **not** promise that a block preserves its inputs; a callee may
clobber every register below its own bound `ρ`.  So the caller has to keep a
private area *above* every callee's bound.  Let

```
σ = max ρ_f (max (sup_i ρ_{g i}) (m + 1))
```

and lay the composite's frame out as

```
0 .. m-1        working inputs (handed to each callee, clobbered by it)
m               working output (the callee's answer, then the composite's)
m .. σ-1        scratch, zero at every stage boundary
σ .. σ+m-1      the saved inputs `v`          (private: σ ≥ ρ_{g i}, ρ_f)
σ+m .. σ+m+n-1  the collected results `r`     (private, likewise)
```

with composite bound `ρ = σ + m + n`.

The key design choice is that each stage does its *restore* and *clear* at the
**end**, not the beginning.  Consequently the register file at every stage
boundary is a completely explicit function of `v`, `r` and the entry file —
`compMid` below — and the induction over stages never has to reason about
callee garbage.

## Contents

* `compMid` — the stage-boundary register file, and `compMid_callConv`: it
  always satisfies the callee calling convention.
* `compInit`, `compFix`, `compStage`, `compStages`, `compFinal`, `compProg` —
  the program, built **right-nested** (`seq` is associative only up to
  `Nat.add_comm`, so right-nesting is what lets `blockTrans_seq_iff` peel one
  block at a time from the left).
* `actProg_compInit`, `actProg_compFix`, `actProg_compFinal` — every gadget
  composite is branch-free, so its effect is computed outright.
* `compStages_conv` / `compStages_div` — the two inductions over the stage
  chain: results accumulate one register at a time, and *any* halting run of
  the chain from a stage boundary must have accumulated genuine results.
* `mem_mOfFn_iff` — a vector lies in `List.Vector.mOfFn F` exactly when each
  of its entries lies in the corresponding `F i`.  (Only the forward direction
  needs an induction; the converse is `Vector.mOfFn_part_some`.)
* `compiled_comp` — the case itself.
-/

namespace ComputabilityEquivalence.Register

/-! ## `List.Vector.mOfFn` entrywise -/

/-- Forward direction of `mem_mOfFn_iff`, by induction on the arity. -/
theorem mem_of_mem_mOfFn : ∀ {n : ℕ} {F : Fin n → Part ℕ} {w : List.Vector ℕ n},
    w ∈ List.Vector.mOfFn F → ∀ i, w.get i ∈ F i := by
  intro n
  induction n with
  | zero => intro F w _ i; exact i.elim0
  | succ n ih =>
    intro F w hw i
    rw [show (List.Vector.mOfFn F) = ((F 0).bind fun a =>
        (List.Vector.mOfFn fun j => F j.succ).bind fun u => Part.some (a ::ᵥ u)) from rfl,
      Part.mem_bind_iff] at hw
    obtain ⟨a, ha, hw⟩ := hw
    rw [Part.mem_bind_iff] at hw
    obtain ⟨u, hu, hw⟩ := hw
    rw [Part.mem_some_iff] at hw
    subst hw
    refine Fin.cases ?_ ?_ i
    · rw [List.Vector.get_cons_zero]; exact ha
    · intro j; rw [List.Vector.get_cons_succ]; exact ih hu j

/-- **Membership in `mOfFn`, entrywise.**  This is the bridge between the
`Nat.Partrec'.comp` semantics — a single `Part` of vectors — and the compiler's
stage-by-stage view, in which each subfunction is evaluated separately. -/
theorem mem_mOfFn_iff {n : ℕ} {F : Fin n → Part ℕ} {w : List.Vector ℕ n} :
    w ∈ List.Vector.mOfFn F ↔ ∀ i, w.get i ∈ F i := by
  refine ⟨mem_of_mem_mOfFn, fun h => ?_⟩
  have hF : F = fun i => Part.some (w.get i) := funext fun i => Part.eq_some_iff.mpr (h i)
  rw [hF, Vector.mOfFn_part_some, List.Vector.ofFn_get]
  exact Part.mem_some _

/-! ## The calling convention -/

/-- The entry condition of `Compiled`, with the zero-scratch bound normalised
to a common `σ`: the `a` inputs `v 0 … v (a-1)` sit in registers `0 … a-1` and
registers `a … σ-1` are zero.  Registers `≥ σ` are unconstrained — that is the
caller's private area.

Normalising the bound is legitimate because a callee only *needs* zeros up to
its own `ρ ≤ σ`; supplying zeros all the way to `σ` is stronger. -/
def CallConv (σ a : ℕ) (v : ℕ → ℕ) (T : Registers) : Prop :=
  (∀ t, t < a → T t = v t) ∧ (∀ j, a ≤ j → j < σ → T j = 0)

/-! ## Stage boundaries -/

/-- **The register file between stages.**  After `k` of the `n` subfunctions
have been evaluated: the inputs are back in `0 … m-1`, the scratch area
`m … σ-1` is clear, the saved inputs sit at `σ … σ+m-1`, the `k` results
collected so far at `σ+m … σ+m+k-1`, and everything from `σ+m+k` up is as it
was at the composite's entry (in particular still zero up to `ρ`, and the
caller's frame above `ρ`).

Note that `compMid σ m 0 v r R` does not mention `r` at all, so the initial
boundary is available before any results exist. -/
def compMid (σ m k : ℕ) (v r : ℕ → ℕ) (R : Registers) : Registers :=
  fun j =>
    if j < m then v j
    else if j < σ then 0
    else if j < σ + m then v (j - σ)
    else if j < σ + m + k then r (j - (σ + m))
    else R j

/-- Every stage boundary satisfies the callee calling convention: that is the
whole point of doing the restore-and-clear at the *end* of a stage. -/
theorem compMid_callConv (σ m k : ℕ) (v r : ℕ → ℕ) (R : Registers) :
    CallConv σ m v (compMid σ m k v r R) := by
  constructor
  · intro t ht
    simp only [compMid, if_pos ht]
  · intro j h1 h2
    simp only [compMid, if_neg (by omega : ¬ j < m), if_pos h2]

/-- `compMid` reads the result function only below `k`. -/
theorem compMid_congr (σ m k : ℕ) (v : ℕ → ℕ) {r r' : ℕ → ℕ}
    (h : ∀ i, i < k → r i = r' i) (R : Registers) :
    compMid σ m k v r R = compMid σ m k v r' R := by
  funext j
  simp only [compMid]
  by_cases h1 : j < m
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : j < σ
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : j < σ + m
  · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3]
  by_cases h4 : j < σ + m + k
  · rw [if_pos h4, if_pos h4, h (j - (σ + m)) (by omega)]
  rw [if_neg h4, if_neg h4]

/-! ## The program -/

/-- Save the composite's inputs into the private area and clear the scratch. -/
def compInit (σ m : ℕ) : Program := seq (copyRange 0 σ m) (zeroRange m (σ - m))

/-- The fix-up run after the `i`-th subfunction block: park its answer (which
sits in register `m`) at `σ+m+i`, restore the inputs from the private area, and
re-clear the scratch. -/
def compFix (σ m i : ℕ) : Program :=
  seq (copyRange m (σ + m + i) 1) (seq (copyRange σ 0 m) (zeroRange m (σ - m)))

/-- One stage: a subfunction block followed by its fix-up. -/
def compStage (σ m i : ℕ) (P : Program) : Program := seq P (compFix σ m i)

/-- `k` consecutive stages, starting from subfunction `start`.  Right-nested. -/
def compStages (σ m : ℕ) (G : ℕ → Program) (start : ℕ) : ℕ → Program
  | 0 => []
  | k + 1 => seq (compStage σ m start (G start)) (compStages σ m G (start + 1) k)

/-- Move the collected results down into the input registers for `f`, and
clear the scratch above them. -/
def compFinal (σ m n : ℕ) : Program := seq (copyRange (σ + m) 0 n) (zeroRange n (σ - n))

/-- The whole composite block.  `G i` is the block for the `i`-th subfunction
and `F` the block for `f`; the trailing `copyRange n m 1` moves `f`'s answer
from *its* output register `n` to the composite's output register `m`. -/
def compProg (σ m n : ℕ) (G : ℕ → Program) (F : Program) : Program :=
  seq (compInit σ m)
    (seq (compStages σ m G 0 n)
      (seq (compFinal σ m n) (seq F (copyRange n m 1))))

/-! ## The gadget composites are branch-free -/

theorem jumpFree_compInit (σ m : ℕ) : JumpFree (compInit σ m) :=
  jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_zeroRange _ _)

theorem jumpFree_compFix (σ m i : ℕ) : JumpFree (compFix σ m i) :=
  jumpFree_seq (jumpFree_copyRange _ _ _)
    (jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_zeroRange _ _))

theorem jumpFree_compFinal (σ m n : ℕ) : JumpFree (compFinal σ m n) :=
  jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_zeroRange _ _)

/-! ## What the gadget composites do -/

/-- Saving the inputs: registers below `m` keep their values, the scratch
`m … σ-1` is cleared, and `σ … σ+m-1` receives a copy of `0 … m-1`. -/
theorem actProg_compInit {σ m : ℕ} (hm : m ≤ σ) (R : Registers) (j : ℕ) :
    actProg (compInit σ m) R j =
      if j < m then R j
      else if j < σ then 0
      else if j < σ + m then R (j - σ)
      else R j := by
  rw [compInit, actProg_seq (jumpFree_zeroRange _ _), actProg_zeroRange m (σ - m) _ j]
  by_cases h1 : m ≤ j ∧ j < m + (σ - m)
  · rw [if_pos h1, if_neg (by omega : ¬ j < m), if_pos (by omega : j < σ)]
  · rw [if_neg h1, actProg_copyRange (a := 0) (b := σ) m (Or.inl (by omega)) R j]
    by_cases h2 : j < m
    · rw [if_neg (by omega : ¬ (σ ≤ j ∧ j < σ + m)), if_pos h2]
    · rw [if_neg h2, if_neg (by omega : ¬ j < σ)]
      by_cases h3 : j < σ + m
      · rw [if_pos (by omega : σ ≤ j ∧ j < σ + m), if_pos h3]
        congr 1
        omega
      · rw [if_neg (by omega : ¬ (σ ≤ j ∧ j < σ + m)), if_neg h3]

/-- The fix-up: the answer in register `m` is parked at `σ+m+i`, the inputs are
restored from the private area, and the scratch is cleared.  Registers strictly
above `σ+m+i` — in particular the results parked by *later* stages — are
untouched. -/
theorem actProg_compFix {σ m : ℕ} (hm : m < σ) (i : ℕ) (S : Registers) (j : ℕ) :
    actProg (compFix σ m i) S j =
      if j < m then S (σ + j)
      else if j < σ then 0
      else if j = σ + m + i then S m
      else S j := by
  have e1 : ∀ t, actProg (copyRange m (σ + m + i) 1) S t
      = if t = σ + m + i then S m else S t := by
    intro t
    rw [actProg_copyRange (a := m) (b := σ + m + i) 1 (Or.inl (by omega)) S t]
    by_cases ht : t = σ + m + i
    · rw [if_pos (by omega : σ + m + i ≤ t ∧ t < σ + m + i + 1), if_pos ht]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ (σ + m + i ≤ t ∧ t < σ + m + i + 1)), if_neg ht]
  have e2 : ∀ t, actProg (copyRange σ 0 m) (actProg (copyRange m (σ + m + i) 1) S) t
      = if t < m then actProg (copyRange m (σ + m + i) 1) S (σ + t)
        else actProg (copyRange m (σ + m + i) 1) S t := by
    intro t
    rw [actProg_copyRange (a := σ) (b := 0) m (Or.inr (Or.inl (by omega))) _ t]
    by_cases ht : t < m
    · rw [if_pos (by omega : 0 ≤ t ∧ t < 0 + m), if_pos ht, Nat.sub_zero]
    · rw [if_neg (by omega : ¬ (0 ≤ t ∧ t < 0 + m)), if_neg ht]
  rw [compFix, actProg_seq (jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_zeroRange _ _)),
    actProg_seq (jumpFree_zeroRange _ _), actProg_zeroRange m (σ - m) _ j]
  by_cases h1 : m ≤ j ∧ j < m + (σ - m)
  · rw [if_pos h1, if_neg (by omega : ¬ j < m), if_pos (by omega : j < σ)]
  · rw [if_neg h1, e2 j]
    by_cases h2 : j < m
    · rw [if_pos h2, e1 (σ + j), if_neg (by omega : ¬ (σ + j = σ + m + i)), if_pos h2]
    · rw [if_neg h2, e1 j, if_neg h2, if_neg (by omega : ¬ j < σ)]

/-- The hand-off to `f`: the `n` collected results move down into registers
`0 … n-1` and the scratch `n … σ-1` is cleared.  The private area is
untouched. -/
theorem actProg_compFinal {σ m n : ℕ} (hn : n ≤ σ) (M : Registers) (j : ℕ) :
    actProg (compFinal σ m n) M j =
      if j < n then M (σ + m + j)
      else if j < σ then 0
      else M j := by
  rw [compFinal, actProg_seq (jumpFree_zeroRange _ _), actProg_zeroRange n (σ - n) _ j]
  by_cases h1 : n ≤ j ∧ j < n + (σ - n)
  · rw [if_pos h1, if_neg (by omega : ¬ j < n), if_pos (by omega : j < σ)]
  · rw [if_neg h1, actProg_copyRange (a := σ + m) (b := 0) n (Or.inr (Or.inl (by omega))) M j]
    by_cases h2 : j < n
    · rw [if_pos (by omega : 0 ≤ j ∧ j < 0 + n), if_pos h2, Nat.sub_zero]
    · rw [if_neg (by omega : ¬ (0 ≤ j ∧ j < 0 + n)), if_neg h2, if_neg (by omega : ¬ j < σ)]

/-! ## Reading `compMid`

The five regions of the stage-boundary file, as rewrite rules.  Keeping them
separate (rather than unfolding `compMid` in situ) is what makes the stage
inductions below readable: each goal names the region it is about. -/

section CompMidRead
variable {σ m k j : ℕ} {v r : ℕ → ℕ} {R : Registers}

/-- Below `m`: the restored inputs. -/
theorem compMid_input (h : j < m) : compMid σ m k v r R j = v j := by
  simp only [compMid, if_pos h]

/-- From `m` to `σ`: cleared scratch. -/
theorem compMid_scratch (h1 : m ≤ j) (h2 : j < σ) : compMid σ m k v r R j = 0 := by
  simp only [compMid, if_neg (by omega : ¬ j < m), if_pos h2]

/-- From `σ` to `σ+m`: the private copy of the inputs. -/
theorem compMid_saved (hm : m ≤ σ) (h1 : σ ≤ j) (h2 : j < σ + m) :
    compMid σ m k v r R j = v (j - σ) := by
  simp only [compMid, if_neg (by omega : ¬ j < m), if_neg (by omega : ¬ j < σ), if_pos h2]

/-- From `σ+m` to `σ+m+k`: the results collected so far. -/
theorem compMid_result (h1 : σ + m ≤ j) (h2 : j < σ + m + k) :
    compMid σ m k v r R j = r (j - (σ + m)) := by
  simp only [compMid, if_neg (by omega : ¬ j < m), if_neg (by omega : ¬ j < σ),
    if_neg (by omega : ¬ j < σ + m), if_pos h2]

/-- From `σ+m+k` up: the entry file, untouched — this is what carries the
caller's frame, and the composite's own zeros, through every stage. -/
theorem compMid_frame (h : σ + m + k ≤ j) : compMid σ m k v r R j = R j := by
  simp only [compMid, if_neg (by omega : ¬ j < m), if_neg (by omega : ¬ j < σ),
    if_neg (by omega : ¬ j < σ + m), if_neg (by omega : ¬ j < σ + m + k)]

end CompMidRead

/-! ## Well-formedness of the composite pieces -/

theorem targetsLE_compStage {σ m i : ℕ} {P : Program} (hP : TargetsLE P.length P) :
    TargetsLE (compStage σ m i P).length (compStage σ m i P) :=
  targetsLE_seq hP (targetsLE_of_jumpFree (jumpFree_compFix σ m i))

theorem targetsLE_compStages {σ m : ℕ} {G : ℕ → Program}
    (hG : ∀ i, TargetsLE (G i).length (G i)) :
    ∀ (k start : ℕ), TargetsLE (compStages σ m G start k).length (compStages σ m G start k) := by
  intro k
  induction k with
  | zero =>
    intro start
    simp only [compStages]
    exact targetsLE_of_jumpFree jumpFree_nil
  | succ k ih =>
    intro start
    simp only [compStages]
    exact targetsLE_seq (targetsLE_compStage (hG start)) (ih (start + 1))

theorem mentionsLT_compInit {σ m ρ : ℕ} (hm : m ≤ σ) (h : σ + m ≤ ρ) :
    MentionsLT ρ (compInit σ m) := by
  rw [compInit]
  exact mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_zeroRange (by omega))

theorem mentionsLT_compFix {σ m i ρ : ℕ} (hm : m ≤ σ) (h : σ + m + i + 1 ≤ ρ) :
    MentionsLT ρ (compFix σ m i) := by
  rw [compFix]
  exact mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
      (mentionsLT_zeroRange (by omega)))

theorem mentionsLT_compFinal {σ m n ρ : ℕ} (hn : n ≤ σ) (h : σ + m + n ≤ ρ) :
    MentionsLT ρ (compFinal σ m n) := by
  rw [compFinal]
  exact mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_zeroRange (by omega))

theorem mentionsLT_compStages {σ m ρ : ℕ} {G : ℕ → Program} (hm : m ≤ σ)
    (hG : ∀ i, MentionsLT ρ (G i)) :
    ∀ (k start : ℕ), σ + m + start + k ≤ ρ → MentionsLT ρ (compStages σ m G start k) := by
  intro k
  induction k with
  | zero =>
    intro start _
    simp only [compStages]
    intro i hi
    exact absurd hi List.not_mem_nil
  | succ k ih =>
    intro start hk
    simp only [compStages, compStage]
    exact mentionsLT_seq (mentionsLT_seq (hG start) (mentionsLT_compFix hm (by omega)))
      (ih (start + 1) (by omega))

/-! ## What the gadget composites do to a stage boundary -/

/-- **Entry.**  From any file holding the composite's inputs below `m`, the
prologue produces the level-0 stage boundary.  No hypothesis on the entry file
above `m` is needed: `compInit` clears the scratch itself, and `compMid` at
level `0` simply reports the entry file from `σ+m` up. -/
theorem blockTrans_compInit {σ m : ℕ} (hm : m ≤ σ) {v : ℕ → ℕ} {R : Registers}
    (hv : ∀ t, t < m → R t = v t) (r : ℕ → ℕ) :
    BlockTrans (compInit σ m) R (compMid σ m 0 v r R) := by
  rw [blockTrans_jumpFree_iff (jumpFree_compInit σ m)]
  funext j
  rw [actProg_compInit hm R j]
  by_cases h1 : j < m
  · have hL : compMid σ m 0 v r R j = v j := compMid_input h1
    rw [if_pos h1, hL, hv j h1]
  rw [if_neg h1]
  by_cases h2 : j < σ
  · have hL : compMid σ m 0 v r R j = 0 := compMid_scratch (by omega) h2
    rw [if_pos h2, hL]
  rw [if_neg h2]
  by_cases h3 : j < σ + m
  · have hL : compMid σ m 0 v r R j = v (j - σ) := compMid_saved hm (by omega) h3
    rw [if_pos h3, hL, hv (j - σ) (by omega)]
  · have hL : compMid σ m 0 v r R j = R j := compMid_frame (by omega)
    rw [if_neg h3, hL]

/-- **Stage fix-up.**  Let `S` be the file left by the `i`-th callee: it agrees
with the level-`i` boundary from `σ` up (the callee's frame lemma, available
because `σ` is at or above the callee's own register bound) and holds the
callee's answer `r i` in register `m`.  Then the fix-up produces exactly the
level-`(i+1)` boundary.

The strict `m < σ` is needed, not just `m ≤ σ`: the answer is parked at
`σ+m+i`, and for the restore `copyRange σ 0 m` to read unspoilt saved inputs
the parking slot must lie outside `σ … σ+m-1`. -/
theorem blockTrans_compFix {σ m i : ℕ} (hm : m < σ) {v r : ℕ → ℕ} {R S : Registers}
    (hS : ∀ j, σ ≤ j → S j = compMid σ m i v r R j) (hy : S m = r i) :
    BlockTrans (compFix σ m i) S (compMid σ m (i + 1) v r R) := by
  rw [blockTrans_jumpFree_iff (jumpFree_compFix σ m i)]
  funext j
  rw [actProg_compFix hm i S j]
  by_cases h1 : j < m
  · have hL : compMid σ m (i + 1) v r R j = v j := compMid_input h1
    have hR : compMid σ m i v r R (σ + j) = v (σ + j - σ) :=
      compMid_saved (by omega) (by omega) (by omega)
    rw [if_pos h1, hS (σ + j) (by omega), hL, hR]
    congr 1
    omega
  rw [if_neg h1]
  by_cases h2 : j < σ
  · have hL : compMid σ m (i + 1) v r R j = 0 := compMid_scratch (by omega) h2
    rw [if_pos h2, hL]
  rw [if_neg h2]
  by_cases h3 : j = σ + m + i
  · have hL : compMid σ m (i + 1) v r R (σ + m + i) = r (σ + m + i - (σ + m)) :=
      compMid_result (by omega) (by omega)
    rw [if_pos h3, hy, h3, hL]
    congr 1
    omega
  rw [if_neg h3, hS j (by omega)]
  by_cases h4 : j < σ + m
  · have hL : compMid σ m (i + 1) v r R j = v (j - σ) :=
      compMid_saved (by omega) (by omega) h4
    have hR : compMid σ m i v r R j = v (j - σ) := compMid_saved (by omega) (by omega) h4
    rw [hL, hR]
  by_cases h5 : j < σ + m + i
  · have hL : compMid σ m (i + 1) v r R j = r (j - (σ + m)) :=
      compMid_result (by omega) (by omega)
    have hR : compMid σ m i v r R j = r (j - (σ + m)) :=
      compMid_result (by omega) (by omega)
    rw [hL, hR]
  · have hL : compMid σ m (i + 1) v r R j = R j := compMid_frame (by omega)
    have hR : compMid σ m i v r R j = R j := compMid_frame (by omega)
    rw [hL, hR]

/-- **Hand-off to `f`.**  Applied to the final boundary, `compFinal` produces a
file that is a legitimate entry file for `f` at arity `n` with argument vector
`r`, and which still agrees with the boundary from `σ` up — so `f`'s own frame
lemma will hand the composite's entry file back at the end. -/
theorem compFinal_spec {σ m n : ℕ} (hn : n ≤ σ) (v r : ℕ → ℕ) (R : Registers) :
    ∃ N, BlockTrans (compFinal σ m n) (compMid σ m n v r R) N ∧
      CallConv σ n r N ∧ ∀ j, σ ≤ j → N j = compMid σ m n v r R j := by
  refine ⟨actProg (compFinal σ m n) (compMid σ m n v r R),
    blockTrans_of_jumpFree (jumpFree_compFinal σ m n) _, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    have h : compMid σ m n v r R (σ + m + t) = r (σ + m + t - (σ + m)) :=
      compMid_result (by omega) (by omega)
    rw [actProg_compFinal hn _ t, if_pos ht, h]
    congr 1
    omega
  · intro j h1 h2
    rw [actProg_compFinal hn _ j, if_neg (by omega : ¬ j < n), if_pos h2]
  · intro j hj
    rw [actProg_compFinal hn _ j, if_neg (by omega : ¬ j < n), if_neg (by omega : ¬ j < σ)]

/-! ## The stage chain

Both halves are inductions on the *number* of stages with the starting index
generalised, so that the inductive hypothesis speaks about the tail of the
chain — the shape `compStages` was right-nested for. -/

section Stages

variable {σ m : ℕ} {v : ℕ → ℕ} {gv : ℕ → Part ℕ} {G : ℕ → Program} {R : Registers}

/-- **Convergent half.**  If `r` records, for each of the `k` subfunctions in
range, a value the corresponding callee converges to, then the stage chain
drives the level-`start` boundary to the level-`(start+k)` one. -/
theorem compStages_conv (hmσ : m < σ) (hGm : ∀ i, MentionsLT σ (G i))
    (hGconv : ∀ (i : ℕ) (T : Registers), CallConv σ m v T →
      ∀ y, y ∈ gv i → ∃ S, BlockTrans (G i) T S ∧ S m = y) :
    ∀ (k start : ℕ) (r : ℕ → ℕ),
      (∀ i, start ≤ i → i < start + k → r i ∈ gv i) →
      BlockTrans (compStages σ m G start k) (compMid σ m start v r R)
        (compMid σ m (start + k) v r R) := by
  intro k
  induction k with
  | zero =>
    intro start r _
    simp only [compStages]
    exact blockTrans_of_jumpFree jumpFree_nil _
  | succ k ih =>
    intro start r hr
    obtain ⟨S, hS1, hS2⟩ :=
      hGconv start (compMid σ m start v r R) (compMid_callConv σ m start v r R)
        (r start) (hr start (Nat.le_refl start) (by omega))
    have hframe : ∀ j, σ ≤ j → S j = compMid σ m start v r R j :=
      fun j hj => blockTrans_frame (hGm start) hS1 hj
    have hstage : BlockTrans (compStage σ m start (G start)) (compMid σ m start v r R)
        (compMid σ m (start + 1) v r R) :=
      blockTrans_seq hS1 (blockTrans_compFix hmσ hframe hS2)
    have htail : BlockTrans (compStages σ m G (start + 1) k)
        (compMid σ m (start + 1) v r R) (compMid σ m (start + 1 + k) v r R) :=
      ih (start + 1) r (fun i h1 h2 => hr i (by omega) (by omega))
    have he : start + (k + 1) = start + 1 + k := by omega
    simp only [compStages, he]
    exact blockTrans_seq hstage htail

/-- **Divergent half.**  *Any* halting run of the stage chain started at a
stage boundary must have accumulated genuine callee values — the result table
`r'` it produces is a witness that every subfunction in range converged.  This
is the ingredient that turns "the composite block halts" into "the composite's
argument vector lies in the domain of `mOfFn`". -/
theorem compStages_div (hmσ : m < σ) (hGt : ∀ i, TargetsLE (G i).length (G i))
    (hGm : ∀ i, MentionsLT σ (G i))
    (hGconv : ∀ (i : ℕ) (T : Registers), CallConv σ m v T →
      ∀ y, y ∈ gv i → ∃ S, BlockTrans (G i) T S ∧ S m = y)
    (hGdiv : ∀ (i : ℕ) (T : Registers), CallConv σ m v T →
      ∀ S, BlockTrans (G i) T S → (gv i).Dom) :
    ∀ (k start : ℕ) (r : ℕ → ℕ) (U : Registers),
      BlockTrans (compStages σ m G start k) (compMid σ m start v r R) U →
      ∃ r', (∀ i, i < start → r' i = r i) ∧
        (∀ i, start ≤ i → i < start + k → r' i ∈ gv i) ∧
        U = compMid σ m (start + k) v r' R := by
  intro k
  induction k with
  | zero =>
    intro start r U hU
    simp only [compStages] at hU
    rw [blockTrans_jumpFree_iff jumpFree_nil, actProg_nil] at hU
    exact ⟨r, fun _ _ => rfl, fun i h1 h2 => absurd h2 (by omega), by rw [hU, Nat.add_zero]⟩
  | succ k ih =>
    intro start r U hU
    simp only [compStages] at hU
    have ht1 : TargetsLE (compStage σ m start (G start)).length (compStage σ m start (G start)) :=
      targetsLE_compStage (hGt start)
    have ht2 : TargetsLE (compStages σ m G (start + 1) k).length
        (compStages σ m G (start + 1) k) :=
      targetsLE_compStages hGt k (start + 1)
    obtain ⟨W, hW1, hW2⟩ := (blockTrans_seq_iff ht1 ht2).mp hU
    rw [compStage] at hW1
    obtain ⟨S, hS1, hS2⟩ :=
      (blockTrans_seq_iff (hGt start)
        (targetsLE_of_jumpFree (jumpFree_compFix σ m start))).mp hW1
    have hconv : CallConv σ m v (compMid σ m start v r R) := compMid_callConv σ m start v r R
    have hdom : (gv start).Dom := hGdiv start _ hconv S hS1
    obtain ⟨y, hy⟩ : ∃ y, y ∈ gv start := ⟨(gv start).get hdom, Part.get_mem hdom⟩
    obtain ⟨S', hS1', hS2'⟩ := hGconv start _ hconv y hy
    have hSy : S m = y := by rw [blockTrans_unique hS1 hS1']; exact hS2'
    obtain ⟨r₁, hr₁lo, hr₁hi⟩ :
        ∃ r₁ : ℕ → ℕ, (∀ i, i < start → r₁ i = r i) ∧ r₁ start = y :=
      ⟨Function.update r start y, fun _ hi => Function.update_of_ne (by omega) y r,
        Function.update_self start y r⟩
    have hmid : compMid σ m start v r R = compMid σ m start v r₁ R :=
      compMid_congr σ m start v (fun i hi => (hr₁lo i hi).symm) R
    have hframe : ∀ j, σ ≤ j → S j = compMid σ m start v r₁ R j := by
      intro j hj
      rw [← hmid]
      exact blockTrans_frame (hGm start) hS1 hj
    have hSm : S m = r₁ start := by rw [hSy, hr₁hi]
    have hWeq : W = compMid σ m (start + 1) v r₁ R :=
      blockTrans_unique hS2 (blockTrans_compFix hmσ hframe hSm)
    subst hWeq
    obtain ⟨r', h1, h2, h3⟩ := ih (start + 1) r₁ U hW2
    have he : start + (k + 1) = start + 1 + k := by omega
    refine ⟨r', fun i hi => ?_, fun i hi1 hi2 => ?_, ?_⟩
    · rw [h1 i (by omega), hr₁lo i hi]
    · by_cases hie : i = start
      · have hval : r' i = y := by rw [h1 i (by omega), hie, hr₁hi]
        rw [hval, hie]
        exact hy
      · exact h2 i (by omega) (by omega)
    · rw [h3, he]

end Stages

/-! ## The `comp` case

Everything above is assembled here.  The two halves of the block
specification use the two halves of the stage chain: the convergent half
threads a result table read off the witness vector `w ∈ mOfFn (fun i => g i v)`
through `compStages_conv`, while the divergent half extracts a result table
*from the halting run itself* via `compStages_div` and rebuilds a witness
vector from it.

Two bookkeeping devices keep the indices honest.  The subfunction programs
`PG : Fin n → Program` are extended to a total family `G : ℕ → Program` by
`G i = []` for `i ≥ n`, and the subfunction partial values are extended to
`gv : ℕ → Part ℕ` by `gv i = Part.some 0`; the empty program trivially meets
the stage contract with answer `0`, because a stage boundary has register `m`
zeroed.  This lets `compStages` and its two correctness lemmas be stated over
ℕ-indexed families with a numeric range, avoiding `Fin` arithmetic entirely. -/

/-- **The `Nat.Partrec'.comp` case.**  Following Mathlib's own naming for this
constructor, `m` is the arity of the composite (and of every `g i`) and `n` is
the number of subfunctions (and the arity of `f`). -/
theorem compiled_comp {m n : ℕ} {f : List.Vector ℕ n →. ℕ}
    {g : Fin n → List.Vector ℕ m →. ℕ}
    (hf : Compiled n f) (hg : ∀ i, Compiled m (g i)) :
    Compiled m (fun vec => (List.Vector.mOfFn fun i => g i vec) >>= f) := by
  obtain ⟨F, ρf, hnρf, hFt, hFm, hFspec⟩ := hf.exists_block'
  choose PG ρG _hmρG hGt' hGm' hGspec using fun i => (hg i).exists_block'
  -- The caller's private area starts above every callee's register bound.
  obtain ⟨σ, hσf, hσg, hmσ⟩ :
      ∃ σ : ℕ, ρf ≤ σ ∧ (∀ i : Fin n, ρG i ≤ σ) ∧ m < σ :=
    ⟨max ρf (max (Finset.univ.sup ρG) (m + 1)), le_max_left _ _,
      fun i => le_trans (Finset.le_sup (Finset.mem_univ i))
        (le_trans (le_max_left _ _) (le_max_right _ _)),
      lt_of_lt_of_le (Nat.lt_succ_self m)
        (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hnσ : n < σ := lt_of_lt_of_le hnρf hσf
  -- Total ℕ-indexed families extending the `Fin n`-indexed data.
  obtain ⟨G, hGval, hGnil⟩ : ∃ G : ℕ → Program,
      (∀ i : Fin n, G i = PG i) ∧ (∀ i, n ≤ i → G i = []) :=
    ⟨fun i => if h : i < n then PG ⟨i, h⟩ else [],
      fun i => dif_pos i.isLt, fun i hi => dif_neg (by omega)⟩
  have hGt : ∀ i, TargetsLE (G i).length (G i) := by
    intro i
    by_cases hi : i < n
    · have he : G i = PG ⟨i, hi⟩ := hGval ⟨i, hi⟩
      rw [he]; exact hGt' ⟨i, hi⟩
    · have he : G i = [] := hGnil i (by omega)
      rw [he]; exact targetsLE_of_jumpFree jumpFree_nil
  have hGm : ∀ i, MentionsLT σ (G i) := by
    intro i
    by_cases hi : i < n
    · have he : G i = PG ⟨i, hi⟩ := hGval ⟨i, hi⟩
      rw [he]; exact (hGm' ⟨i, hi⟩).mono (hσg ⟨i, hi⟩)
    · have he : G i = [] := hGnil i (by omega)
      rw [he]; intro x hx; exact absurd hx List.not_mem_nil
  -- Well-formedness of the four pieces and of the right-nested tails.
  have htInit : TargetsLE (compInit σ m).length (compInit σ m) :=
    targetsLE_of_jumpFree (jumpFree_compInit σ m)
  have htStages : TargetsLE (compStages σ m G 0 n).length (compStages σ m G 0 n) :=
    targetsLE_compStages hGt n 0
  have htFinal : TargetsLE (compFinal σ m n).length (compFinal σ m n) :=
    targetsLE_of_jumpFree (jumpFree_compFinal σ m n)
  have htCopy : TargetsLE (copyRange n m 1).length (copyRange n m 1) :=
    targetsLE_of_jumpFree (jumpFree_copyRange n m 1)
  have htTail : TargetsLE (seq F (copyRange n m 1)).length (seq F (copyRange n m 1)) :=
    targetsLE_seq hFt htCopy
  have htTail2 : TargetsLE (seq (compFinal σ m n) (seq F (copyRange n m 1))).length
      (seq (compFinal σ m n) (seq F (copyRange n m 1))) :=
    targetsLE_seq htFinal htTail
  have htTail3 : TargetsLE
      (seq (compStages σ m G 0 n) (seq (compFinal σ m n) (seq F (copyRange n m 1)))).length
      (seq (compStages σ m G 0 n) (seq (compFinal σ m n) (seq F (copyRange n m 1)))) :=
    targetsLE_seq htStages htTail2
  refine Compiled.mk' (compProg σ m n G F) (σ + m + n) (by omega) ?_ ?_ ?_
  · rw [compProg]
    exact targetsLE_seq htInit htTail3
  · rw [compProg]
    exact mentionsLT_seq (mentionsLT_compInit (by omega) (by omega))
      (mentionsLT_seq
        (mentionsLT_compStages (by omega) (fun i => (hGm i).mono (by omega)) n 0 (by omega))
        (mentionsLT_seq (mentionsLT_compFinal (by omega) (by omega))
          (mentionsLT_seq (hFm.mono (by omega))
            (mentionsLT_copyRange (by omega) (by omega)))))
  intro vec R hR1 _hR2
  -- The composite's inputs and its subfunctions' values, as total ℕ-indexed data.
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ, ∀ i : Fin m, v i = vec.get i :=
    ⟨fun t => if h : t < m then vec.get ⟨t, h⟩ else 0, fun i => dif_pos i.isLt⟩
  have hvR : ∀ t, t < m → R t = v t := fun t ht => (hR1 ⟨t, ht⟩).trans (hv ⟨t, ht⟩).symm
  obtain ⟨gv, hgv, hgvd⟩ : ∃ gv : ℕ → Part ℕ,
      (∀ i : Fin n, gv i = g i vec) ∧ (∀ i, n ≤ i → gv i = Part.some 0) :=
    ⟨fun i => if h : i < n then g ⟨i, h⟩ vec else Part.some 0,
      fun i => dif_pos i.isLt, fun i hi => dif_neg (by omega)⟩
  -- The stage contract, transported from `Compiled` to the ℕ-indexed families.
  have hGconv : ∀ (i : ℕ) (T : Registers), CallConv σ m v T →
      ∀ y, y ∈ gv i → ∃ S, BlockTrans (G i) T S ∧ S m = y := by
    intro i T hT y hy
    obtain ⟨hT1, hT2⟩ := hT
    by_cases hi : i < n
    · have he : G i = PG ⟨i, hi⟩ := hGval ⟨i, hi⟩
      have hgi : gv i = g ⟨i, hi⟩ vec := hgv ⟨i, hi⟩
      rw [he]
      refine (hGspec ⟨i, hi⟩ vec T (fun t => (hT1 t t.isLt).trans (hv t))
        (fun j h1 h2 => hT2 j h1 (lt_of_lt_of_le h2 (hσg ⟨i, hi⟩)))).1 y ?_
      rw [← hgi]; exact hy
    · have he : G i = [] := hGnil i (by omega)
      have h0 : y = 0 := by
        rw [hgvd i (by omega)] at hy; exact Part.mem_some_iff.mp hy
      rw [he]
      exact ⟨T, blockTrans_of_jumpFree jumpFree_nil T,
        by rw [h0]; exact hT2 m (Nat.le_refl m) hmσ⟩
  have hGdiv : ∀ (i : ℕ) (T : Registers), CallConv σ m v T →
      ∀ S, BlockTrans (G i) T S → (gv i).Dom := by
    intro i T hT S hS
    obtain ⟨hT1, hT2⟩ := hT
    by_cases hi : i < n
    · have he : G i = PG ⟨i, hi⟩ := hGval ⟨i, hi⟩
      rw [hgv ⟨i, hi⟩]
      refine (hGspec ⟨i, hi⟩ vec T (fun t => (hT1 t t.isLt).trans (hv t))
        (fun j h1 h2 => hT2 j h1 (lt_of_lt_of_le h2 (hσg ⟨i, hi⟩)))).2 S ?_
      rw [← he]; exact hS
    · rw [hgvd i (by omega)]; trivial
  have htri : n + 1 ≤ m ∨ m + 1 ≤ n ∨ n = m := by omega
  constructor
  · -- **Convergent half.**
    intro y hy
    simp only [Part.bind_eq_bind, Part.mem_bind_iff] at hy
    obtain ⟨w, hw, hyf⟩ := hy
    obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ i : Fin n, r i = w.get i :=
      ⟨fun i => if h : i < n then w.get ⟨i, h⟩ else 0, fun i => dif_pos i.isLt⟩
    have hrmem : ∀ i, 0 ≤ i → i < 0 + n → r i ∈ gv i := by
      intro i _ hi
      have hi' : i < n := by omega
      rw [hr ⟨i, hi'⟩, hgv ⟨i, hi'⟩]
      exact mem_of_mem_mOfFn hw ⟨i, hi'⟩
    have h1 : BlockTrans (compInit σ m) R (compMid σ m 0 v r R) :=
      blockTrans_compInit (by omega) hvR r
    have h2 : BlockTrans (compStages σ m G 0 n) (compMid σ m 0 v r R)
        (compMid σ m n v r R) := by
      have h := compStages_conv (R := R) hmσ hGm hGconv n 0 r hrmem
      rwa [Nat.zero_add] at h
    obtain ⟨N, hN1, hN2, _⟩ := compFinal_spec (σ := σ) (m := m) (n := n) (by omega) v r R
    obtain ⟨M, hM1, hM2⟩ :=
      (hFspec w N (fun i => (hN2.1 i i.isLt).trans (hr i))
        (fun j h1' h2' => hN2.2 j h1' (lt_of_lt_of_le h2' hσf))).1 y hyf
    refine ⟨actProg (copyRange n m 1) M, ?_, ?_⟩
    · rw [compProg]
      exact blockTrans_seq h1 (blockTrans_seq h2 (blockTrans_seq hN1
        (blockTrans_seq hM1 (blockTrans_of_jumpFree (jumpFree_copyRange n m 1) M))))
    · rw [actProg_copyRange 1 htri M m, if_pos (by omega : m ≤ m ∧ m < m + 1),
        Nat.sub_self, Nat.add_zero, hM2]
  · -- **Divergent half.**
    intro S hS
    rw [compProg] at hS
    obtain ⟨X1, hX1, hS1⟩ := (blockTrans_seq_iff htInit htTail3).mp hS
    obtain ⟨X2, hX2, hS2⟩ := (blockTrans_seq_iff htStages htTail2).mp hS1
    obtain ⟨X3, hX3, hS3⟩ := (blockTrans_seq_iff htFinal htTail).mp hS2
    obtain ⟨X4, hX4, _⟩ := (blockTrans_seq_iff hFt htCopy).mp hS3
    rw [blockTrans_unique hX1 (blockTrans_compInit (σ := σ) (by omega) hvR (fun _ => 0))] at hX2
    obtain ⟨r', _, hr'mem, hX2eq⟩ :=
      compStages_div (R := R) hmσ hGt hGm hGconv hGdiv n 0 (fun _ => 0) X2 hX2
    rw [Nat.zero_add] at hX2eq
    rw [hX2eq] at hX3
    obtain ⟨N, hN1, hN2, _⟩ := compFinal_spec (σ := σ) (m := m) (n := n) (by omega) v r' R
    rw [blockTrans_unique hX3 hN1] at hX4
    obtain ⟨w, hw⟩ : ∃ w : List.Vector ℕ n, ∀ i : Fin n, w.get i = r' i :=
      ⟨List.Vector.ofFn fun i => r' i, fun i => List.Vector.get_ofFn _ i⟩
    have hwmem : w ∈ List.Vector.mOfFn fun i => g i vec := by
      refine mem_mOfFn_iff.mpr fun i => ?_
      show w.get i ∈ g i vec
      rw [hw i, ← hgv i]
      exact hr'mem i (Nat.zero_le _) (by rw [Nat.zero_add]; exact i.isLt)
    have hdom : (f w).Dom :=
      (hFspec w N (fun i => (hN2.1 i i.isLt).trans (hw i).symm)
        (fun j h1' h2' => hN2.2 j h1' (lt_of_lt_of_le h2' hσf))).2 X4 hX4
    refine Part.dom_iff_mem.mpr ⟨(f w).get hdom, ?_⟩
    simp only [Part.bind_eq_bind, Part.mem_bind_iff]
    exact ⟨w, hwmem, Part.get_mem hdom⟩

end ComputabilityEquivalence.Register
