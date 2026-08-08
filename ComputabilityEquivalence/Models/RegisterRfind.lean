import ComputabilityEquivalence.Models.RegisterPrec

/-!
# The `rfind` case of the register compiler

Sixth layer of the compilation direction of the register spoke (design overview: `docs/ARCHITECTURE.md`).  This file compiles

```
| rfind {n} {f : List.Vector ℕ (n + 1) → ℕ} :
    @Partrec' (n + 1) f → Partrec' fun v => rfind fun n => some (f (n ::ᵥ v) = 0)
```

the unbounded-search constructor of `Nat.Partrec'`.

Note that the searched function `f` in that constructor is **total** — its type
is `List.Vector ℕ (n + 1) → ℕ`, coerced into `→. ℕ` — so the block for `f`
always halts and the *only* source of divergence is the search itself.  That is
what makes the diverging half of `Compiled` tractable: it reduces to

> if `f (k ::ᵥ v) ≠ 0` for every `k`, then no configuration reachable from the
> entry is halted,

which `not_halted_of_progressing` (`Models/RegisterReaches.lean`) discharges
from the single fact that one turn of the loop moves from the boundary at `k`
to the boundary at `k + 1`.  No reverse analysis of the loop is required.

## Contents

* `rfindMid` — the register file at a loop boundary.
* the branch-free gadgets `rfindPre`, `rfindPost`, `rfindPreBody`,
  `rfindFinal`, and the composites `rfindInit`, `rfindBody`, `rfindLoop`,
  `rfindProg`.
* `blockTrans_rfindInit` / `blockTrans_rfindBody` — the two stages (gadget,
  then the callee block, then gadget), as register transformations.
* `blockTrans_rfindLoop` — the converging case: the loop walks to the least
  zero of the test.
* `rfindBnd` / `not_blockTrans_rfindProg` — the diverging case: with no zero of
  the test, the program has no exit at all.
* `callConv_cons₁` — the entry convention for the extended vector `k ::ᵥ v`.
* `compiled_rfind` — the case itself.

`exists_block_total` and `fetch_append_add` are reused from
`Models/RegisterPrec.lean`; that is the only reason this file imports the
`prec` layer rather than sitting beside it.
-/

namespace ComputabilityEquivalence.Register

/-! ## The loop-boundary register file

Composite arity is `n`; the searched function has arity `n + 1`.  With
`σ = ρ_f` (which already satisfies `n + 2 ≤ σ`, because `Compiled (n+1) f`
gives `n + 1 < ρ_f`) the frame is laid out as

```
0 .. σ-1        working area, zero at every loop boundary
σ .. σ+n-1      the saved inputs `w`           (private: σ ≥ ρ_f)
σ+n             the counter `k`
σ+n+1           the last test value `t = f (k ::ᵥ v)`
```

with composite bound `ρ = σ + n + 2`.  As in the `prec` case the clean-up
happens at the **end** of each stage, so the file at every loop boundary is a
completely explicit function of `w`, the loop variables and the entry file.
The exit test compares the test register `σ+n+1` against register `0`, which is
zero at every boundary precisely because of that clean-up — so no dedicated
constant-zero register is needed. -/
def rfindMid (σ n : ℕ) (w : ℕ → ℕ) (k t : ℕ) (R : Registers) : Registers :=
  fun j =>
    if j < σ then 0
    else if j < σ + n then w (j - σ)
    else if j = σ + n then k
    else if j = σ + n + 1 then t
    else R j

section RfindMidRead
variable {σ n j : ℕ} {w : ℕ → ℕ} {k t : ℕ} {R : Registers}

/-- Below `σ`: the cleared working area. -/
theorem rfindMid_work (h : j < σ) : rfindMid σ n w k t R j = 0 := by
  simp only [rfindMid, if_pos h]

/-- From `σ` to `σ+n`: the private copy of the inputs. -/
theorem rfindMid_saved (h1 : σ ≤ j) (h2 : j < σ + n) :
    rfindMid σ n w k t R j = w (j - σ) := by
  simp only [rfindMid, if_neg (by omega : ¬ j < σ), if_pos h2]

/-- The counter. -/
theorem rfindMid_counter (σ n : ℕ) (w : ℕ → ℕ) (k t : ℕ) (R : Registers) :
    rfindMid σ n w k t R (σ + n) = k := by
  simp only [rfindMid, if_neg (by omega : ¬ σ + n < σ),
    if_neg (by omega : ¬ σ + n < σ + n), if_true]

/-- The last test value. -/
theorem rfindMid_test (σ n : ℕ) (w : ℕ → ℕ) (k t : ℕ) (R : Registers) :
    rfindMid σ n w k t R (σ + n + 1) = t := by
  simp only [rfindMid, if_neg (by omega : ¬ σ + n + 1 < σ),
    if_neg (by omega : ¬ σ + n + 1 < σ + n), if_neg (by omega : ¬ σ + n + 1 = σ + n),
    if_true]

/-- From `σ+n+2` up: the entry file, untouched — the caller's frame. -/
theorem rfindMid_frame (h : σ + n + 2 ≤ j) : rfindMid σ n w k t R j = R j := by
  simp only [rfindMid, if_neg (by omega : ¬ j < σ), if_neg (by omega : ¬ j < σ + n),
    if_neg (by omega : ¬ j = σ + n), if_neg (by omega : ¬ j = σ + n + 1)]

end RfindMidRead

/-- Recognising a loop-boundary file region by region. -/
theorem rfindMid_eq {σ n : ℕ} {w : ℕ → ℕ} {k t : ℕ} {R S : Registers}
    (h0 : ∀ j, j < σ → S j = 0)
    (h1 : ∀ j, σ ≤ j → j < σ + n → S j = w (j - σ))
    (h2 : S (σ + n) = k) (h3 : S (σ + n + 1) = t)
    (h4 : ∀ j, σ + n + 2 ≤ j → S j = R j) :
    S = rfindMid σ n w k t R := by
  funext j
  by_cases c0 : j < σ
  · rw [h0 j c0, rfindMid_work c0]
  by_cases c1 : j < σ + n
  · rw [h1 j (by omega) c1, rfindMid_saved (by omega) c1]
  by_cases c2 : j = σ + n
  · subst c2; rw [h2, rfindMid_counter]
  by_cases c3 : j = σ + n + 1
  · subst c3; rw [h3, rfindMid_test]
  · rw [h4 j (by omega), rfindMid_frame (by omega)]

/-- `rfindMid` reads the saved-input function only below `n`. -/
theorem rfindMid_congr {σ n : ℕ} {w w' : ℕ → ℕ} (h : ∀ i, i < n → w i = w' i)
    (k t : ℕ) (R : Registers) :
    rfindMid σ n w k t R = rfindMid σ n w' k t R := by
  refine rfindMid_eq (fun j hj => rfindMid_work hj) (fun j hj1 hj2 => ?_)
    (rfindMid_counter _ _ _ _ _ _) (rfindMid_test _ _ _ _ _ _)
    fun j hj => rfindMid_frame hj
  rw [rfindMid_saved hj1 hj2, h _ (by omega)]

/-! ## The program

The prologue saves the inputs into the private bank, wipes the whole working
area, and hands `(0, v)` to the block for `f`; every later stage bumps the
counter and hands `(k+1, v)` down instead.  Both stages finish by parking the
answer in the test register and wiping the working area again, which is why
they share the same epilogue `rfindPost`. -/

/-- Prologue: save the inputs at `σ … σ+n-1`, clear the working area, and put
`v` at `1 … n` — leaving `0` (the search variable) zero. -/
def rfindPre (σ n : ℕ) : Program :=
  seq (copyRange 0 σ n) (seq (zeroRange 0 σ) (copyRange σ 1 n))

/-- Epilogue of a stage: park the answer of the arity-`n+1` block (register
`n+1`) in the test register `σ+n+1`, then wipe the working area. -/
def rfindPost (σ n : ℕ) : Program :=
  seq (copyRange (n + 1) (σ + n + 1) 1) (zeroRange 0 σ)

/-- The first stage: compute `f (0 ::ᵥ v)` into the test register, arriving at
the loop boundary for counter `0`. -/
def rfindInit (σ n : ℕ) (F : Program) : Program :=
  seq (rfindPre σ n) (seq F (rfindPost σ n))

/-- Prologue of a loop turn: bump the counter, then hand `(k+1, v)` down to the
block for `f`. -/
def rfindPreBody (σ n : ℕ) : Program :=
  seq [Instr.succ (σ + n)] (seq (copyRange (σ + n) 0 1) (copyRange σ 1 n))

/-- One turn of the loop: counter `k` becomes `k+1` and the test register
becomes `f ((k+1) ::ᵥ v)`. -/
def rfindBody (σ n : ℕ) (F : Program) : Program :=
  seq (rfindPreBody σ n) (seq F (rfindPost σ n))

/-- The unbounded loop.  The head test leaves the loop when the test register
agrees with register `0` — which holds `0` at every boundary — and otherwise
runs the body and jumps back. -/
def rfindLoop (σ n : ℕ) (B : Program) : Program :=
  [Instr.jumpEq (σ + n + 1) 0 (B.length + 2)] ++ shiftProg 1 B ++
    [Instr.jumpEq 0 0 0]

/-- Epilogue: the answer is the counter, which must land in register `n`. -/
def rfindFinal (σ n : ℕ) : Program := copyRange (σ + n) n 1

/-- The compiled block for `rfind`. -/
def rfindProg (σ n : ℕ) (F : Program) : Program :=
  seq (rfindInit σ n F) (seq (rfindLoop σ n (rfindBody σ n F)) (rfindFinal σ n))

/-! ## The gadget composites are branch-free -/

theorem jumpFree_rfindPre (σ n : ℕ) : JumpFree (rfindPre σ n) :=
  jumpFree_seq (jumpFree_copyRange _ _ _)
    (jumpFree_seq (jumpFree_zeroRange _ _) (jumpFree_copyRange _ _ _))

theorem jumpFree_rfindPost (σ n : ℕ) : JumpFree (rfindPost σ n) :=
  jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_zeroRange _ _)

theorem jumpFree_rfindPreBody (σ n : ℕ) : JumpFree (rfindPreBody σ n) := by
  refine jumpFree_seq ?_ (jumpFree_seq (jumpFree_copyRange _ _ _)
    (jumpFree_copyRange _ _ _))
  intro i hi
  rw [List.mem_singleton.mp hi]
  trivial

theorem jumpFree_rfindFinal (σ n : ℕ) : JumpFree (rfindFinal σ n) :=
  jumpFree_copyRange _ _ _

/-! ## Well-formedness -/

@[simp] theorem rfindLoop_length (σ n : ℕ) (B : Program) :
    (rfindLoop σ n B).length = B.length + 2 := by
  simp only [rfindLoop, List.length_append, List.length_cons, List.length_nil,
    shiftProg_length]
  omega

theorem targetsLE_rfindLoop {σ n : ℕ} {B : Program} (hB : TargetsLE B.length B) :
    TargetsLE (rfindLoop σ n B).length (rfindLoop σ n B) := by
  rw [rfindLoop_length]
  intro i hi
  simp only [rfindLoop] at hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · rw [List.mem_singleton.mp hi]
      show B.length + 2 ≤ B.length + 2
      exact le_refl _
    · rw [shiftProg] at hi
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
      have h' := hB i' hi'
      cases i' with
      | zero r => trivial
      | succ r => trivial
      | copy a b => trivial
      | jumpEq r s t =>
        have h2 : t ≤ B.length := h'
        show t + 1 ≤ B.length + 2
        omega
  · rw [List.mem_singleton.mp hi]
    show (0 : ℕ) ≤ B.length + 2
    exact Nat.zero_le _

theorem targetsLE_rfindInit {σ n : ℕ} {F : Program} (hF : TargetsLE F.length F) :
    TargetsLE (rfindInit σ n F).length (rfindInit σ n F) :=
  targetsLE_seq (targetsLE_of_jumpFree (jumpFree_rfindPre σ n))
    (targetsLE_seq hF (targetsLE_of_jumpFree (jumpFree_rfindPost σ n)))

theorem targetsLE_rfindBody {σ n : ℕ} {F : Program} (hF : TargetsLE F.length F) :
    TargetsLE (rfindBody σ n F).length (rfindBody σ n F) :=
  targetsLE_seq (targetsLE_of_jumpFree (jumpFree_rfindPreBody σ n))
    (targetsLE_seq hF (targetsLE_of_jumpFree (jumpFree_rfindPost σ n)))

theorem targetsLE_rfindProg {σ n : ℕ} {F : Program} (hF : TargetsLE F.length F) :
    TargetsLE (rfindProg σ n F).length (rfindProg σ n F) :=
  targetsLE_seq (targetsLE_rfindInit hF)
    (targetsLE_seq (targetsLE_rfindLoop (targetsLE_rfindBody hF))
      (targetsLE_of_jumpFree (jumpFree_rfindFinal σ n)))

theorem mentionsLT_rfindPre {σ n ρ : ℕ} (_hσ : n + 2 ≤ σ) (hρ : σ + n + 2 ≤ ρ) :
    MentionsLT ρ (rfindPre σ n) :=
  mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_seq (mentionsLT_zeroRange (by omega))
      (mentionsLT_copyRange (by omega) (by omega)))

theorem mentionsLT_rfindPost {σ n ρ : ℕ} (_hσ : n + 2 ≤ σ) (hρ : σ + n + 2 ≤ ρ) :
    MentionsLT ρ (rfindPost σ n) :=
  mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_zeroRange (by omega))

theorem mentionsLT_rfindPreBody {σ n ρ : ℕ} (_hσ : n + 2 ≤ σ) (hρ : σ + n + 2 ≤ ρ) :
    MentionsLT ρ (rfindPreBody σ n) := by
  refine mentionsLT_seq ?_ (mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_copyRange (by omega) (by omega)))
  intro i hi
  rw [List.mem_singleton.mp hi]
  show σ + n < ρ
  omega

theorem mentionsLT_rfindFinal {σ n ρ : ℕ} (_hσ : n + 2 ≤ σ) (hρ : σ + n + 2 ≤ ρ) :
    MentionsLT ρ (rfindFinal σ n) :=
  mentionsLT_copyRange (by omega) (by omega)

theorem mentionsLT_rfindInit {σ n ρ : ℕ} (hσ : n + 2 ≤ σ) (hρ : σ + n + 2 ≤ ρ)
    {F : Program} (hF : MentionsLT ρ F) : MentionsLT ρ (rfindInit σ n F) :=
  mentionsLT_seq (mentionsLT_rfindPre hσ hρ)
    (mentionsLT_seq hF (mentionsLT_rfindPost hσ hρ))

theorem mentionsLT_rfindBody {σ n ρ : ℕ} (hσ : n + 2 ≤ σ) (hρ : σ + n + 2 ≤ ρ)
    {F : Program} (hF : MentionsLT ρ F) : MentionsLT ρ (rfindBody σ n F) :=
  mentionsLT_seq (mentionsLT_rfindPreBody hσ hρ)
    (mentionsLT_seq hF (mentionsLT_rfindPost hσ hρ))

theorem mentionsLT_rfindLoop {σ n ρ : ℕ} (hρ : σ + n + 2 ≤ ρ) {B : Program}
    (hB : MentionsLT ρ B) : MentionsLT ρ (rfindLoop σ n B) := by
  intro i hi
  simp only [rfindLoop] at hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · rw [List.mem_singleton.mp hi]
      exact ⟨by omega, by omega⟩
    · exact mentionsLT_shiftProg hB i hi
  · rw [List.mem_singleton.mp hi]
    exact ⟨by omega, by omega⟩

theorem mentionsLT_rfindProg {σ n ρ : ℕ} (hσ : n + 2 ≤ σ) (hρ : σ + n + 2 ≤ ρ)
    {F : Program} (hF : MentionsLT ρ F) : MentionsLT ρ (rfindProg σ n F) :=
  mentionsLT_seq (mentionsLT_rfindInit hσ hρ hF)
    (mentionsLT_seq (mentionsLT_rfindLoop hρ (mentionsLT_rfindBody hσ hρ hF))
      (mentionsLT_rfindFinal hσ hρ))

/-! ## The branch-free gadgets, register by register

Three of the four branch-free pieces are a `seq` of `copyRange`s, `zeroRange`s
and at most one `succ`, so `actProg_seq` reduces them to a chain of the two bank
lemmas; the fourth, `rfindFinal`, is a bare `copyRange` and needs no `seq` step.
The `hσ : n + 2 ≤ σ` hypothesis is what discharges the disjointness
side-conditions of `actProg_copyRange`: it is exactly what puts the source and
destination of every transfer between the working area and the private bank on
opposite sides of `σ` (the copies touch `0`, `1 … n` and `n+1` below, and
`σ … σ+n+1` above). -/

theorem actProg_rfindPre {σ n : ℕ} (hσ : n + 2 ≤ σ) (R : Registers) (j : ℕ) :
    actProg (rfindPre σ n) R j =
      if j = 0 then 0
      else if j < n + 1 then R (j - 1)
      else if j < σ then 0
      else if j < σ + n then R (j - σ)
      else R j := by
  have eA : ∀ t, actProg (copyRange 0 σ n) R t
      = if σ ≤ t ∧ t < σ + n then R (t - σ) else R t := by
    intro t
    rw [actProg_copyRange (a := 0) (b := σ) n (Or.inl (by omega)) R t]
    by_cases ht : σ ≤ t ∧ t < σ + n
    · rw [if_pos ht, if_pos ht]
      congr 1
      omega
    · rw [if_neg ht, if_neg ht]
  have eB : ∀ t, actProg (zeroRange 0 σ) (actProg (copyRange 0 σ n) R) t
      = if t < σ then 0 else actProg (copyRange 0 σ n) R t := by
    intro t
    rw [actProg_zeroRange 0 σ _ t]
    by_cases ht : t < σ
    · rw [if_pos (by omega : 0 ≤ t ∧ t < 0 + σ), if_pos ht]
    · rw [if_neg (by omega : ¬ (0 ≤ t ∧ t < 0 + σ)), if_neg ht]
  rw [rfindPre, actProg_seq (jumpFree_seq (jumpFree_zeroRange _ _)
      (jumpFree_copyRange _ _ _)),
    actProg_seq (jumpFree_copyRange _ _ _),
    actProg_copyRange (a := σ) (b := 1) n (Or.inr (Or.inl (by omega))) _ j]
  by_cases h1 : 1 ≤ j ∧ j < 1 + n
  · rw [if_pos h1, if_neg (by omega : ¬ j = 0), if_pos (by omega : j < n + 1),
      eB (σ + (j - 1)), if_neg (by omega : ¬ σ + (j - 1) < σ),
      eA (σ + (j - 1)), if_pos (by omega : σ ≤ σ + (j - 1) ∧ σ + (j - 1) < σ + n)]
    congr 1
    omega
  rw [if_neg h1, eB j]
  by_cases h3 : j = 0
  · rw [if_pos h3, if_pos (by omega : j < σ)]
  rw [if_neg h3, if_neg (by omega : ¬ j < n + 1)]
  by_cases h2 : j < σ
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2, eA j]
  by_cases h4 : j < σ + n
  · rw [if_pos (by omega : σ ≤ j ∧ j < σ + n), if_pos h4]
  rw [if_neg (by omega : ¬ (σ ≤ j ∧ j < σ + n)), if_neg h4]

theorem actProg_rfindPost {σ n : ℕ} (hσ : n + 2 ≤ σ) (S : Registers) (j : ℕ) :
    actProg (rfindPost σ n) S j =
      if j < σ then 0
      else if j = σ + n + 1 then S (n + 1)
      else S j := by
  have eA : ∀ t, actProg (copyRange (n + 1) (σ + n + 1) 1) S t
      = if t = σ + n + 1 then S (n + 1) else S t := by
    intro t
    rw [actProg_copyRange (a := n + 1) (b := σ + n + 1) 1 (Or.inl (by omega)) S t]
    by_cases ht : t = σ + n + 1
    · rw [if_pos (by omega : σ + n + 1 ≤ t ∧ t < σ + n + 1 + 1), if_pos ht]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ (σ + n + 1 ≤ t ∧ t < σ + n + 1 + 1)), if_neg ht]
  rw [rfindPost, actProg_seq (jumpFree_zeroRange _ _), actProg_zeroRange 0 σ _ j]
  by_cases h1 : 0 ≤ j ∧ j < 0 + σ
  · rw [if_pos h1, if_pos (by omega : j < σ)]
  rw [if_neg h1, if_neg (by omega : ¬ j < σ), eA j]

theorem actProg_rfindPreBody {σ n : ℕ} (hσ : n + 2 ≤ σ) (T : Registers) (j : ℕ) :
    actProg (rfindPreBody σ n) T j =
      if j = 0 then T (σ + n) + 1
      else if j < n + 1 then T (σ + (j - 1))
      else if j = σ + n then T (σ + n) + 1
      else T j := by
  have eA : ∀ t, actProg [Instr.succ (σ + n)] T t
      = if t = σ + n then T (σ + n) + 1 else T t := by
    intro t
    show write T (σ + n) (T (σ + n) + 1) t = _
    by_cases ht : t = σ + n
    · rw [ht, write_self, if_pos rfl]
    · rw [write_ne _ ht, if_neg ht]
  have eB : ∀ t, actProg (copyRange (σ + n) 0 1) (actProg [Instr.succ (σ + n)] T) t
      = if t = 0 then T (σ + n) + 1 else actProg [Instr.succ (σ + n)] T t := by
    intro t
    rw [actProg_copyRange (a := σ + n) (b := 0) 1 (Or.inr (Or.inl (by omega))) _ t]
    by_cases ht : t = 0
    · rw [if_pos (by omega : 0 ≤ t ∧ t < 0 + 1), if_pos ht,
        show σ + n + (t - 0) = σ + n by omega, eA (σ + n), if_pos rfl]
    · rw [if_neg (by omega : ¬ (0 ≤ t ∧ t < 0 + 1)), if_neg ht]
  rw [rfindPreBody, actProg_seq (jumpFree_seq (jumpFree_copyRange _ _ _)
      (jumpFree_copyRange _ _ _)),
    actProg_seq (jumpFree_copyRange _ _ _),
    actProg_copyRange (a := σ) (b := 1) n (Or.inr (Or.inl (by omega))) _ j]
  by_cases h1 : 1 ≤ j ∧ j < 1 + n
  · rw [if_pos h1, if_neg (by omega : ¬ j = 0), if_pos (by omega : j < n + 1),
      eB (σ + (j - 1)), if_neg (by omega : ¬ σ + (j - 1) = 0),
      eA (σ + (j - 1)), if_neg (by omega : ¬ σ + (j - 1) = σ + n)]
  rw [if_neg h1, eB j]
  by_cases h3 : j = 0
  · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3, if_neg (by omega : ¬ j < n + 1), eA j]

theorem actProg_rfindFinal {σ n : ℕ} (hσ : n + 2 ≤ σ) (M : Registers) (j : ℕ) :
    actProg (rfindFinal σ n) M j = if j = n then M (σ + n) else M j := by
  rw [rfindFinal, actProg_copyRange (a := σ + n) (b := n) 1
    (Or.inr (Or.inl (by omega))) M j]
  by_cases h : j = n
  · rw [if_pos (by omega : n ≤ j ∧ j < n + 1), if_pos h]
    congr 1
    omega
  · rw [if_neg (by omega : ¬ (n ≤ j ∧ j < n + 1)), if_neg h]

/-! ## The two stages, as register-file transitions

The prologue stage and one turn of the loop have the same shape: a branch-free
shuffle that presents `(k, v)` to the callee in the arity-`n+1` calling
convention, the callee block itself, and the shared epilogue `rfindPost`, which
parks the callee's answer in the test register and wipes the working area.  The
callee is a black box — all we use is the `BlockTrans` its `Compiled`
hypothesis supplies plus `blockTrans_frame`, which says it cannot disturb a
register at or above its own bound `ρf`.  That is why the private bank starts
at `σ ≥ ρf`. -/

/-- **Prologue.**  From an entry file holding the arguments `w` in registers
`0 … n-1` and a zero counter register, the prologue saves the arguments,
presents `(0, v)` to `F`, and lands on the loop boundary for counter `0`. -/
theorem blockTrans_rfindInit {σ n : ℕ} (hσ : n + 2 ≤ σ) {F : Program} {ρf : ℕ}
    (hρf : ρf ≤ σ) (hFm : MentionsLT ρf F)
    {w : ℕ → ℕ} {t0 : ℕ} {R : Registers}
    (hRw : ∀ i, i < n → R i = w i) (hRc : R (σ + n) = 0)
    (hF : ∀ T : Registers, T 0 = 0 → (∀ i, i < n → T (i + 1) = w i) →
      (∀ j, n + 1 ≤ j → j < ρf → T j = 0) →
      ∃ S, BlockTrans F T S ∧ S (n + 1) = t0) :
    BlockTrans (rfindInit σ n F) R (rfindMid σ n w 0 t0 R) := by
  set T := actProg (rfindPre σ n) R with hTdef
  have hPre : BlockTrans (rfindPre σ n) R T :=
    blockTrans_of_jumpFree (jumpFree_rfindPre σ n) R
  have hT0 : T 0 = 0 := by
    rw [hTdef, actProg_rfindPre hσ, if_pos rfl]
  have hT1 : ∀ i, i < n → T (i + 1) = w i := by
    intro i hi
    rw [hTdef, actProg_rfindPre hσ, if_neg (by omega : ¬ i + 1 = 0),
      if_pos (by omega : i + 1 < n + 1), show i + 1 - 1 = i by omega]
    exact hRw i hi
  have hT2 : ∀ j, n + 1 ≤ j → j < ρf → T j = 0 := by
    intro j h1 h2
    rw [hTdef, actProg_rfindPre hσ, if_neg (by omega : ¬ j = 0),
      if_neg (by omega : ¬ j < n + 1), if_pos (by omega : j < σ)]
  obtain ⟨S, hS, hSn⟩ := hF T hT0 hT1 hT2
  have hframe : ∀ j, σ ≤ j → S j = T j := fun j hj =>
    blockTrans_frame hFm hS (by omega)
  have hPost : BlockTrans (rfindPost σ n) S (actProg (rfindPost σ n) S) :=
    blockTrans_of_jumpFree (jumpFree_rfindPost σ n) S
  have key : actProg (rfindPost σ n) S = rfindMid σ n w 0 t0 R := by
    refine rfindMid_eq ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [actProg_rfindPost hσ, if_pos hj]
    · intro j h1 h2
      rw [actProg_rfindPost hσ, if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j = σ + n + 1), hframe j h1, hTdef,
        actProg_rfindPre hσ, if_neg (by omega : ¬ j = 0),
        if_neg (by omega : ¬ j < n + 1), if_neg (by omega : ¬ j < σ), if_pos h2]
      exact hRw (j - σ) (by omega)
    · rw [actProg_rfindPost hσ, if_neg (by omega : ¬ σ + n < σ),
        if_neg (by omega : ¬ σ + n = σ + n + 1), hframe _ (by omega), hTdef,
        actProg_rfindPre hσ, if_neg (by omega : ¬ σ + n = 0),
        if_neg (by omega : ¬ σ + n < n + 1), if_neg (by omega : ¬ σ + n < σ),
        if_neg (by omega : ¬ σ + n < σ + n)]
      exact hRc
    · rw [actProg_rfindPost hσ, if_neg (by omega : ¬ σ + n + 1 < σ), if_pos rfl]
      exact hSn
    · intro j hj
      rw [actProg_rfindPost hσ, if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j = σ + n + 1), hframe j (by omega), hTdef,
        actProg_rfindPre hσ, if_neg (by omega : ¬ j = 0),
        if_neg (by omega : ¬ j < n + 1), if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j < σ + n)]
  rw [rfindInit, ← key]
  exact blockTrans_seq hPre (blockTrans_seq hS hPost)

/-- **Loop body.**  One turn: bump the counter to `k + 1`, present `(k+1, v)`
to `F`, and park the new test value.  The boundary for counter `k` becomes the
boundary for counter `k + 1`; note that the *old* test value `t` plays no role,
which is what makes the loop lemma below a clean induction. -/
theorem blockTrans_rfindBody {σ n : ℕ} (hσ : n + 2 ≤ σ) {F : Program} {ρf : ℕ}
    (hρf : ρf ≤ σ) (hFm : MentionsLT ρf F)
    {w : ℕ → ℕ} {k t t' : ℕ} {R : Registers}
    (hF : ∀ T : Registers, T 0 = k + 1 → (∀ i, i < n → T (i + 1) = w i) →
      (∀ j, n + 1 ≤ j → j < ρf → T j = 0) →
      ∃ S, BlockTrans F T S ∧ S (n + 1) = t') :
    BlockTrans (rfindBody σ n F) (rfindMid σ n w k t R)
      (rfindMid σ n w (k + 1) t' R) := by
  set M := rfindMid σ n w k t R with hMdef
  set T := actProg (rfindPreBody σ n) M with hTdef
  have hPre : BlockTrans (rfindPreBody σ n) M T :=
    blockTrans_of_jumpFree (jumpFree_rfindPreBody σ n) M
  have hT0 : T 0 = k + 1 := by
    rw [hTdef, actProg_rfindPreBody hσ, if_pos rfl, hMdef, rfindMid_counter]
  have hT1 : ∀ i, i < n → T (i + 1) = w i := by
    intro i hi
    rw [hTdef, actProg_rfindPreBody hσ, if_neg (by omega : ¬ i + 1 = 0),
      if_pos (by omega : i + 1 < n + 1), hMdef,
      rfindMid_saved (by omega) (by omega)]
    congr 1
    omega
  have hT2 : ∀ j, n + 1 ≤ j → j < ρf → T j = 0 := by
    intro j h1 h2
    rw [hTdef, actProg_rfindPreBody hσ, if_neg (by omega : ¬ j = 0),
      if_neg (by omega : ¬ j < n + 1), if_neg (by omega : ¬ j = σ + n), hMdef,
      rfindMid_work (by omega)]
  obtain ⟨S, hS, hSn⟩ := hF T hT0 hT1 hT2
  have hframe : ∀ j, σ ≤ j → S j = T j := fun j hj =>
    blockTrans_frame hFm hS (by omega)
  have hTcount : T (σ + n) = k + 1 := by
    rw [hTdef, actProg_rfindPreBody hσ, if_neg (by omega : ¬ σ + n = 0),
      if_neg (by omega : ¬ σ + n < n + 1), if_pos rfl, hMdef, rfindMid_counter]
  have hTframe : ∀ j, σ ≤ j → j ≠ σ + n → T j = M j := by
    intro j hj hne
    rw [hTdef, actProg_rfindPreBody hσ, if_neg (by omega : ¬ j = 0),
      if_neg (by omega : ¬ j < n + 1), if_neg hne]
  have hPost : BlockTrans (rfindPost σ n) S (actProg (rfindPost σ n) S) :=
    blockTrans_of_jumpFree (jumpFree_rfindPost σ n) S
  have key : actProg (rfindPost σ n) S = rfindMid σ n w (k + 1) t' R := by
    refine rfindMid_eq ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [actProg_rfindPost hσ, if_pos hj]
    · intro j h1 h2
      rw [actProg_rfindPost hσ, if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j = σ + n + 1), hframe j h1,
        hTframe j h1 (by omega), hMdef, rfindMid_saved h1 h2]
    · rw [actProg_rfindPost hσ, if_neg (by omega : ¬ σ + n < σ),
        if_neg (by omega : ¬ σ + n = σ + n + 1), hframe _ (by omega)]
      exact hTcount
    · rw [actProg_rfindPost hσ, if_neg (by omega : ¬ σ + n + 1 < σ), if_pos rfl]
      exact hSn
    · intro j hj
      rw [actProg_rfindPost hσ, if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j = σ + n + 1), hframe j (by omega),
        hTframe j (by omega) (by omega), hMdef, rfindMid_frame hj]
  rw [rfindBody, ← key]
  exact blockTrans_seq hPre (blockTrans_seq hS hPost)

/-! ## The unbounded loop

`rfindLoop σ n B` has exactly the same shape as the counted loop of the `prec`
case — one head test, the body, one unconditional back jump — but the test now
compares the test register `σ+n+1` against register `0`.  Register `0` is zero
at every loop boundary, so the test is "is the last value of `f` zero?".
Nothing about the loop *itself* knows the search terminates: the two lemmas
below describe one turn and the exit, with no claim that either ever applies.
The terminating induction (`blockTrans_rfindLoop`) chains finitely many turns
and then exits; the divergence argument (`not_blockTrans_rfindProg`) uses the
turn lemma alone, and never the exit lemma. -/

/-- One turn of the loop, as a run from the head of the loop back to the head
of the loop: the test fails, the body runs, the back jump fires. -/
theorem reaches_rfindLoop_iter {σ n : ℕ} {B : Program} {T T' : Registers}
    (hne : T (σ + n + 1) ≠ T 0) (hB : BlockTrans B T T') :
    Reaches (rfindLoop σ n B) ⟨0, T⟩ ⟨0, T'⟩ := by
  have hf : fetch (rfindLoop σ n B) 0
      = some (Instr.jumpEq (σ + n + 1) 0 (B.length + 2)) := rfl
  have h1 : StepRel (rfindLoop σ n B) ⟨0, T⟩ ⟨1, T⟩ := by
    have h := stepRel_of_fetch (R := T) hf
    simpa [execInstr, hne] using h
  have hmid : Reaches (rfindLoop σ n B) ⟨1, T⟩ ⟨B.length + 1, T'⟩ :=
    reaches_embed (B := B) [Instr.jumpEq (σ + n + 1) 0 (B.length + 2)]
      [Instr.jumpEq 0 0 0] hB
  have hf2 : fetch (rfindLoop σ n B) (B.length + 1) = some (Instr.jumpEq 0 0 0) := by
    have h := fetch_append_add
      ([Instr.jumpEq (σ + n + 1) 0 (B.length + 2)] ++ shiftProg 1 B)
      [Instr.jumpEq 0 0 0] 0
    have hidx : ([Instr.jumpEq (σ + n + 1) 0 (B.length + 2)] ++ shiftProg 1 B).length + 0
        = B.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, shiftProg_length]
      omega
    rw [hidx] at h
    exact h
  have h3 : StepRel (rfindLoop σ n B) ⟨B.length + 1, T'⟩ ⟨0, T'⟩ := by
    have h := stepRel_of_fetch (R := T') hf2
    simpa [execInstr] using h
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.tail hmid h3)

/-- When the test register agrees with register `0` the head test jumps clear
of the loop, so the loop is a `BlockTrans` that changes nothing. -/
theorem blockTrans_rfindLoop_exit {σ n : ℕ} {B : Program} {T : Registers}
    (heq : T (σ + n + 1) = T 0) : BlockTrans (rfindLoop σ n B) T T := by
  have hf : fetch (rfindLoop σ n B) 0
      = some (Instr.jumpEq (σ + n + 1) 0 (B.length + 2)) := rfl
  have h : StepRel (rfindLoop σ n B) ⟨0, T⟩ ⟨B.length + 2, T⟩ := by
    have h := stepRel_of_fetch (R := T) hf
    simpa [execInstr, heq] using h
  rw [BlockTrans, rfindLoop_length]
  exact Relation.ReflTransGen.single h

/-- **The terminating case.**  If `t y = 0` and `t` is nonzero strictly below
`y`, the loop started at any boundary `k ≤ y` runs to the boundary `y` and
stops there.  The induction is on the *remaining* number of turns `m = y - k`,
which keeps the statement first-order in `y`. -/
theorem blockTrans_rfindLoop {σ n : ℕ} (hσ : 0 < σ) {B : Program} {w : ℕ → ℕ}
    {R : Registers} {t : ℕ → ℕ}
    (hstep : ∀ k : ℕ, BlockTrans B (rfindMid σ n w k (t k) R)
      (rfindMid σ n w (k + 1) (t (k + 1)) R))
    {y : ℕ} (hy : t y = 0) (hlt : ∀ j, j < y → t j ≠ 0) :
    ∀ (m k : ℕ), k + m = y →
      BlockTrans (rfindLoop σ n B) (rfindMid σ n w k (t k) R)
        (rfindMid σ n w y (t y) R) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hky : k = y := by omega
    subst hky
    refine blockTrans_rfindLoop_exit ?_
    rw [rfindMid_test, rfindMid_work hσ]
    exact hy
  | succ m ih =>
    intro k hk
    have hne : rfindMid σ n w k (t k) R (σ + n + 1) ≠ rfindMid σ n w k (t k) R 0 := by
      rw [rfindMid_test, rfindMid_work hσ]
      exact hlt k (by omega)
    exact Relation.ReflTransGen.trans (reaches_rfindLoop_iter hne (hstep k))
      (ih (k + 1) (by omega))

/-! ## The diverging case

If `f (k ::ᵥ v)` is never zero the block must not halt.  A *reverse* analysis —
"every halted configuration would have to come from an exit test that never
fires" — would need to know the shape of every reachable configuration inside
the callee `F`, which is a black box.  Instead the argument runs forwards: the
predicate

```
Q c  :=  ∃ k, Reaches (rfindProg σ n F) c (rfindBnd … k)
```

says "some loop boundary still lies ahead of `c`".  It holds at the entry
(boundary `0` lies ahead), and it is *progressing*: a configuration with a
boundary ahead either has not reached that boundary yet — so it takes the next
step of the run towards it — or is that boundary, in which case one more turn
of the loop puts the *next* boundary ahead of it, and that turn is a nonempty
run because the counter register changes.  `not_halted_of_progressing` then
propagates `Q` along any run and rules out halting. -/

/-- The configuration at the loop boundary after `k` turns: the program counter
sits at the head of the loop (the exit of `rfindInit`), and the register file is
the boundary file for counter `k`. -/
def rfindBnd (σ n : ℕ) (F : Program) (w t : ℕ → ℕ) (R : Registers) (k : ℕ) :
    Config :=
  ⟨(rfindInit σ n F).length, rfindMid σ n w k (t k) R⟩

/-- **The diverging case.**  If the test value is never zero, no register file
is an exit of the block: the search runs forever. -/
theorem not_blockTrans_rfindProg {σ n : ℕ} (hσ : 0 < σ) {F : Program}
    {w t : ℕ → ℕ} {R : Registers}
    (hInit : BlockTrans (rfindInit σ n F) R (rfindMid σ n w 0 (t 0) R))
    (hstep : ∀ k : ℕ, BlockTrans (rfindBody σ n F) (rfindMid σ n w k (t k) R)
      (rfindMid σ n w (k + 1) (t (k + 1)) R))
    (hne : ∀ k, t k ≠ 0) :
    ∀ S, ¬ BlockTrans (rfindProg σ n F) R S := by
  intro S hS
  have hentry : Reaches (rfindProg σ n F) ⟨0, R⟩ (rfindBnd σ n F w t R 0) :=
    reaches_seq_left hInit _
  have hturn : ∀ k, Reaches (rfindProg σ n F) (rfindBnd σ n F w t R k)
      (rfindBnd σ n F w t R (k + 1)) := by
    intro k
    have hne' : rfindMid σ n w k (t k) R (σ + n + 1)
        ≠ rfindMid σ n w k (t k) R 0 := by
      rw [rfindMid_test, rfindMid_work hσ]
      exact hne k
    have h := reaches_seq_right
      (B := seq (rfindLoop σ n (rfindBody σ n F)) (rfindFinal σ n))
      (rfindInit σ n F)
      (reaches_seq_left (reaches_rfindLoop_iter hne' (hstep k)) (rfindFinal σ n))
    simpa [rfindProg, rfindBnd, Config.offset] using h
  have hbndne : ∀ k : ℕ, rfindBnd σ n F w t R k ≠ rfindBnd σ n F w t R (k + 1) := by
    intro k h
    have h2 : rfindMid σ n w k (t k) R = rfindMid σ n w (k + 1) (t (k + 1)) R :=
      congrArg Config.regs h
    have h3 := congrFun h2 (σ + n)
    rw [rfindMid_counter, rfindMid_counter] at h3
    omega
  refine not_halted_of_progressing
    (Q := fun c => ∃ k, Reaches (rfindProg σ n F) c (rfindBnd σ n F w t R k))
    ?_ ⟨0, hentry⟩ hS (halted_exit _ _)
  rintro c ⟨k, hk⟩
  rcases Relation.ReflTransGen.cases_head hk with rfl | ⟨c', h1, h2⟩
  · rcases Relation.ReflTransGen.cases_head (hturn k) with he | ⟨c', h1, h2⟩
    · exact absurd he (hbndne k)
    · exact ⟨c', h1, k + 1, h2⟩
  · exact ⟨c', h1, k, h2⟩

/-! ## Assembling the `rfind` case -/

/-- The callee's call convention, in `List.Vector` vocabulary: registers `0`
and `1 … n` holding `k` and the arguments is exactly the entry convention for
the vector `k ::ᵥ v`. -/
theorem callConv_cons₁ {n : ℕ} {v : List.Vector ℕ n} {w : ℕ → ℕ}
    (hw : ∀ i : Fin n, w i.val = v.get i) {k : ℕ} {T : Registers}
    (h0 : T 0 = k) (h1 : ∀ i, i < n → T (i + 1) = w i) :
    ∀ i : Fin (n + 1), T i.val = (k ::ᵥ v).get i := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.val_zero, List.Vector.get_cons_zero]
    exact h0
  · intro j
    have hj : T (j.val + 1) = w j.val := h1 j.val j.isLt
    simp only [Fin.val_succ, List.Vector.get_cons_succ]
    rw [hj, hw j]

/-- **The `rfind` case.**  Given a compiled block for the *total* function `f`
of arity `n + 1`, `rfindProg` is a compiled block for the unbounded search
Mathlib's `Nat.Partrec'.rfind` constructor names.

Totality of `f` is what makes the two halves of `Compiled` line up: the callee
block always halts, so the *only* source of divergence is the search itself.
The convergent half is `blockTrans_rfindLoop`, fed by `Nat.rfind_spec` and
`Nat.rfind_min`; the divergent half is `not_blockTrans_rfindProg`, fed by
`Nat.rfind_dom` — with
`f` total every `(p m).Dom` is trivial, so failing to be defined is exactly
"the test value is never zero". -/
theorem compiled_rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : Compiled (n + 1) fun v => Part.some (f v)) :
    Compiled n fun v : List.Vector ℕ n =>
      Nat.rfind fun k => Part.some (decide (f (k ::ᵥ v) = 0)) := by
  obtain ⟨F, ρf, hnf, hFt, hFm, hFspec⟩ := exists_block_total hf
  have hσ : n + 2 ≤ ρf := by omega
  refine Compiled.mk' (rfindProg ρf n F) (ρf + n + 2) (by omega)
    (targetsLE_rfindProg hFt) (mentionsLT_rfindProg hσ le_rfl (hFm.mono (by omega))) ?_
  intro v R hR1 hR2
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, ∀ i (h : i < n), w i = v.get ⟨i, h⟩ :=
    ⟨fun i => if h : i < n then v.get ⟨i, h⟩ else 0, fun _ h => dif_pos h⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℕ → ℕ, ∀ k, t k = f (k ::ᵥ v) := ⟨_, fun _ => rfl⟩
  have hRw : ∀ i, i < n → R i = w i := by
    intro i hi
    rw [hw i hi]
    exact hR1 ⟨i, hi⟩
  have hRc : R (ρf + n) = 0 := hR2 _ (by omega) (by omega)
  have hInit : BlockTrans (rfindInit ρf n F) R (rfindMid ρf n w 0 (t 0) R) := by
    refine blockTrans_rfindInit hσ le_rfl hFm hRw hRc ?_
    intro T h0 h1 h2
    obtain ⟨S, hS, hSn⟩ := hFspec (0 ::ᵥ v) T
      (callConv_cons₁ (fun i => hw i.val i.isLt) h0 h1) h2
    exact ⟨S, hS, hSn.trans (htdef 0).symm⟩
  have hBody : ∀ k : ℕ, BlockTrans (rfindBody ρf n F)
      (rfindMid ρf n w k (t k) R) (rfindMid ρf n w (k + 1) (t (k + 1)) R) := by
    intro k
    refine blockTrans_rfindBody hσ le_rfl hFm ?_
    intro T h0 h1 h2
    obtain ⟨S, hS, hSn⟩ := hFspec ((k + 1) ::ᵥ v) T
      (callConv_cons₁ (fun i => hw i.val i.isLt) h0 h1) h2
    exact ⟨S, hS, hSn.trans (htdef (k + 1)).symm⟩
  refine ⟨?_, ?_⟩
  · intro y hy
    have hy0 : t y = 0 := by
      have h := Nat.rfind_spec hy
      rw [htdef y]
      simpa using h
    have hylt : ∀ j, j < y → t j ≠ 0 := by
      intro j hj
      have h := Nat.rfind_min hy hj
      rw [htdef j]
      simpa using h
    have hLoop := blockTrans_rfindLoop (by omega : 0 < ρf) hBody hy0 hylt y 0 (by omega)
    refine ⟨actProg (rfindFinal ρf n) (rfindMid ρf n w y (t y) R), ?_, ?_⟩
    · rw [rfindProg]
      exact blockTrans_seq hInit
        (blockTrans_seq hLoop (blockTrans_of_jumpFree (jumpFree_rfindFinal _ _) _))
    · rw [actProg_rfindFinal hσ, if_pos rfl, rfindMid_counter]
  · intro S hS
    by_contra hdom
    have hne : ∀ k, t k ≠ 0 := by
      intro k hk
      have hk' : f (k ::ᵥ v) = 0 := (htdef k).symm.trans hk
      exact hdom (Nat.rfind_dom.mpr ⟨k, by simp [hk'], fun {_} _ => trivial⟩)
    exact not_blockTrans_rfindProg (by omega : 0 < ρf) hInit hBody hne S hS

end ComputabilityEquivalence.Register
