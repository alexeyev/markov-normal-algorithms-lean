import ComputabilityEquivalence.Models.RegisterComp

/-!
# The `prec` case of the register compiler

Fifth layer of the compilation direction of the register spoke (design overview: `docs/ARCHITECTURE.md`).  This file compiles

```
| prec {n f g} :
    @Primrec' n f →
      @Primrec' (n + 2) g →
        Primrec' fun v : List.Vector ℕ (n + 1) =>
          v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)
```

the primitive-recursion constructor of `Nat.Primrec'`.

## Contents

* `exists_block_total` / `compiled_of_total` — `Compiled` specialised to a
  *total* function.  `Nat.Primrec'` produces only total functions, so the
  divergent half of `Compiled` is vacuous here.
* `precMid` — the register file at a loop boundary.
* the program pieces and the loop `precLoop`.
* `compiled_prec` — the case itself.
-/

namespace ComputabilityEquivalence.Register

/-! ## Blocks for total functions -/

/-- `Compiled` for an everywhere-defined function, unpacked: the divergent
half carries no information, so only the convergent half survives. -/
theorem exists_block_total {n : ℕ} {f : List.Vector ℕ n → ℕ}
    (h : Compiled n fun v => Part.some (f v)) :
    ∃ (prog : Program) (ρ : ℕ),
      n < ρ ∧ TargetsLE prog.length prog ∧ MentionsLT ρ prog ∧
      ∀ (v : List.Vector ℕ n) (R : Registers),
        (∀ i : Fin n, R i = v.get i) → (∀ j, n ≤ j → j < ρ → R j = 0) →
        ∃ S, BlockTrans prog R S ∧ S n = f v := by
  obtain ⟨prog, ρ, hn, ht, hm, hspec⟩ := h.exists_block'
  exact ⟨prog, ρ, hn, ht, hm, fun v R h1 h2 => (hspec v R h1 h2).1 (f v) (Part.mem_some _)⟩

/-- Converse of `exists_block_total`: a block that always halts with the right
answer compiles a total function. -/
theorem compiled_of_total {n : ℕ} {f : List.Vector ℕ n → ℕ}
    (prog : Program) (ρ : ℕ) (hn : n < ρ)
    (ht : TargetsLE prog.length prog) (hm : MentionsLT ρ prog)
    (hspec : ∀ (v : List.Vector ℕ n) (R : Registers),
      (∀ i : Fin n, R i = v.get i) → (∀ j, n ≤ j → j < ρ → R j = 0) →
      ∃ S, BlockTrans prog R S ∧ S n = f v) :
    Compiled n fun v => Part.some (f v) :=
  Compiled.mk' prog ρ hn ht hm fun v R h1 h2 =>
    ⟨fun y hy => by
        obtain ⟨S, hS1, hS2⟩ := hspec v R h1 h2
        exact ⟨S, hS1, hS2.trans (Part.mem_some_iff.mp hy).symm⟩,
      fun _ _ => trivial⟩

/-! ## Fetching past a prefix -/

/-- Fetching at an index beyond a prefix. -/
theorem fetch_append_add : ∀ (p q : Program) (k : ℕ),
    fetch (p ++ q) (p.length + k) = fetch q k := by
  intro p
  induction p with
  | nil => intro q k; simp
  | cons i is ih =>
    intro q k
    have h : (i :: is).length + k = (is.length + k) + 1 := by
      simp only [List.length_cons]; omega
    rw [h]
    exact ih q k

/-! ## The loop-boundary register file

Composite arity is `n + 1`: the head input (the recursion bound) and the `n`
tail inputs.  With

```
σ = max ρ_f ρ_g
```

(no `n + 2` term is needed: `Compiled (n+2) g` already gives `n + 2 < ρ_g`)
the frame is laid out as

```
0 .. σ-1        working area, zero at every loop boundary
σ .. σ+n-1      the saved tail inputs `w`      (private: σ ≥ ρ_f, ρ_g)
σ+n             the counter `y`
σ+n+1           the accumulator `a`
σ+n+2           the recursion bound `x`
```

with composite bound `ρ = σ + n + 3`.  As in the `comp` case, each loop
iteration does its clean-up at the **end**, so the file at every loop boundary
is a completely explicit function of `w`, `x`, the loop variables and the entry
file. -/
def precMid (σ n : ℕ) (w : ℕ → ℕ) (x y a : ℕ) (R : Registers) : Registers :=
  fun j =>
    if j < σ then 0
    else if j < σ + n then w (j - σ)
    else if j = σ + n then y
    else if j = σ + n + 1 then a
    else if j = σ + n + 2 then x
    else R j

section PrecMidRead
variable {σ n j : ℕ} {w : ℕ → ℕ} {x y a : ℕ} {R : Registers}

/-- Below `σ`: the cleared working area. -/
theorem precMid_work (h : j < σ) : precMid σ n w x y a R j = 0 := by
  simp only [precMid, if_pos h]

/-- From `σ` to `σ+n`: the private copy of the tail inputs. -/
theorem precMid_saved (h1 : σ ≤ j) (h2 : j < σ + n) :
    precMid σ n w x y a R j = w (j - σ) := by
  simp only [precMid, if_neg (by omega : ¬ j < σ), if_pos h2]

/-- The counter. -/
theorem precMid_counter (σ n : ℕ) (w : ℕ → ℕ) (x y a : ℕ) (R : Registers) :
    precMid σ n w x y a R (σ + n) = y := by
  simp only [precMid, if_neg (by omega : ¬ σ + n < σ),
    if_neg (by omega : ¬ σ + n < σ + n), if_true]

/-- The accumulator. -/
theorem precMid_acc (σ n : ℕ) (w : ℕ → ℕ) (x y a : ℕ) (R : Registers) :
    precMid σ n w x y a R (σ + n + 1) = a := by
  simp only [precMid, if_neg (by omega : ¬ σ + n + 1 < σ),
    if_neg (by omega : ¬ σ + n + 1 < σ + n), if_neg (by omega : ¬ σ + n + 1 = σ + n),
    if_true]

/-- The recursion bound. -/
theorem precMid_bound (σ n : ℕ) (w : ℕ → ℕ) (x y a : ℕ) (R : Registers) :
    precMid σ n w x y a R (σ + n + 2) = x := by
  simp only [precMid, if_neg (by omega : ¬ σ + n + 2 < σ),
    if_neg (by omega : ¬ σ + n + 2 < σ + n), if_neg (by omega : ¬ σ + n + 2 = σ + n),
    if_neg (by omega : ¬ σ + n + 2 = σ + n + 1), if_true]

/-- From `σ+n+3` up: the entry file, untouched — the caller's frame. -/
theorem precMid_frame (h : σ + n + 3 ≤ j) : precMid σ n w x y a R j = R j := by
  simp only [precMid, if_neg (by omega : ¬ j < σ), if_neg (by omega : ¬ j < σ + n),
    if_neg (by omega : ¬ j = σ + n), if_neg (by omega : ¬ j = σ + n + 1),
    if_neg (by omega : ¬ j = σ + n + 2)]

end PrecMidRead

/-- Recognising a loop-boundary file region by region. -/
theorem precMid_eq {σ n : ℕ} {w : ℕ → ℕ} {x y a : ℕ} {R S : Registers}
    (h0 : ∀ j, j < σ → S j = 0)
    (h1 : ∀ j, σ ≤ j → j < σ + n → S j = w (j - σ))
    (h2 : S (σ + n) = y) (h3 : S (σ + n + 1) = a) (h4 : S (σ + n + 2) = x)
    (h5 : ∀ j, σ + n + 3 ≤ j → S j = R j) :
    S = precMid σ n w x y a R := by
  funext j
  by_cases c0 : j < σ
  · rw [h0 j c0, precMid_work c0]
  by_cases c1 : j < σ + n
  · rw [h1 j (by omega) c1, precMid_saved (by omega) c1]
  by_cases c2 : j = σ + n
  · subst c2; rw [h2, precMid_counter]
  by_cases c3 : j = σ + n + 1
  · subst c3; rw [h3, precMid_acc]
  by_cases c4 : j = σ + n + 2
  · subst c4; rw [h4, precMid_bound]
  · rw [h5 j (by omega), precMid_frame (by omega)]

/-- `precMid` reads the saved-input function only below `n`. -/
theorem precMid_congr {σ n : ℕ} {w w' : ℕ → ℕ} (h : ∀ i, i < n → w i = w' i)
    (x y a : ℕ) (R : Registers) :
    precMid σ n w x y a R = precMid σ n w' x y a R := by
  refine precMid_eq (fun j hj => precMid_work hj) (fun j hj1 hj2 => ?_)
    (precMid_counter _ _ _ _ _ _ _) (precMid_acc _ _ _ _ _ _ _)
    (precMid_bound _ _ _ _ _ _ _) fun j hj => precMid_frame hj
  rw [precMid_saved hj1 hj2, h _ (by omega)]

/-! ## The program -/

/-- Prologue, before the base block runs: save the head input (the recursion
bound) at `σ+n+2`, save the tail inputs at `σ … σ+n-1`, move the tail down into
`0 … n-1` for the base block, and clear the rest of the working area. -/
def precPre (σ n : ℕ) : Program :=
  seq (copyRange 0 (σ + n + 2) 1)
    (seq (copyRange 1 σ n) (seq (copyRange σ 0 n) (zeroRange n (σ - n))))

/-- Prologue, after the base block: park its answer in the accumulator, clear
the counter, and clear the working area — producing the loop boundary at
counter value `0`. -/
def precPost (σ n : ℕ) : Program :=
  seq (copyRange n (σ + n + 1) 1) (seq (zeroRange (σ + n) 1) (zeroRange 0 σ))

/-- Prologue: seed the loop with `a = f w`, `y = 0`. -/
def precInit (σ n : ℕ) (F : Program) : Program :=
  seq (precPre σ n) (seq F (precPost σ n))

/-- Loop body, before the step block: hand it `(y, a, w)` in registers
`0 … n+1`. -/
def precPreBody (σ n : ℕ) : Program :=
  seq (copyRange (σ + n) 0 1) (seq (copyRange (σ + n + 1) 1 1) (copyRange σ 2 n))

/-- Loop body, after the step block: park its answer in the accumulator,
advance the counter, and clear the working area. -/
def precPostBody (σ n : ℕ) : Program :=
  seq (copyRange (n + 2) (σ + n + 1) 1)
    (seq [Instr.succ (σ + n)] (zeroRange 0 σ))

/-- One loop iteration. -/
def precBody (σ n : ℕ) (G : Program) : Program :=
  seq (precPreBody σ n) (seq G (precPostBody σ n))

/-- **The counted loop.**  `jumpEq (σ+n) (σ+n+2)` compares the counter against
the recursion bound and exits to the canonical exit `B.length + 2`; the body
sits at program counters `1 … B.length`; the closing `jumpEq 0 0 0` is an
unconditional back-jump (register `0` always equals itself).

The shape is exactly `P ++ shiftProg P.length B ++ S` with `P` the head test
and `S` the back-jump, which is what `reaches_embed` consumes. -/
def precLoop (σ n : ℕ) (B : Program) : Program :=
  [Instr.jumpEq (σ + n) (σ + n + 2) (B.length + 2)] ++ shiftProg 1 B ++
    [Instr.jumpEq 0 0 0]

/-- Move the accumulator into the composite's output register `n+1`. -/
def precFinal (σ n : ℕ) : Program := copyRange (σ + n + 1) (n + 1) 1

/-- The whole primitive-recursion block. -/
def precProg (σ n : ℕ) (F G : Program) : Program :=
  seq (precInit σ n F) (seq (precLoop σ n (precBody σ n G)) (precFinal σ n))

/-! ## The gadget composites are branch-free -/

theorem jumpFree_precPre (σ n : ℕ) : JumpFree (precPre σ n) :=
  jumpFree_seq (jumpFree_copyRange _ _ _)
    (jumpFree_seq (jumpFree_copyRange _ _ _)
      (jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_zeroRange _ _)))

theorem jumpFree_precPost (σ n : ℕ) : JumpFree (precPost σ n) :=
  jumpFree_seq (jumpFree_copyRange _ _ _)
    (jumpFree_seq (jumpFree_zeroRange _ _) (jumpFree_zeroRange _ _))

theorem jumpFree_precPreBody (σ n : ℕ) : JumpFree (precPreBody σ n) :=
  jumpFree_seq (jumpFree_copyRange _ _ _)
    (jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_copyRange _ _ _))

theorem jumpFree_precPostBody (σ n : ℕ) : JumpFree (precPostBody σ n) := by
  refine jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_seq ?_ (jumpFree_zeroRange _ _))
  intro i hi
  rw [List.mem_singleton.mp hi]
  trivial

theorem jumpFree_precFinal (σ n : ℕ) : JumpFree (precFinal σ n) :=
  jumpFree_copyRange _ _ _

/-! ## Well-formedness -/

@[simp] theorem precLoop_length (σ n : ℕ) (B : Program) :
    (precLoop σ n B).length = B.length + 2 := by
  simp only [precLoop, List.length_append, List.length_cons, List.length_nil,
    shiftProg_length]
  omega

theorem targetsLE_precLoop {σ n : ℕ} {B : Program} (hB : TargetsLE B.length B) :
    TargetsLE (precLoop σ n B).length (precLoop σ n B) := by
  rw [precLoop_length]
  intro i hi
  simp only [precLoop] at hi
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

theorem targetsLE_precBody {σ n : ℕ} {G : Program} (hG : TargetsLE G.length G) :
    TargetsLE (precBody σ n G).length (precBody σ n G) :=
  targetsLE_seq (targetsLE_of_jumpFree (jumpFree_precPreBody σ n))
    (targetsLE_seq hG (targetsLE_of_jumpFree (jumpFree_precPostBody σ n)))

theorem targetsLE_precInit {σ n : ℕ} {F : Program} (hF : TargetsLE F.length F) :
    TargetsLE (precInit σ n F).length (precInit σ n F) :=
  targetsLE_seq (targetsLE_of_jumpFree (jumpFree_precPre σ n))
    (targetsLE_seq hF (targetsLE_of_jumpFree (jumpFree_precPost σ n)))

theorem targetsLE_precProg {σ n : ℕ} {F G : Program}
    (hF : TargetsLE F.length F) (hG : TargetsLE G.length G) :
    TargetsLE (precProg σ n F G).length (precProg σ n F G) :=
  targetsLE_seq (targetsLE_precInit hF)
    (targetsLE_seq (targetsLE_precLoop (targetsLE_precBody hG))
      (targetsLE_of_jumpFree (jumpFree_precFinal σ n)))

theorem mentionsLT_precPre {σ n ρ : ℕ} (hσ : n + 2 ≤ σ) (hρ : σ + n + 3 ≤ ρ) :
    MentionsLT ρ (precPre σ n) :=
  mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
      (mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
        (mentionsLT_zeroRange (by omega))))

theorem mentionsLT_precPost {σ n ρ : ℕ} (_hσ : n + 2 ≤ σ) (hρ : σ + n + 3 ≤ ρ) :
    MentionsLT ρ (precPost σ n) :=
  mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_seq (mentionsLT_zeroRange (by omega)) (mentionsLT_zeroRange (by omega)))

theorem mentionsLT_precPreBody {σ n ρ : ℕ} (_hσ : n + 2 ≤ σ) (hρ : σ + n + 3 ≤ ρ) :
    MentionsLT ρ (precPreBody σ n) :=
  mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
      (mentionsLT_copyRange (by omega) (by omega)))

theorem mentionsLT_precPostBody {σ n ρ : ℕ} (_hσ : n + 2 ≤ σ) (hρ : σ + n + 3 ≤ ρ) :
    MentionsLT ρ (precPostBody σ n) := by
  refine mentionsLT_seq (mentionsLT_copyRange (by omega) (by omega))
    (mentionsLT_seq ?_ (mentionsLT_zeroRange (by omega)))
  intro i hi
  rw [List.mem_singleton.mp hi]
  show σ + n < ρ
  omega

theorem mentionsLT_precFinal {σ n ρ : ℕ} (_hσ : n + 2 ≤ σ) (hρ : σ + n + 3 ≤ ρ) :
    MentionsLT ρ (precFinal σ n) :=
  mentionsLT_copyRange (by omega) (by omega)

theorem mentionsLT_precLoop {σ n ρ : ℕ} {B : Program} (_hσ : n + 2 ≤ σ)
    (hρ : σ + n + 3 ≤ ρ) (hB : MentionsLT ρ B) : MentionsLT ρ (precLoop σ n B) := by
  have hB' : MentionsLT ρ (shiftProg 1 B) := mentionsLT_shiftProg hB
  intro i hi
  simp only [precLoop] at hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · rw [List.mem_singleton.mp hi]; exact ⟨by omega, by omega⟩
    · exact hB' i hi
  · rw [List.mem_singleton.mp hi]; exact ⟨by omega, by omega⟩

theorem mentionsLT_precProg {σ n ρ : ℕ} {F G : Program} (hσ : n + 2 ≤ σ)
    (hρ : σ + n + 3 ≤ ρ) (hF : MentionsLT ρ F) (hG : MentionsLT ρ G) :
    MentionsLT ρ (precProg σ n F G) :=
  mentionsLT_seq
    (mentionsLT_seq (mentionsLT_precPre hσ hρ)
      (mentionsLT_seq hF (mentionsLT_precPost hσ hρ)))
    (mentionsLT_seq
      (mentionsLT_precLoop hσ hρ
        (mentionsLT_seq (mentionsLT_precPreBody hσ hρ)
          (mentionsLT_seq hG (mentionsLT_precPostBody hσ hρ))))
      (mentionsLT_precFinal hσ hρ))

/-! ## What the branch-free pieces do -/

theorem actProg_precPre {σ n : ℕ} (hσ : n + 2 ≤ σ) (R : Registers) (j : ℕ) :
    actProg (precPre σ n) R j =
      if j < n then R (j + 1)
      else if j < σ then 0
      else if j < σ + n then R (j - σ + 1)
      else if j = σ + n + 2 then R 0
      else R j := by
  have eA : ∀ t, actProg (copyRange 0 (σ + n + 2) 1) R t
      = if t = σ + n + 2 then R 0 else R t := by
    intro t
    rw [actProg_copyRange (a := 0) (b := σ + n + 2) 1 (Or.inl (by omega)) R t]
    by_cases ht : t = σ + n + 2
    · rw [if_pos (by omega : σ + n + 2 ≤ t ∧ t < σ + n + 2 + 1), if_pos ht]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ (σ + n + 2 ≤ t ∧ t < σ + n + 2 + 1)), if_neg ht]
  have eB : ∀ t, actProg (copyRange 1 σ n) (actProg (copyRange 0 (σ + n + 2) 1) R) t
      = if σ ≤ t ∧ t < σ + n then R (t - σ + 1) else
          actProg (copyRange 0 (σ + n + 2) 1) R t := by
    intro t
    rw [actProg_copyRange (a := 1) (b := σ) n (Or.inl (by omega)) _ t]
    by_cases ht : σ ≤ t ∧ t < σ + n
    · rw [if_pos ht, if_pos ht, eA (1 + (t - σ)), if_neg (by omega : ¬ 1 + (t - σ) = σ + n + 2)]
      congr 1
      omega
    · rw [if_neg ht, if_neg ht]
  have eC : ∀ t, actProg (copyRange σ 0 n)
        (actProg (copyRange 1 σ n) (actProg (copyRange 0 (σ + n + 2) 1) R)) t
      = if t < n then R (t + 1)
        else actProg (copyRange 1 σ n) (actProg (copyRange 0 (σ + n + 2) 1) R) t := by
    intro t
    rw [actProg_copyRange (a := σ) (b := 0) n (Or.inr (Or.inl (by omega))) _ t]
    by_cases ht : t < n
    · rw [if_pos (by omega : 0 ≤ t ∧ t < 0 + n), if_pos ht, eB (σ + (t - 0)),
        if_pos (by omega : σ ≤ σ + (t - 0) ∧ σ + (t - 0) < σ + n)]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ (0 ≤ t ∧ t < 0 + n)), if_neg ht]
  rw [precPre, actProg_seq (jumpFree_seq (jumpFree_copyRange _ _ _)
      (jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_zeroRange _ _))),
    actProg_seq (jumpFree_seq (jumpFree_copyRange _ _ _) (jumpFree_zeroRange _ _)),
    actProg_seq (jumpFree_zeroRange _ _), actProg_zeroRange n (σ - n) _ j]
  by_cases h1 : n ≤ j ∧ j < n + (σ - n)
  · rw [if_pos h1, if_neg (by omega : ¬ j < n), if_pos (by omega : j < σ)]
  rw [if_neg h1, eC j]
  by_cases h2 : j < n
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2, if_neg (by omega : ¬ j < σ), eB j]
  by_cases h3 : j < σ + n
  · rw [if_pos (by omega : σ ≤ j ∧ j < σ + n), if_pos h3]
  rw [if_neg (by omega : ¬ (σ ≤ j ∧ j < σ + n)), if_neg h3, eA j]

theorem actProg_precPost {σ n : ℕ} (hσ : n + 2 ≤ σ) (S : Registers) (j : ℕ) :
    actProg (precPost σ n) S j =
      if j < σ then 0
      else if j = σ + n then 0
      else if j = σ + n + 1 then S n
      else S j := by
  have eA : ∀ t, actProg (copyRange n (σ + n + 1) 1) S t
      = if t = σ + n + 1 then S n else S t := by
    intro t
    rw [actProg_copyRange (a := n) (b := σ + n + 1) 1 (Or.inl (by omega)) S t]
    by_cases ht : t = σ + n + 1
    · rw [if_pos (by omega : σ + n + 1 ≤ t ∧ t < σ + n + 1 + 1), if_pos ht]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ (σ + n + 1 ≤ t ∧ t < σ + n + 1 + 1)), if_neg ht]
  rw [precPost, actProg_seq (jumpFree_seq (jumpFree_zeroRange _ _) (jumpFree_zeroRange _ _)),
    actProg_seq (jumpFree_zeroRange _ _), actProg_zeroRange 0 σ _ j]
  by_cases h1 : 0 ≤ j ∧ j < 0 + σ
  · rw [if_pos h1, if_pos (by omega : j < σ)]
  rw [if_neg h1, if_neg (by omega : ¬ j < σ), actProg_zeroRange (σ + n) 1 _ j]
  by_cases h2 : σ + n ≤ j ∧ j < σ + n + 1
  · rw [if_pos h2, if_pos (by omega : j = σ + n)]
  rw [if_neg h2, if_neg (by omega : ¬ j = σ + n), eA j]

theorem actProg_precPreBody {σ n : ℕ} (hσ : n + 2 ≤ σ) (T : Registers) (j : ℕ) :
    actProg (precPreBody σ n) T j =
      if j = 0 then T (σ + n)
      else if j = 1 then T (σ + n + 1)
      else if j < n + 2 then T (σ + (j - 2))
      else T j := by
  have eA : ∀ t, actProg (copyRange (σ + n) 0 1) T t = if t = 0 then T (σ + n) else T t := by
    intro t
    rw [actProg_copyRange (a := σ + n) (b := 0) 1 (Or.inr (Or.inl (by omega))) T t]
    by_cases ht : t = 0
    · rw [if_pos (by omega : 0 ≤ t ∧ t < 0 + 1), if_pos ht]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ (0 ≤ t ∧ t < 0 + 1)), if_neg ht]
  have eB : ∀ t, actProg (copyRange (σ + n + 1) 1 1) (actProg (copyRange (σ + n) 0 1) T) t
      = if t = 1 then T (σ + n + 1) else actProg (copyRange (σ + n) 0 1) T t := by
    intro t
    rw [actProg_copyRange (a := σ + n + 1) (b := 1) 1 (Or.inr (Or.inl (by omega))) _ t]
    by_cases ht : t = 1
    · rw [if_pos (by omega : 1 ≤ t ∧ t < 1 + 1), if_pos ht]
      rw [show σ + n + 1 + (t - 1) = σ + n + 1 by omega, eA (σ + n + 1),
        if_neg (by omega : ¬ σ + n + 1 = 0)]
    · rw [if_neg (by omega : ¬ (1 ≤ t ∧ t < 1 + 1)), if_neg ht]
  rw [precPreBody, actProg_seq (jumpFree_seq (jumpFree_copyRange _ _ _)
      (jumpFree_copyRange _ _ _)),
    actProg_seq (jumpFree_copyRange _ _ _),
    actProg_copyRange (a := σ) (b := 2) n (Or.inr (Or.inl (by omega))) _ j]
  by_cases h1 : 2 ≤ j ∧ j < 2 + n
  · rw [if_pos h1, if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ j = 1),
      if_pos (by omega : j < n + 2), eB (σ + (j - 2)), if_neg (by omega : ¬ σ + (j - 2) = 1),
      eA (σ + (j - 2)), if_neg (by omega : ¬ σ + (j - 2) = 0)]
  rw [if_neg h1, eB j]
  by_cases h2 : j = 1
  · rw [if_pos h2, if_neg (by omega : ¬ j = 0), if_pos h2]
  rw [if_neg h2, eA j]
  by_cases h3 : j = 0
  · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3, if_neg h2, if_neg (by omega : ¬ j < n + 2)]

theorem actProg_precPostBody {σ n : ℕ} (hσ : n + 2 ≤ σ) (U : Registers) (j : ℕ) :
    actProg (precPostBody σ n) U j =
      if j < σ then 0
      else if j = σ + n then U (σ + n) + 1
      else if j = σ + n + 1 then U (n + 2)
      else U j := by
  have eA : ∀ t, actProg (copyRange (n + 2) (σ + n + 1) 1) U t
      = if t = σ + n + 1 then U (n + 2) else U t := by
    intro t
    rw [actProg_copyRange (a := n + 2) (b := σ + n + 1) 1 (Or.inl (by omega)) U t]
    by_cases ht : t = σ + n + 1
    · rw [if_pos (by omega : σ + n + 1 ≤ t ∧ t < σ + n + 1 + 1), if_pos ht]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ (σ + n + 1 ≤ t ∧ t < σ + n + 1 + 1)), if_neg ht]
  have eB : ∀ t, actProg [Instr.succ (σ + n)] (actProg (copyRange (n + 2) (σ + n + 1) 1) U) t
      = if t = σ + n then U (σ + n) + 1
        else actProg (copyRange (n + 2) (σ + n + 1) 1) U t := by
    intro t
    show write (actProg (copyRange (n + 2) (σ + n + 1) 1) U) (σ + n)
        (actProg (copyRange (n + 2) (σ + n + 1) 1) U (σ + n) + 1) t = _
    by_cases ht : t = σ + n
    · rw [ht, write_self, if_pos rfl, eA (σ + n), if_neg (by omega : ¬ σ + n = σ + n + 1)]
    · rw [write_ne _ ht, if_neg ht]
  rw [precPostBody, actProg_seq (jumpFree_seq
      (by intro i hi; rw [List.mem_singleton.mp hi]; trivial) (jumpFree_zeroRange _ _)),
    actProg_seq (jumpFree_zeroRange _ _), actProg_zeroRange 0 σ _ j]
  by_cases h1 : 0 ≤ j ∧ j < 0 + σ
  · rw [if_pos h1, if_pos (by omega : j < σ)]
  rw [if_neg h1, if_neg (by omega : ¬ j < σ), eB j]
  by_cases h2 : j = σ + n
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2, eA j]

theorem actProg_precFinal {σ n : ℕ} (hσ : n + 2 ≤ σ) (V : Registers) (j : ℕ) :
    actProg (precFinal σ n) V j = if j = n + 1 then V (σ + n + 1) else V j := by
  rw [precFinal, actProg_copyRange (a := σ + n + 1) (b := n + 1) 1
    (Or.inr (Or.inl (by omega))) V j]
  by_cases h : j = n + 1
  · rw [if_pos (by omega : n + 1 ≤ j ∧ j < n + 1 + 1), if_pos h]
    congr 1
    omega
  · rw [if_neg (by omega : ¬ (n + 1 ≤ j ∧ j < n + 1 + 1)), if_neg h]

/-! ## The composite gadgets, as register-file transitions

Each of the three composites — prologue, loop body, epilogue — is a `seq` of a
branch-free shuffle, a callee block, and another branch-free shuffle.  The
callee is a black box: all we know about it is the `BlockTrans` its `Compiled`
hypothesis hands us, plus the fact that it cannot touch a register at or above
its own bound.  That last point is what `blockTrans_frame` supplies, and it is
the reason the private banks live at `σ` and above. -/

/-- **Prologue.**  Starting from an entry file that holds the recursion bound
`x` in register `0` and the tail arguments `w` in registers `1 … n`, the
prologue saves both into the private banks, calls `F` on the tail, and lands on
the level-`0` loop boundary: counter `0`, accumulator `f w`. -/
theorem blockTrans_precInit {σ n : ℕ} (hσ : n + 2 ≤ σ) {F : Program} {ρf : ℕ}
    (hρf : ρf ≤ σ) (hFm : MentionsLT ρf F)
    {w : ℕ → ℕ} {x fv : ℕ} {R : Registers}
    (hR0 : R 0 = x) (hRw : ∀ i, i < n → R (i + 1) = w i)
    (hF : ∀ T : Registers, (∀ i, i < n → T i = w i) → (∀ j, n ≤ j → j < ρf → T j = 0) →
      ∃ S, BlockTrans F T S ∧ S n = fv) :
    BlockTrans (precInit σ n F) R (precMid σ n w x 0 fv R) := by
  set T := actProg (precPre σ n) R with hTdef
  have hPre : BlockTrans (precPre σ n) R T :=
    blockTrans_of_jumpFree (jumpFree_precPre σ n) R
  have hT0 : ∀ i, i < n → T i = w i := by
    intro i hi
    rw [hTdef, actProg_precPre hσ, if_pos hi]
    exact hRw i hi
  have hT1 : ∀ j, n ≤ j → j < ρf → T j = 0 := by
    intro j h1 h2
    rw [hTdef, actProg_precPre hσ, if_neg (by omega : ¬ j < n), if_pos (by omega : j < σ)]
  obtain ⟨S, hS, hSn⟩ := hF T hT0 hT1
  have hframe : ∀ j, σ ≤ j → S j = T j := fun j hj =>
    blockTrans_frame hFm hS (by omega)
  have hPost : BlockTrans (precPost σ n) S (actProg (precPost σ n) S) :=
    blockTrans_of_jumpFree (jumpFree_precPost σ n) S
  have key : actProg (precPost σ n) S = precMid σ n w x 0 fv R := by
    refine precMid_eq ?_ ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [actProg_precPost hσ, if_pos hj]
    · intro j h1 h2
      rw [actProg_precPost hσ, if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j = σ + n), if_neg (by omega : ¬ j = σ + n + 1),
        hframe j h1, hTdef, actProg_precPre hσ, if_neg (by omega : ¬ j < n),
        if_neg (by omega : ¬ j < σ), if_pos h2]
      exact hRw (j - σ) (by omega)
    · rw [actProg_precPost hσ, if_neg (by omega : ¬ σ + n < σ), if_pos rfl]
    · rw [actProg_precPost hσ, if_neg (by omega : ¬ σ + n + 1 < σ),
        if_neg (by omega : ¬ σ + n + 1 = σ + n), if_pos rfl]
      exact hSn
    · rw [actProg_precPost hσ, if_neg (by omega : ¬ σ + n + 2 < σ),
        if_neg (by omega : ¬ σ + n + 2 = σ + n), if_neg (by omega : ¬ σ + n + 2 = σ + n + 1),
        hframe _ (by omega), hTdef, actProg_precPre hσ,
        if_neg (by omega : ¬ σ + n + 2 < n), if_neg (by omega : ¬ σ + n + 2 < σ),
        if_neg (by omega : ¬ σ + n + 2 < σ + n), if_pos rfl]
      exact hR0
    · intro j hj
      rw [actProg_precPost hσ, if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j = σ + n), if_neg (by omega : ¬ j = σ + n + 1),
        hframe j (by omega), hTdef, actProg_precPre hσ, if_neg (by omega : ¬ j < n),
        if_neg (by omega : ¬ j < σ), if_neg (by omega : ¬ j < σ + n),
        if_neg (by omega : ¬ j = σ + n + 2)]
  rw [precInit, ← key]
  exact blockTrans_seq hPre (blockTrans_seq hS hPost)

/-- **Loop body.**  One turn of the loop: unpack `(y, a, w)` into registers
`0`, `1`, `2 … n+1`, call `G`, then push `G`'s answer into the accumulator and
bump the counter.  Level `y` goes to level `y + 1`. -/
theorem blockTrans_precBody {σ n : ℕ} (hσ : n + 2 ≤ σ) {G : Program} {ρg : ℕ}
    (hρg : ρg ≤ σ) (hGm : MentionsLT ρg G)
    {w : ℕ → ℕ} {x y a gv : ℕ} {R : Registers}
    (hG : ∀ T : Registers, T 0 = y → T 1 = a → (∀ i, i < n → T (i + 2) = w i) →
      (∀ j, n + 2 ≤ j → j < ρg → T j = 0) →
      ∃ S, BlockTrans G T S ∧ S (n + 2) = gv) :
    BlockTrans (precBody σ n G) (precMid σ n w x y a R) (precMid σ n w x (y + 1) gv R) := by
  set M := precMid σ n w x y a R with hMdef
  set T := actProg (precPreBody σ n) M with hTdef
  have hPre : BlockTrans (precPreBody σ n) M T :=
    blockTrans_of_jumpFree (jumpFree_precPreBody σ n) M
  have hT0 : T 0 = y := by
    rw [hTdef, actProg_precPreBody hσ, if_pos rfl, hMdef, precMid_counter]
  have hT1 : T 1 = a := by
    rw [hTdef, actProg_precPreBody hσ, if_neg (by omega : ¬ (1 : ℕ) = 0), if_pos rfl,
      hMdef, precMid_acc]
  have hT2 : ∀ i, i < n → T (i + 2) = w i := by
    intro i hi
    rw [hTdef, actProg_precPreBody hσ, if_neg (by omega : ¬ i + 2 = 0),
      if_neg (by omega : ¬ i + 2 = 1), if_pos (by omega : i + 2 < n + 2), hMdef,
      precMid_saved (by omega) (by omega)]
    congr 1
    omega
  have hT3 : ∀ j, n + 2 ≤ j → j < ρg → T j = 0 := by
    intro j h1 h2
    rw [hTdef, actProg_precPreBody hσ, if_neg (by omega : ¬ j = 0),
      if_neg (by omega : ¬ j = 1), if_neg (by omega : ¬ j < n + 2), hMdef,
      precMid_work (by omega)]
  obtain ⟨S, hS, hSg⟩ := hG T hT0 hT1 hT2 hT3
  have hframe : ∀ j, σ ≤ j → S j = T j := fun j hj =>
    blockTrans_frame hGm hS (by omega)
  have hTframe : ∀ j, σ ≤ j → T j = M j := by
    intro j hj
    rw [hTdef, actProg_precPreBody hσ, if_neg (by omega : ¬ j = 0),
      if_neg (by omega : ¬ j = 1), if_neg (by omega : ¬ j < n + 2)]
  have hPost : BlockTrans (precPostBody σ n) S (actProg (precPostBody σ n) S) :=
    blockTrans_of_jumpFree (jumpFree_precPostBody σ n) S
  have key : actProg (precPostBody σ n) S = precMid σ n w x (y + 1) gv R := by
    refine precMid_eq ?_ ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [actProg_precPostBody hσ, if_pos hj]
    · intro j h1 h2
      rw [actProg_precPostBody hσ, if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j = σ + n), if_neg (by omega : ¬ j = σ + n + 1),
        hframe j h1, hTframe j h1, hMdef, precMid_saved h1 h2]
    · rw [actProg_precPostBody hσ, if_neg (by omega : ¬ σ + n < σ), if_pos rfl,
        hframe _ (by omega), hTframe _ (by omega), hMdef, precMid_counter]
    · rw [actProg_precPostBody hσ, if_neg (by omega : ¬ σ + n + 1 < σ),
        if_neg (by omega : ¬ σ + n + 1 = σ + n), if_pos rfl]
      exact hSg
    · rw [actProg_precPostBody hσ, if_neg (by omega : ¬ σ + n + 2 < σ),
        if_neg (by omega : ¬ σ + n + 2 = σ + n), if_neg (by omega : ¬ σ + n + 2 = σ + n + 1),
        hframe _ (by omega), hTframe _ (by omega), hMdef, precMid_bound]
    · intro j hj
      rw [actProg_precPostBody hσ, if_neg (by omega : ¬ j < σ),
        if_neg (by omega : ¬ j = σ + n), if_neg (by omega : ¬ j = σ + n + 1),
        hframe j (by omega), hTframe j (by omega), hMdef, precMid_frame hj]
  rw [precBody, ← key]
  exact blockTrans_seq hPre (blockTrans_seq hS hPost)

/-! ## The counted loop

`precLoop σ n B` wraps a body `B` in a head test and an unconditional back
jump.  Its shape is exactly `P ++ shiftProg P.length B ++ S` with `P` and `S`
one instruction each, which is what `reaches_embed` consumes, so the body's own
run transports into the loop without any bespoke reasoning about `B`. -/

/-- One turn of the loop, as a run from the head of the loop back to the head
of the loop: the test fails, the body runs, the back jump fires. -/
theorem reaches_precLoop_iter {σ n : ℕ} {B : Program} {T T' : Registers}
    (hne : T (σ + n) ≠ T (σ + n + 2)) (hB : BlockTrans B T T') :
    Reaches (precLoop σ n B) ⟨0, T⟩ ⟨0, T'⟩ := by
  have hf : fetch (precLoop σ n B) 0
      = some (Instr.jumpEq (σ + n) (σ + n + 2) (B.length + 2)) := rfl
  have h1 : StepRel (precLoop σ n B) ⟨0, T⟩ ⟨1, T⟩ := by
    have h := stepRel_of_fetch (R := T) hf
    simpa [execInstr, hne] using h
  have hmid : Reaches (precLoop σ n B) ⟨1, T⟩ ⟨B.length + 1, T'⟩ :=
    reaches_embed (B := B) [Instr.jumpEq (σ + n) (σ + n + 2) (B.length + 2)]
      [Instr.jumpEq 0 0 0] hB
  have hf2 : fetch (precLoop σ n B) (B.length + 1) = some (Instr.jumpEq 0 0 0) := by
    have h := fetch_append_add
      ([Instr.jumpEq (σ + n) (σ + n + 2) (B.length + 2)] ++ shiftProg 1 B)
      [Instr.jumpEq 0 0 0] 0
    have hidx : ([Instr.jumpEq (σ + n) (σ + n + 2) (B.length + 2)] ++ shiftProg 1 B).length + 0
        = B.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, shiftProg_length]
      omega
    rw [hidx] at h
    exact h
  have h3 : StepRel (precLoop σ n B) ⟨B.length + 1, T'⟩ ⟨0, T'⟩ := by
    have h := stepRel_of_fetch (R := T') hf2
    simpa [execInstr] using h
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.tail hmid h3)

/-- When the counter has caught up with the bound the head test jumps clear of
the loop, so the loop is a `BlockTrans` that changes nothing. -/
theorem blockTrans_precLoop_exit {σ n : ℕ} {B : Program} {T : Registers}
    (heq : T (σ + n) = T (σ + n + 2)) : BlockTrans (precLoop σ n B) T T := by
  have hf : fetch (precLoop σ n B) 0
      = some (Instr.jumpEq (σ + n) (σ + n + 2) (B.length + 2)) := rfl
  have h : StepRel (precLoop σ n B) ⟨0, T⟩ ⟨B.length + 2, T⟩ := by
    have h := stepRel_of_fetch (R := T) hf
    simpa [execInstr, heq] using h
  rw [BlockTrans, precLoop_length]
  exact Relation.ReflTransGen.single h

/-- The loop drives level `y` all the way to level `x`, provided the body
advances one level at a time.  The induction is on the *remaining* number of
turns, so the statement stays first-order in `x`. -/
theorem blockTrans_precLoop {σ n : ℕ} {B : Program} {w : ℕ → ℕ} {x : ℕ} {R : Registers}
    {r : ℕ → ℕ}
    (hstep : ∀ y : ℕ, BlockTrans B (precMid σ n w x y (r y) R)
      (precMid σ n w x (y + 1) (r (y + 1)) R)) :
    ∀ (k y : ℕ), y + k = x →
      BlockTrans (precLoop σ n B) (precMid σ n w x y (r y) R)
        (precMid σ n w x x (r x) R) := by
  intro k
  induction k with
  | zero =>
    intro y hy
    have hyx : y = x := by omega
    subst hyx
    exact blockTrans_precLoop_exit (by rw [precMid_counter, precMid_bound])
  | succ k ih =>
    intro y hy
    have hne : precMid σ n w x y (r y) R (σ + n) ≠ precMid σ n w x y (r y) R (σ + n + 2) := by
      rw [precMid_counter, precMid_bound]
      omega
    exact Relation.ReflTransGen.trans (reaches_precLoop_iter hne (hstep y))
      (ih (y + 1) (by omega))

/-! ## Assembling the `prec` case -/

/-- The loop body's call convention, in `List.Vector` vocabulary: registers
`0`, `1`, `2 … n+1` holding `y`, `a` and the tail is exactly the entry
convention for the vector `y ::ᵥ a ::ᵥ t`. -/
theorem callConv_cons₂ {n : ℕ} {t : List.Vector ℕ n} {w : ℕ → ℕ}
    (hw : ∀ i : Fin n, w i.val = t.get i) {y a : ℕ} {T : Registers}
    (h0 : T 0 = y) (h1 : T 1 = a) (h2 : ∀ i, i < n → T (i + 2) = w i) :
    ∀ i : Fin (n + 2), T i.val = (y ::ᵥ a ::ᵥ t).get i := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.val_zero, List.Vector.get_cons_zero]
    exact h0
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_succ, Fin.val_zero, List.Vector.get_cons_succ,
        List.Vector.get_cons_zero]
      exact h1
    · intro k
      have hk : T (k.val + 2) = w k.val := h2 k.val k.isLt
      simp only [Fin.val_succ, List.Vector.get_cons_succ]
      rw [show k.val + 1 + 1 = k.val + 2 from rfl, hk, hw k]

/-- **The `prec` case.**  Given compiled blocks for the base function `f` and
the step function `g`, `precProg` is a compiled block for the primitive
recursion Mathlib's `Nat.Primrec'.prec` constructor names.

The private bank sits above `σ = max ρf ρg`, so neither callee can reach it;
the working area `0 … σ-1` is wiped at every loop boundary, so each callee is
entered on a file that meets its own zero-scratch precondition.  Because both
callees are total, the divergence half of `Compiled` is vacuous — that is what
`compiled_of_total` discharges, and it is why no reverse analysis of the loop
is needed here (unlike `rfind`). -/
theorem compiled_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : Compiled n fun v => Part.some (f v))
    (hg : Compiled (n + 2) fun v => Part.some (g v)) :
    Compiled (n + 1) fun v : List.Vector ℕ (n + 1) =>
      Part.some (v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) := by
  obtain ⟨F, ρf, hnf, hFt, hFm, hFspec⟩ := exists_block_total hf
  obtain ⟨G, ρg, hng, hGt, hGm, hGspec⟩ := exists_block_total hg
  have hρf : ρf ≤ max ρf ρg := le_max_left _ _
  have hρg : ρg ≤ max ρf ρg := le_max_right _ _
  have hσ : n + 2 ≤ max ρf ρg := by omega
  refine compiled_of_total (precProg (max ρf ρg) n F G) (max ρf ρg + n + 3) (by omega)
    (targetsLE_precProg hFt hGt)
    (mentionsLT_precProg hσ (by omega) (hFm.mono (by omega)) (hGm.mono (by omega))) ?_
  intro v R hR1 _hR2
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, ∀ i (h : i < n), w i = v.tail.get ⟨i, h⟩ :=
    ⟨fun i => if h : i < n then v.tail.get ⟨i, h⟩ else 0, fun _ h => dif_pos h⟩
  obtain ⟨r, hr0, hrs, hrv⟩ :
      ∃ r : ℕ → ℕ, r 0 = f v.tail ∧ (∀ y, r (y + 1) = g (y ::ᵥ r y ::ᵥ v.tail)) ∧
        r v.head = v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) :=
    ⟨fun k => k.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail), rfl, fun _ => rfl, rfl⟩
  have hR0 : R 0 = v.head := by
    have h := hR1 0
    rw [List.Vector.get_zero] at h
    simpa using h
  have hRw : ∀ i, i < n → R (i + 1) = w i := by
    intro i hi
    have h := hR1 (Fin.succ ⟨i, hi⟩)
    rw [hw i hi, List.Vector.get_tail_succ]
    exact h
  have hInit : BlockTrans (precInit (max ρf ρg) n F) R
      (precMid (max ρf ρg) n w v.head 0 (r 0) R) := by
    refine blockTrans_precInit hσ hρf hFm hR0 hRw ?_
    intro T h1 h2
    have hconv : ∀ i : Fin n, T i.val = v.tail.get i := by
      intro i
      rw [h1 i.val i.isLt]
      exact hw i.val i.isLt
    obtain ⟨S, hS, hSn⟩ := hFspec v.tail T hconv h2
    exact ⟨S, hS, hSn.trans hr0.symm⟩
  have hBody : ∀ y : ℕ, BlockTrans (precBody (max ρf ρg) n G)
      (precMid (max ρf ρg) n w v.head y (r y) R)
      (precMid (max ρf ρg) n w v.head (y + 1) (r (y + 1)) R) := by
    intro y
    refine blockTrans_precBody hσ hρg hGm ?_
    intro T h0 h1 h2 h3
    obtain ⟨S, hS, hSn⟩ := hGspec (y ::ᵥ r y ::ᵥ v.tail) T
      (callConv_cons₂ (fun i => hw i.val i.isLt) h0 h1 h2) h3
    exact ⟨S, hS, hSn.trans (hrs y).symm⟩
  have hLoop := blockTrans_precLoop hBody v.head 0 (by omega)
  refine ⟨actProg (precFinal (max ρf ρg) n)
      (precMid (max ρf ρg) n w v.head v.head (r v.head) R), ?_, ?_⟩
  · rw [precProg]
    exact blockTrans_seq hInit
      (blockTrans_seq hLoop (blockTrans_of_jumpFree (jumpFree_precFinal _ _) _))
  · rw [actProg_precFinal hσ, if_pos rfl, precMid_acc]
    exact hrv

end ComputabilityEquivalence.Register
