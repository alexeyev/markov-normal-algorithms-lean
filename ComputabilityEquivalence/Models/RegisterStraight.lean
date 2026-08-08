import ComputabilityEquivalence.Models.RegisterBlocks

/-!
# Straight-line register code and the register-shuffling gadgets

Third layer of the compilation direction of the register spoke (design overview:
`docs/ARCHITECTURE.md`).  The `comp`, `prec` and `rfind` cases of
the `Nat.Partrec'` induction all need to marshal register banks: save the inputs
somewhere the callee cannot touch, restore them, clear the callee's scratch
area, collect results.  Every one of those gadgets is *branch-free* code, so
rather than proving a bespoke `Reaches` lemma per gadget this file develops the
theory once:

* `JumpFree p` — no `jumpEq` anywhere in `p`;
* `Instr.act` / `actProg` — the register transformation of branch-free code,
  a plain left-to-right fold;
* `reaches_of_jumpFree` — **straight-line execution**: branch-free code runs
  from its entry `⟨0, R⟩` to its canonical exit `⟨p.length, actProg p R⟩`, so
  it plugs straight into `reaches_seq`, which carries no side conditions at
  all.  `targetsLE_of_jumpFree` then supplies, for free, the well-formedness
  hypothesis that the *reverse* direction (`Models/RegisterSplit.lean`) does
  need.
* Relocation is the identity on branch-free code (`shiftProg_of_jumpFree`),
  so `seq A B = A ++ B` whenever `B` is branch-free (`seq_of_jumpFree_right`)
  and `actProg` composes over `seq` (`actProg_seq`).

On top of that, two contiguous-bank gadgets and their exact register
transformations:

* `copyRange a b len` — copy the `len`-register bank at `a` onto the bank at
  `b`.  As the name says this is a *copy*: the instruction set's `copy` is
  non-destructive and the source bank is left intact, so a caller that wants
  the source freed must follow up with `zeroRange`.  When the two banks are
  disjoint or identical (`actProg_copyRange`) the gadget behaves as a
  *parallel* assignment even though it executes sequentially; for partially
  overlapping banks it does not, and the hypothesis is genuinely needed.
* `zeroRange a len` — clear the `len`-register bank at `a` (`actProg_zeroRange`).

Both are branch-free, so `TargetsLE` is free and only the `MentionsLT` bound
has to be tracked.
-/

namespace ComputabilityEquivalence.Register

/-! ## Branch-free programs -/

/-- An instruction that does not branch. -/
def Instr.JumpFree : Instr → Prop
  | .jumpEq _ _ _ => False
  | _ => True

/-- A program with no branches: control falls through instruction by
instruction and leaves through the canonical exit after exactly `p.length`
steps. -/
def JumpFree (p : Program) : Prop := ∀ i ∈ p, i.JumpFree

theorem jumpFree_nil : JumpFree [] := by
  intro i hi
  exact absurd hi (List.not_mem_nil)

theorem jumpFree_cons {i : Instr} {p : Program} (hi : i.JumpFree)
    (hp : JumpFree p) : JumpFree (i :: p) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hi
  · exact hp j hj

theorem jumpFree_append {p q : Program} (hp : JumpFree p) (hq : JumpFree q) :
    JumpFree (p ++ q) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact hp i hi
  · exact hq i hi

/-- Branch-free code satisfies every target discipline vacuously. -/
theorem targetsLE_of_jumpFree {b : ℕ} {p : Program} (h : JumpFree p) :
    TargetsLE b p := by
  intro i hi
  have hj := h i hi
  cases i with
  | zero r => trivial
  | succ r => trivial
  | copy src dst => trivial
  | jumpEq r s t => exact hj.elim

/-! ## The register action of branch-free code -/

/-- The effect of a non-branching instruction on the register file. -/
def Instr.act : Instr → Registers → Registers
  | .zero r, R => write R r 0
  | .succ r, R => write R r (R r + 1)
  | .copy src dst, R => write R dst (R src)
  | .jumpEq _ _ _, R => R

/-- The cumulative effect of branch-free code, executed left to right. -/
def actProg : Program → Registers → Registers
  | [], R => R
  | i :: is, R => actProg is (i.act R)

@[simp] theorem actProg_nil (R : Registers) : actProg [] R = R := rfl

@[simp] theorem actProg_cons (i : Instr) (is : Program) (R : Registers) :
    actProg (i :: is) R = actProg is (i.act R) := rfl

theorem actProg_append : ∀ (p q : Program) (R : Registers),
    actProg (p ++ q) R = actProg q (actProg p R)
  | [], _, _ => rfl
  | i :: is, q, R => by
    show actProg (is ++ q) (i.act R) = actProg q (actProg is (i.act R))
    exact actProg_append is q (i.act R)

/-- A non-branching instruction advances the program counter by one and
transforms the registers by `Instr.act`. -/
theorem execInstr_of_jumpFree {i : Instr} (h : i.JumpFree) (c : Config) :
    execInstr i c = ⟨c.pc + 1, i.act c.regs⟩ := by
  cases i with
  | zero r => rfl
  | succ r => rfl
  | copy src dst => rfl
  | jumpEq r s t => exact h.elim

/-- Relocation is the identity on branch-free code. -/
theorem shiftProg_of_jumpFree (d : ℕ) : ∀ {p : Program}, JumpFree p →
    shiftProg d p = p
  | [], _ => rfl
  | i :: is, h => by
    have hi : i.JumpFree := h i (by simp)
    have his : JumpFree is := fun j hj => h j (List.mem_cons_of_mem _ hj)
    show Instr.shift d i :: shiftProg d is = i :: is
    rw [shiftProg_of_jumpFree d his]
    congr 1
    cases i with
    | zero r => rfl
    | succ r => rfl
    | copy src dst => rfl
    | jumpEq r s t => exact hi.elim

/-- **Straight-line execution.**  Branch-free code runs from its entry to its
canonical exit, transforming the register file by `actProg`.  Together with
`targetsLE_of_jumpFree` this makes every gadget below immediately usable in
`reaches_seq`. -/
theorem reaches_of_jumpFree : ∀ {p : Program}, JumpFree p → ∀ R : Registers,
    Reaches p ⟨0, R⟩ ⟨p.length, actProg p R⟩
  | [], _, _ => Relation.ReflTransGen.refl
  | i :: is, h, R => by
    have hi : i.JumpFree := h i (by simp)
    have his : JumpFree is := fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hstep : StepRel [i] ⟨0, R⟩ ⟨1, i.act R⟩ := by
      have h0 := stepRel_of_fetch (p := [i]) (pc := 0) (i := i) (R := R) rfl
      rwa [execInstr_of_jumpFree hi] at h0
    have hA : Reaches [i] ⟨0, R⟩ ⟨(1 : ℕ), i.act R⟩ :=
      Relation.ReflTransGen.single hstep
    have hB := reaches_of_jumpFree his (i.act R)
    have hseq := reaches_seq hA hB
    have hprog : seq [i] is = i :: is := by
      show [i] ++ shiftProg (List.length [i]) is = i :: is
      rw [show List.length [i] = 1 from rfl, shiftProg_of_jumpFree 1 his]
      rfl
    rw [hprog] at hseq
    exact hseq

/-- A configuration at the canonical exit is halted. -/
theorem halted_exit (p : Program) (R : Registers) : Halted p ⟨p.length, R⟩ :=
  halted_iff_length_le.mpr (Nat.le_refl _)

/-! ## Branch-free code under sequencing

Relocation is the identity on branch-free code, so sequencing a branch-free
block on the right is plain list append and `actProg` composes. -/

/-- Sequencing a branch-free block on the right is plain concatenation:
`shiftProg` has nothing to relocate. -/
theorem seq_of_jumpFree_right {A B : Program} (hB : JumpFree B) :
    seq A B = A ++ B := by
  rw [seq, shiftProg_of_jumpFree A.length hB]

theorem jumpFree_seq {A B : Program} (hA : JumpFree A) (hB : JumpFree B) :
    JumpFree (seq A B) := by
  rw [seq_of_jumpFree_right hB]
  exact jumpFree_append hA hB

/-- The register action of a sequential composite whose second block is
branch-free. -/
theorem actProg_seq {A B : Program} (hB : JumpFree B) (R : Registers) :
    actProg (seq A B) R = actProg B (actProg A R) := by
  rw [seq_of_jumpFree_right hB, actProg_append]

/-! ## Contiguous-bank gadgets -/

/-- Copy the `len`-register bank starting at `a` onto the bank starting at
`b`, register by register.  This is a *copy*, not a move: the source bank
still holds its values afterwards (see `actProg_copyRange`). -/
def copyRange (a b len : ℕ) : Program :=
  (List.range len).map (fun k => .copy (a + k) (b + k))

/-- Clear the `len`-register bank starting at `a`. -/
def zeroRange (a len : ℕ) : Program :=
  (List.range len).map (fun k => .zero (a + k))

@[simp] theorem copyRange_length (a b len : ℕ) :
    (copyRange a b len).length = len := by simp [copyRange]

@[simp] theorem zeroRange_length (a len : ℕ) :
    (zeroRange a len).length = len := by simp [zeroRange]

theorem copyRange_succ (a b len : ℕ) :
    copyRange a b (len + 1) = copyRange a b len ++ [Instr.copy (a + len) (b + len)] := by
  simp [copyRange, List.range_succ]

theorem zeroRange_succ (a len : ℕ) :
    zeroRange a (len + 1) = zeroRange a len ++ [Instr.zero (a + len)] := by
  simp [zeroRange, List.range_succ]

theorem jumpFree_copyRange (a b len : ℕ) : JumpFree (copyRange a b len) := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
  trivial

theorem jumpFree_zeroRange (a len : ℕ) : JumpFree (zeroRange a len) := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
  trivial

theorem mentionsLT_copyRange {a b len ρ : ℕ} (ha : a + len ≤ ρ) (hb : b + len ≤ ρ) :
    MentionsLT ρ (copyRange a b len) := by
  intro i hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  have hklt : k < len := List.mem_range.mp hk
  exact ⟨by omega, by omega⟩

theorem mentionsLT_zeroRange {a len ρ : ℕ} (ha : a + len ≤ ρ) :
    MentionsLT ρ (zeroRange a len) := by
  intro i hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  have hklt : k < len := List.mem_range.mp hk
  show a + k < ρ
  omega

/-- **Clearing a bank.**  Registers inside `[a, a + len)` end at zero;
everything else is untouched. -/
theorem actProg_zeroRange (a : ℕ) : ∀ (len : ℕ) (R : Registers) (j : ℕ),
    actProg (zeroRange a len) R j = if a ≤ j ∧ j < a + len then 0 else R j
  | 0, R, j => by simp [zeroRange]
  | len + 1, R, j => by
    rw [zeroRange_succ, actProg_append]
    show write (actProg (zeroRange a len) R) (a + len) 0 j = _
    by_cases h : j = a + len
    · subst h
      rw [write_self]
      have h1 : a ≤ a + len ∧ a + len < a + (len + 1) := by omega
      simp [h1]
    · rw [write_ne _ h, actProg_zeroRange a len R j]
      by_cases h1 : a ≤ j ∧ j < a + len
      · have h2 : a ≤ j ∧ j < a + (len + 1) := by omega
        simp [h1, h2]
      · have h2 : ¬ (a ≤ j ∧ j < a + (len + 1)) := by omega
        simp [h1, h2]

/-- **Copying a bank.**  Although `copyRange` executes sequentially, source and
destination banks that are disjoint or identical make it a *parallel*
assignment: every destination register receives the *entry* value of its
source, and — since the underlying instruction is `Instr.copy` — every source
register keeps its value (take `j` outside `[b, b + len)`).

The hypothesis is not decoration.  For partially overlapping banks the
conclusion is false: `copyRange 0 1 2` is `copy 0 1; copy 1 2`, which leaves
register `2` holding `R 0` rather than the `R 1` a parallel assignment would
give. -/
theorem actProg_copyRange {a b : ℕ} :
    ∀ (len : ℕ), (a + len ≤ b ∨ b + len ≤ a ∨ a = b) →
    ∀ (R : Registers) (j : ℕ),
      actProg (copyRange a b len) R j
        = if b ≤ j ∧ j < b + len then R (a + (j - b)) else R j
  | 0, _, R, j => by simp [copyRange]
  | len + 1, hd, R, j => by
    have hd' : a + len ≤ b ∨ b + len ≤ a ∨ a = b := by omega
    rw [copyRange_succ, actProg_append]
    show write (actProg (copyRange a b len) R) (b + len)
      (actProg (copyRange a b len) R (a + len)) j = _
    have hsrc : actProg (copyRange a b len) R (a + len) = R (a + len) := by
      rw [actProg_copyRange len hd' R (a + len)]
      have h0 : ¬ (b ≤ a + len ∧ a + len < b + len) := by omega
      rw [if_neg h0]
    rw [hsrc]
    by_cases h : j = b + len
    · subst h
      rw [write_self]
      have h1 : b ≤ b + len ∧ b + len < b + (len + 1) := by omega
      simp [h1]
    · rw [write_ne _ h, actProg_copyRange len hd' R j]
      by_cases h1 : b ≤ j ∧ j < b + len
      · have h2 : b ≤ j ∧ j < b + (len + 1) := by omega
        simp [h1, h2]
      · have h2 : ¬ (b ≤ j ∧ j < b + (len + 1)) := by omega
        simp [h1, h2]

end ComputabilityEquivalence.Register
