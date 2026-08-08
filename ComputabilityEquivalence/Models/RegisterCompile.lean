import ComputabilityEquivalence.Models.RegisterRfind
import ComputabilityEquivalence.RegisterPartrec

/-!
# Assembly: `Nat.Partrec f → RegisterComputes f`

This file closes the register spoke.  It discharges `PartrecToRegisterStatement`
(`ComputabilityEquivalence/RegisterPartrec.lean`), the last open ingredient
`registerSpoke_of_partrecToRegister` needs to package a completed
`PartrecSpoke RegisterComputes`.

## Route

`Nat.Partrec f` unfolds through Mathlib's vector basis (`Partrec.nat_iff`,
`Nat.Partrec'.part_iff₁`) to `@Nat.Partrec' 1 (fun v => f v.head)`.  A
structural induction on `Nat.Partrec'` (`compiled_of_partrec'`) — with a
nested structural induction on `Nat.Primrec'` for the `prim` leaf
(`compiled_prim`) — reduces this to the base cases already built in
`Models/RegisterBlocks.lean`, `Models/RegisterComp.lean`,
`Models/RegisterPrec.lean` and `Models/RegisterRfind.lean`, producing
`Compiled 1 (fun v => f v.head)`.

`Compiled 1 g`'s calling convention lands `g v`'s answer in register `1`
(the first non-input register at arity `1`), not register `0`, which is
where `Register.initial` places the input and `Register.Outputs` reads the
final answer.  `outMove` (`copyRange 1 0 1`) is the one-instruction epilogue
that relocates it, and `registerComputes_of_partrec` assembles
`seq prog outMove` and replays the `Compiled`/`BlockTrans` correctness
through `outputs_iff_reaches` in both directions: the convergent half
composes `hconv`'s witness with `outMove`'s exact transformation
(`blockTrans_outMove_iff`); the divergent half inverts the composite with
`blockTrans_seq_iff`, pins the answer down with `blockTrans_unique`, and
reads it off through the same `outMove` characterisation.

A bridge does the work Mathlib's `Primrec'.comp` constructor doesn't get for
free: its conclusion is stated with the *total* `ofFn`, while `compiled_comp`
(built for `Partrec'.comp`, whose own conclusion it matches verbatim) only
ever delivers the `Part`-valued `mOfFn >>= f`.  `Compiled.of_eq`, the
`@[simp]` lemma `Vector.mOfFn_part_some`, and `Part.bind`'s behaviour on
`Part.some` bridge the two.  `Partrec'.comp` and `Partrec'.rfind` need no
such bridge — their constructor conclusions already match `compiled_comp`'s
and `compiled_rfind`'s stated conclusions verbatim.
-/

namespace ComputabilityEquivalence.Register

/-! ## Rewriting a compiled function along pointwise equality -/

/-- `Compiled n f` only depends on `f` as a function `List.Vector ℕ n →. ℕ`,
so it transports along pointwise equality.  Used to bridge the *total*
`ofFn`-shaped conclusion of `Nat.Primrec'.comp` against `compiled_comp`'s
`Part`-valued `mOfFn`-shaped one. -/
theorem Compiled.of_eq {n : ℕ} {f g : List.Vector ℕ n →. ℕ} (h : Compiled n f)
    (H : ∀ v, f v = g v) : Compiled n g :=
  (funext H : f = g) ▸ h

/-! ## The primitive recursive leaves, assembled -/

/-- **Every primitive recursive function of Mathlib's vector basis is
compiled.**  Structural induction on `Nat.Primrec'`: `zero`/`succ`/`get` are
the three leaves already built in `Models/RegisterBlocks.lean`; `prec` is
`compiled_prec`; `comp` is `compiled_comp` bridged from the `Part`-valued
composite it delivers to `Primrec'.comp`'s *total* `ofFn`-shaped conclusion,
via `Vector.mOfFn_part_some` and `Part.bind`'s behaviour on `Part.some`. -/
theorem compiled_prim {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    Compiled n (fun v => Part.some (f v)) := by
  induction hf with
  | zero => exact compiled_zero
  | succ => exact compiled_succ
  | get i => exact compiled_get _ i
  | comp g _ _ ihf ihg => exact (compiled_comp ihf ihg).of_eq fun v => by simp
  | prec _ _ ihf ihg => exact compiled_prec ihf ihg

/-! ## The full compiler -/

/-- **Every partial recursive function of Mathlib's vector basis is
compiled.**  Structural induction on `Nat.Partrec'`: `prim` is
`compiled_prim`; `comp` and `rfind` are exactly `compiled_comp` and
`compiled_rfind` — Mathlib's constructor conclusions already match theirs
verbatim, so neither case needs a bridge. -/
theorem compiled_of_partrec' {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    (hf : Nat.Partrec' f) : Compiled n f := by
  induction hf with
  | prim hp => exact compiled_prim hp
  | comp g _ _ ihf ihg => exact compiled_comp ihf ihg
  | rfind _ ih => exact compiled_rfind ih

/-! ## The epilogue: relocating the answer to register 0 -/

/-- Move the answer from register `1` — the output register of an arity-`1`
compiled block — to register `0`, where `Register.Outputs`/`Register.initial`
read it. -/
def outMove : Program := copyRange 1 0 1

theorem jumpFree_outMove : JumpFree outMove := jumpFree_copyRange 1 0 1

theorem targetsLE_outMove : TargetsLE outMove.length outMove :=
  targetsLE_of_jumpFree jumpFree_outMove

/-- Exact transformation of `outMove`: register `0` takes register `1`'s
value, every other register is untouched. -/
theorem blockTrans_outMove_iff {R S : Registers} :
    BlockTrans outMove R S ↔ ∀ j, S j = if j = 0 then R 1 else R j := by
  have h := blockTrans_copyRange_iff (a := 1) (b := 0) (len := 1)
    (Or.inr (Or.inl (by omega))) (R := R) (S := S)
  rw [outMove, h]
  refine forall_congr' fun j => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [if_neg (by omega : ¬ ((0:ℕ) ≤ j ∧ j < 0 + 1)), if_neg (by omega : ¬ (j = 0))]

end ComputabilityEquivalence.Register

namespace ComputabilityEquivalence

open Register

/-- **The register spoke's compilation direction.**  Every `Nat.Partrec`
function is computed by some register program under the register-0
convention.

Route: `Partrec.nat_iff` and `Nat.Partrec'.part_iff₁` present `f` as
`@Nat.Partrec' 1 (fun v => f v.head)`; `compiled_of_partrec'` compiles it;
the calling convention (`hv`/`hz`) matches `Register.initial x`'s register
file to the singleton vector `x ::ᵥ List.Vector.nil`; `outMove` relocates
the answer from register `1` to register `0`.  The convergent half composes
the compiled block's witness with `outMove`'s transformation; the divergent
half inverts `seq prog outMove` with `blockTrans_seq_iff`, pins the halted
answer down with `blockTrans_unique` against the witness `hconv` supplies
for `(f x).get hdom`, and reads it off through `outMove` again. -/
theorem registerComputes_of_partrec {f : NatPFun} (hf : Nat.Partrec f) :
    RegisterComputes f := by
  obtain ⟨prog, ρ, hn, ht, hm, hspec⟩ :=
    (compiled_of_partrec' (n := 1) (f := fun v : List.Vector ℕ 1 => f v.head)
      (Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hf))).exists_block'
  have htP : TargetsLE (seq prog outMove).length (seq prog outMove) :=
    targetsLE_seq ht targetsLE_outMove
  refine ⟨seq prog outMove, fun x y => ?_⟩
  have hv : ∀ i : Fin 1, (write zeroRegisters 0 x) (i : ℕ)
      = (x ::ᵥ List.Vector.nil).get i := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  have hz : ∀ j, 1 ≤ j → j < ρ → (write zeroRegisters 0 x) j = 0 := by
    intro j hj _
    rw [write_ne _ (by omega : j ≠ 0)]
    rfl
  obtain ⟨hconv, hdiv⟩ := hspec (x ::ᵥ List.Vector.nil) (write zeroRegisters 0 x) hv hz
  constructor
  · intro hy
    obtain ⟨S, hS, hS1⟩ := hconv y hy
    have hT : BlockTrans outMove S (fun j => if j = 0 then S 1 else S j) :=
      blockTrans_outMove_iff.mpr fun j => rfl
    have hPT : BlockTrans (seq prog outMove) (write zeroRegisters 0 x)
        (fun j => if j = 0 then S 1 else S j) := blockTrans_seq hS hT
    refine outputs_iff_reaches.mpr
      ⟨⟨(seq prog outMove).length, fun j => if j = 0 then S 1 else S j⟩, hPT,
        halted_exit _ _, ?_⟩
    show (if (0:ℕ) = 0 then S 1 else S 0) = y
    rw [if_pos rfl, hS1]
  · intro hout
    obtain ⟨d, hr, hh, hy0⟩ := outputs_iff_reaches.mp hout
    obtain ⟨dpc, dregs⟩ := d
    have hpc : dpc = (seq prog outMove).length :=
      halted_pc_eq htP (Nat.zero_le _) hr hh
    subst hpc
    have hBT : BlockTrans (seq prog outMove) (write zeroRegisters 0 x) dregs := hr
    obtain ⟨S, hS, hSout⟩ := (blockTrans_seq_iff ht targetsLE_outMove).mp hBT
    have hdom : (f x).Dom := hdiv S hS
    obtain ⟨S', hS', hS'1⟩ := hconv ((f x).get hdom) (Part.get_mem hdom)
    have hSS : S = S' := blockTrans_unique hS hS'
    have h0 : dregs 0 = S 1 := by
      have hj := blockTrans_outMove_iff.mp hSout 0
      rwa [if_pos rfl] at hj
    have hy0' : dregs 0 = y := hy0
    have hyz : y = (f x).get hdom := by
      rw [← hy0', h0, hSS, hS'1]
    rw [hyz]
    exact Part.get_mem hdom

/-- **`PartrecToRegisterStatement` is proved**, discharging the last open
ingredient `registerSpoke_of_partrecToRegister` needs. -/
theorem partrecToRegisterStatement : PartrecToRegisterStatement :=
  fun _ hf => registerComputes_of_partrec hf

/-- **The register spoke is complete.**  Both directions of the
equivalence — `register_to_partrec` (`RegisterPartrec.lean`) and
`registerComputes_of_partrec` above — are proved and packaged. -/
theorem registerSpoke : PartrecSpoke RegisterComputes :=
  registerSpoke_of_partrecToRegister partrecToRegisterStatement

end ComputabilityEquivalence
