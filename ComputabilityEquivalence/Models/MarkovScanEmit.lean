import ComputabilityEquivalence.Models.MarkovPrimitives

/-!
# Primitive: marker scan with per-letter block emission

The shared primitive underlying both halves of the I/O-wrapping problem of the
machine-simulation route: a marker `M` scans rightward across a region drawn from a letter set
`T`, and for each letter `a` it passes, it leaves behind a (possibly empty, possibly
multi-letter) block `emit a` instead of `a` itself, then continues.

This generalizes two existing primitives (`Models/MarkovPrimitives.lean`):
`travelProg M T` is `scanEmitProg M T (fun a => [a])` (emit the letter unchanged), and
`eraseProg M T` is `scanEmitProg M T (fun _ => [])` (emit nothing).

Two instantiations are used downstream:

* the **encoder** (turning a unary count into a fixed-shape multi-letter block per
  unit) emits a constant nonempty block per input letter;
* the **decoder** (turning a halted machine tape back into a unary count) emits either one tally
  letter or nothing, per tape letter, depending on a decidable per-letter classification.

The correctness proof is the same induction as `travel_reaches_gen`/`erase_reaches_gen`, merged,
with one extra side condition (`hemit`) ruling out the marker appearing inside an emitted block
(needed to keep "exactly one `M` in the word" invariant across steps).
-/

namespace ComputabilityEquivalence.Markov

variable {α : Type}

/-- Rules moving marker `M` rightward past each letter of `T`, replacing the passed letter `a`
with the block `emit a` and leaving `M` immediately after it. -/
def scanEmitProg (M : α) (T : List α) (emit : α → Word α) : Program α :=
  T.map fun a => ⟨[M, a], emit a ++ [M], false⟩

theorem scanEmit_step [DecidableEq α] {M : α} {T : List α} {emit : α → Word α} {L R : Word α}
    {a : α} (hL : M ∉ L) (hR : M ∉ R) (hMa : M ≠ a) (haT : a ∈ T) :
    step (scanEmitProg M T emit) (L ++ M :: a :: R) = .next (L ++ (emit a ++ M :: R)) := by
  induction T with
  | nil => exact (List.not_mem_nil haT).elim
  | cons b T' ih =>
    have hrest : M ∉ a :: R := by simp [hMa, hR]
    simp only [scanEmitProg, List.map_cons, step]
    by_cases hba : b = a
    · subst hba
      have hrw : rewriteFirst? [M, b] (emit b ++ [M]) (L ++ M :: b :: R)
          = some (L ++ (emit b ++ M :: R)) := by
        rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
        simp [startsWith, List.append_assoc]
      rw [hrw]
      rfl
    · have hrw : rewriteFirst? [M, b] (emit b ++ [M]) (L ++ M :: a :: R) = none := by
        rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
        simp [startsWith, hba]
      rw [hrw]
      exact ih (List.mem_of_ne_of_mem (fun e => hba e.symm) haT)

/-- **Full scan-emit.** The marker walks from the front of `w` to its end, leaving behind the
`emit`-image of `w`. Needs `emit` to never reintroduce `M` (`hemit`), so the "exactly one `M`"
invariant survives each step. -/
theorem scanEmit_reaches_gen [DecidableEq α] {M : α} {T : List α} {emit : α → Word α}
    (hemit : ∀ a ∈ T, M ∉ emit a) :
    ∀ (w L R : Word α), M ∉ L → M ∉ R → M ∉ w → (∀ a ∈ w, a ∈ T) →
      Reaches (scanEmitProg M T emit) (L ++ M :: (w ++ R))
        (L ++ ((w.map emit).flatten ++ M :: R))
  | [], _, _, _, _, _, _ => by simpa using Reaches.refl (p := scanEmitProg M T emit) _
  | a :: w', L, R, hL, hR, hw, hT => by
    have hMa : M ≠ a := fun e => hw (by simp [e])
    have hstep : step (scanEmitProg M T emit) (L ++ M :: a :: (w' ++ R))
        = .next (L ++ (emit a ++ M :: (w' ++ R))) :=
      scanEmit_step hL (by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hw (List.mem_cons_of_mem a hm)
        · exact hR hm) hMa (hT a (by simp))
    have hrec := scanEmit_reaches_gen hemit w' (L ++ emit a) R
      (by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hL hm
        · exact hemit a (hT a (by simp)) hm)
      hR (fun hm => hw (List.mem_cons_of_mem a hm))
      (fun b hb => hT b (List.mem_cons_of_mem a hb))
    refine Reaches.head ?_ (by simpa [List.append_assoc] using hrec)
    simpa [List.append_assoc] using hstep

/-- Specialised to a scan starting right at the front of the whole word (`L = []`), running until
the marker hits the right edge (`R = []`) — the shape both the encoder and decoder actually use. -/
theorem scanEmit_reaches [DecidableEq α] {M : α} {T : List α} {emit : α → Word α}
    (hemit : ∀ a ∈ T, M ∉ emit a) (w : Word α) (hw : M ∉ w) (hT : ∀ a ∈ w, a ∈ T) :
    Reaches (scanEmitProg M T emit) (M :: w) ((w.map emit).flatten ++ [M]) := by
  simpa using scanEmit_reaches_gen hemit w [] [] (by simp) (by simp) hw hT

end ComputabilityEquivalence.Markov
