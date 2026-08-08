import ComputabilityEquivalence.Models.MarkovPosition
import Mathlib.Computability.TuringMachine.Config

/-!
# A total fuel-bounded evaluator for `Turing.ToPartrec.Code`

The Markov compiler handles partiality only once, in an outer unbounded fuel
search.  Its recursive payload is therefore a total function.  `evalb k c v`
executes the `ToPartrec.Code` syntax with depth/iteration budget `k`; every
recursive call uses the predecessor budget.

The central theorem `evalb_adequate` says that existentially quantifying the
fuel recovers Mathlib's partial semantics exactly.
-/

namespace ComputabilityEquivalence.MarkovCompiler

open Turing.ToPartrec

/-- The branch selected by the `Code.fix` semantics after one body result. -/
def fixTag (v : List Nat) : List Nat ⊕ List Nat :=
  if v.headI = 0 then .inl v.tail else .inr v.tail

/-- Total fuel-bounded evaluator for Mathlib's `ToPartrec.Code` basis.

Fuel zero fails uniformly.  At positive fuel all recursive evaluations use the
predecessor fuel; the recursive `fix` call does so as well, making this a plain
structurally recursive total function. -/
def evalb : Nat → Code → List Nat → Option (List Nat)
  | 0, _, _ => none
  | k + 1, .zero', v => some (0 :: v)
  | k + 1, .succ, v => some [v.headI.succ]
  | k + 1, .tail, v => some v.tail
  | k + 1, .cons f fs, v => do
      let n ← evalb k f v
      let ns ← evalb k fs v
      some (n.headI :: ns)
  | k + 1, .comp f g, v => do
      let x ← evalb k g v
      evalb k f x
  | k + 1, .case f g, v =>
      v.headI.rec (evalb k f v.tail) fun y _ => evalb k g (y :: v.tail)
  | k + 1, .fix f, v => do
      let x ← evalb k f v
      if x.headI = 0 then some x.tail else evalb k (.fix f) x.tail

/-! ## Fuel monotonicity -/

/-- One more unit of fuel preserves every successful bounded evaluation. -/
theorem evalb_succ_mono :
    ∀ {k : Nat} {c : Code} {v w : List Nat},
      evalb k c v = some w → evalb (k + 1) c v = some w
  | 0, _, _, _, h => by simp [evalb] at h
  | k + 1, c, v, w, h => by
      cases c with
      | zero' => simpa [evalb] using h
      | succ => simpa [evalb] using h
      | tail => simpa [evalb] using h
      | cons f fs =>
          cases hf : evalb k f v with
          | none => simp [evalb, hf] at h
          | some n =>
              cases hfs : evalb k fs v with
              | none => simp [evalb, hf, hfs] at h
              | some ns =>
                  have hf' : evalb (k + 1) f v = some n := evalb_succ_mono hf
                  have hfs' : evalb (k + 1) fs v = some ns := evalb_succ_mono hfs
                  simpa [evalb, hf, hfs, hf', hfs'] using h
      | comp f g =>
          cases hg : evalb k g v with
          | none => simp [evalb, hg] at h
          | some x =>
              have hg' : evalb (k + 1) g v = some x := evalb_succ_mono hg
              have hf : evalb k f x = some w := by simpa [evalb, hg] using h
              have hf' : evalb (k + 1) f x = some w := evalb_succ_mono hf
              simpa [evalb, hg'] using hf'
      | case f g =>
          cases v with
          | nil =>
              simpa [evalb] using
                (evalb_succ_mono (k := k) (c := f) (v := []) (w := w) h)
          | cons n v =>
              cases n with
              | zero =>
                  simpa [evalb] using
                    (evalb_succ_mono (k := k) (c := f) (v := v) (w := w) h)
              | succ y =>
                  simpa [evalb] using
                    (evalb_succ_mono (k := k) (c := g) (v := y :: v) (w := w) h)
      | fix f =>
          cases hf : evalb k f v with
          | none => simp [evalb, hf] at h
          | some x =>
              have hf' : evalb (k + 1) f v = some x := evalb_succ_mono hf
              by_cases hz : x.headI = 0
              · simpa [evalb, hf, hf', hz] using h
              · have hr : evalb k (.fix f) x.tail = some w := by
                  simpa [evalb, hf, hz] using h
                have hr' : evalb (k + 1) (.fix f) x.tail = some w :=
                  evalb_succ_mono hr
                simpa [evalb, hf', hz] using hr'

/-- Successful bounded evaluation is monotone in the fuel parameter. -/
theorem evalb_mono {k k' : Nat} {c : Code} {v w : List Nat}
    (hkk' : k ≤ k') (h : evalb k c v = some w) : evalb k' c v = some w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  clear hkk'
  induction d with
  | zero => simpa using h
  | succ d ih =>
      have harith : k + (d + 1) = (k + d) + 1 := by omega
      rw [harith]
      exact evalb_succ_mono ih

/-! ## Soundness -/

/-- Every successful bounded evaluation belongs to Mathlib's partial
`Code.eval` semantics. -/
theorem evalb_sound :
    ∀ {k : Nat} {c : Code} {v w : List Nat},
      evalb k c v = some w → w ∈ c.eval v
  | 0, _, _, _, h => by simp [evalb] at h
  | k + 1, c, v, w, h => by
      cases c with
      | zero' => simpa [evalb, Code.zero'_eval, eq_comm] using h
      | succ => simpa [evalb, Code.succ_eval, eq_comm] using h
      | tail => simpa [evalb, Code.tail_eval, eq_comm] using h
      | cons f fs =>
          cases hf : evalb k f v with
          | none => simp [evalb, hf] at h
          | some n =>
              cases hfs : evalb k fs v with
              | none => simp [evalb, hf, hfs] at h
              | some ns =>
                  have hn : n ∈ f.eval v := evalb_sound hf
                  have hns : ns ∈ fs.eval v := evalb_sound hfs
                  have hw : w = n.headI :: ns := by
                    simpa [evalb, hf, hfs] using h.symm
                  simp only [Code.cons_eval]
                  rw [Part.bind_eq_bind, Part.mem_bind_iff]
                  refine ⟨n, hn, ?_⟩
                  rw [Part.bind_eq_bind, Part.mem_bind_iff]
                  refine ⟨ns, hns, ?_⟩
                  simpa [hw] using Part.mem_some (n.headI :: ns)
      | comp f g =>
          cases hg : evalb k g v with
          | none => simp [evalb, hg] at h
          | some x =>
              have hxg : x ∈ g.eval v := evalb_sound hg
              have hxf : w ∈ f.eval x := evalb_sound (by simpa [evalb, hg] using h)
              simp only [Code.comp_eval]
              rw [Part.bind_eq_bind, Part.mem_bind_iff]
              exact ⟨x, hxg, hxf⟩
      | case f g =>
          cases v with
          | nil =>
              simpa [Code.case_eval, evalb] using
                (evalb_sound (k := k) (c := f) (v := []) (w := w) h)
          | cons n v =>
              cases n with
              | zero =>
                  simpa [Code.case_eval, evalb] using
                    (evalb_sound (k := k) (c := f) (v := v) (w := w) h)
              | succ y =>
                  simpa [Code.case_eval, evalb] using
                    (evalb_sound (k := k) (c := g) (v := y :: v) (w := w) h)
      | fix f =>
          cases hf : evalb k f v with
          | none => simp [evalb, hf] at h
          | some x =>
              have hx : x ∈ f.eval v := evalb_sound hf
              by_cases hz : x.headI = 0
              · have hw : x.tail = w := by simpa [evalb, hf, hz] using h
                rw [Code.fix_eval, PFun.mem_fix_iff]
                left
                rw [Part.mem_map_iff]
                refine ⟨x, hx, ?_⟩
                simp [fixTag, hz, hw]
              · have hrec : w ∈ (Code.fix f).eval x.tail :=
                  evalb_sound (by simpa [evalb, hf, hz] using h)
                rw [Code.fix_eval] at hrec ⊢
                rw [PFun.mem_fix_iff]
                right
                refine ⟨x.tail, ?_, hrec⟩
                rw [Part.mem_map_iff]
                exact ⟨x, hx, by simp [fixTag, hz]⟩

/-! ## Completeness -/

/-- Every value in Mathlib's partial semantics appears at some finite fuel. -/
theorem evalb_complete :
    ∀ {c : Code} {v w : List Nat}, w ∈ c.eval v → ∃ k, evalb k c v = some w := by
  intro c
  induction c with
  | zero' =>
      intro v w h
      refine ⟨1, ?_⟩
      simpa [evalb, Code.zero'_eval, eq_comm] using h
  | succ =>
      intro v w h
      refine ⟨1, ?_⟩
      simpa [evalb, Code.succ_eval, eq_comm] using h
  | tail =>
      intro v w h
      refine ⟨1, ?_⟩
      simpa [evalb, Code.tail_eval, eq_comm] using h
  | cons f fs ihf ihfs =>
      intro v w h
      simp only [Code.cons_eval] at h
      rw [Part.bind_eq_bind, Part.mem_bind_iff] at h
      obtain ⟨n, hn, h⟩ := h
      rw [Part.bind_eq_bind, Part.mem_bind_iff] at h
      obtain ⟨ns, hns, hw⟩ := h
      have ⟨kf, hf⟩ := ihf hn
      have ⟨ks, hs⟩ := ihfs hns
      let K := max kf ks
      have hf' : evalb K f v = some n := evalb_mono (Nat.le_max_left _ _) hf
      have hs' : evalb K fs v = some ns := evalb_mono (Nat.le_max_right _ _) hs
      refine ⟨K + 1, ?_⟩
      have hweq : w = n.headI :: ns := Part.mem_some_iff.mp hw
      simp [evalb, hf', hs', hweq]
  | comp f g ihf ihg =>
      intro v w h
      simp only [Code.comp_eval] at h
      rw [Part.bind_eq_bind, Part.mem_bind_iff] at h
      obtain ⟨x, hxg, hxf⟩ := h
      have ⟨kg, hg⟩ := ihg hxg
      have ⟨kf, hf⟩ := ihf hxf
      let K := max kg kf
      have hg' : evalb K g v = some x := evalb_mono (Nat.le_max_left _ _) hg
      have hf' : evalb K f x = some w := evalb_mono (Nat.le_max_right _ _) hf
      exact ⟨K + 1, by simp [evalb, hg', hf']⟩
  | case f g ihf ihg =>
      intro v w h
      cases v with
      | nil =>
          have h' : w ∈ f.eval [] := by simpa [Code.case_eval] using h
          obtain ⟨k, hk⟩ := ihf h'
          exact ⟨k + 1, by simpa [evalb] using hk⟩
      | cons n v =>
          cases n with
          | zero =>
              have h' : w ∈ f.eval v := by simpa [Code.case_eval] using h
              obtain ⟨k, hk⟩ := ihf h'
              exact ⟨k + 1, by simpa [evalb] using hk⟩
          | succ y =>
              have h' : w ∈ g.eval (y :: v) := by simpa [Code.case_eval] using h
              obtain ⟨k, hk⟩ := ihg h'
              exact ⟨k + 1, by simpa [evalb] using hk⟩
  | fix f ihf =>
      intro v w h
      rw [Code.fix_eval] at h
      let F : List Nat →. (List Nat ⊕ List Nat) := fun a => (f.eval a).map fixTag
      have hF : w ∈ PFun.fix F v := h
      refine PFun.fixInduction' (C := fun a => ∃ k, evalb k (.fix f) a = some w)
        hF ?_ ?_
      · intro a hstop
        rw [Part.mem_map_iff] at hstop
        obtain ⟨x, hx, htag⟩ := hstop
        obtain ⟨k, hk⟩ := ihf hx
        by_cases hz : x.headI = 0
        · have htail : x.tail = w := by simpa [F, fixTag, hz] using htag
          exact ⟨k + 1, by simp [evalb, hk, hz, htail]⟩
        · simp [F, fixTag, hz] at htag
      · intro a₀ a₁ _ hnext ih
        rw [Part.mem_map_iff] at hnext
        obtain ⟨x, hx, htag⟩ := hnext
        obtain ⟨kb, hb⟩ := ihf hx
        obtain ⟨kr, hr⟩ := ih
        by_cases hz : x.headI = 0
        · simp [F, fixTag, hz] at htag
        · have htail : x.tail = a₁ := by simpa [F, fixTag, hz] using htag
          let K := max kb kr
          have hb' : evalb K f a₀ = some x := evalb_mono (Nat.le_max_left _ _) hb
          have hr' : evalb K (.fix f) a₁ = some w :=
            evalb_mono (Nat.le_max_right _ _) hr
          exact ⟨K + 1, by simp [evalb, hb', hz, htail, hr']⟩

/-- Existential fuel recovers the partial semantics exactly. -/
theorem evalb_adequate (c : Code) (v w : List Nat) :
    (∃ k, evalb k c v = some w) ↔ w ∈ c.eval v := by
  constructor
  · rintro ⟨k, hk⟩
    exact evalb_sound hk
  · exact evalb_complete

end ComputabilityEquivalence.MarkovCompiler
