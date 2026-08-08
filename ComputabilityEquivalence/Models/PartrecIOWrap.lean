import ComputabilityEquivalence.Models.MarkovScanEmit
import ComputabilityEquivalence.Models.PartrecMarkovIff
import ComputabilityEquivalence.Models.ReplicateCode
import ComputabilityEquivalence.Models.TrListDecode

/-!
# I/O wrapping: unary ↔ encoded machine word, as Markov program phases

The I/O-wrapping step of the machine-simulation route.  Everything up through
`Models/ReplicateCode.lean` produces, for each partial recursive `f`, a Markov `Outputs` fact
about the *machine-encoded* word `encodeCfg default [] (trInit K'.main (trList (replicate n 1)))`
halting to `encodeCfg q L R` with `S K'.main = trList (replicate m 0)` sitting inside it.  Two
Markov program phases make the encoding letter-level only:

* an **encoder**, turning `unary n` (`n` copies of a single tally letter) into exactly that
  machine input word — built and proved in **this file** (`encoderProg`, `encoderProg_correct`);
* a **decoder**, turning any halted word `encodeCfg q L R` produced by the simulation back into
  `unary m` — built and proved in `Models/PartrecDecoder.lean` (`decoderProg`), on top of the
  shared alphabet set up here.

Both phases live over a sum alphabet `Sym Γ' Λ' ⊕ Scratch`, with the machine's own alphabet
relabelled into `Sum.inl` (untouched) and every marker/tally letter the wrapping needs freshly
supplied by `Sum.inr Scratch` (`Models/MarkovFrame.lean`'s intended use of the sum-alphabet
frame).  `Scratch` is a small fixed enum, not the machine alphabet, so this file does not need to
know anything about the *internals* of the `TM2 → TM1 → TM0` translation beyond the two closed
forms established here: what `trInit K'.main (trList (replicate n 1))` looks like as an explicit
function of `n` (`Turing.TM2to1.trInit`'s unfolding), and what a tape cell letter must look like
to contribute one `Γ'.cons` to the `K'.main` stack (`Turing.proj`'s unfolding).
-/

namespace ComputabilityEquivalence

open Turing
open ComputabilityEquivalence.Markov

/-! ## The concrete alphabet and state type this file works over

`PartrecToTM2.K'` (four stacks) and `PartrecToTM2.Γ'` (four data letters) are fixed, small,
already-`Fintype` types (`instFintypePartrecToTM2K'`, `Models/PartrecTM2ToTM1.lean`).  The shared
TM2→TM1 tape alphabet built from them, `BigΓ'`, is therefore `Fintype` too. -/

/-- The shared TM2→TM1 tape alphabet at `PartrecToTM2`'s concrete `K'`, `Γ'`: a bottom-marker
bit plus one optional data letter per stack. -/
abbrev BigΓ' : Type := Turing.TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

noncomputable instance instFintypeBigΓ' : Fintype BigΓ' :=
  Turing.TM2to1.Γ'.fintype

instance instDecidableEqBigΓ' : DecidableEq BigΓ' := instDecidableEqPartrecToTM2Γ'

instance instInhabitedBigΓ' : Inhabited BigΓ' := Turing.TM2to1.Γ'.inhabited

/-- One data letter placed on stack `k`, every other stack empty — the shape every entry of
`trInit`'s output list takes (`Turing.TM2to1.trInit`'s definition: `update (fun _ ↦ none) k
(some a)`). -/
def mainSlot (a : PartrecToTM2.Γ') : ∀ _ : PartrecToTM2.K', Option PartrecToTM2.Γ' :=
  Function.update (fun _ => none) PartrecToTM2.K'.main (some a)

@[simp] theorem mainSlot_apply_main (a : PartrecToTM2.Γ') : mainSlot a PartrecToTM2.K'.main = some a := by
  simp [mainSlot]

theorem mainSlot_apply_ne (a : PartrecToTM2.Γ') {k : PartrecToTM2.K'} (hk : k ≠ PartrecToTM2.K'.main) :
    mainSlot a k = none := by
  simp [mainSlot, Function.update_of_ne hk]

/-- **Encoder-target closed form.** `Turing.TM2to1.trInit PartrecToTM2.K'.main` applied to a
list `T` reverses `T`, tags every entry's `K'.main`-slot, and marks the (post-reversal) first
entry as the tape bottom. Isolating this as one lemma, independent of the rest of `trInit`'s
definition, is what lets the encoder be designed against a plain `List BigΓ'` value. -/
theorem trInit_main_eq (T : List PartrecToTM2.Γ') :
    Turing.TM2to1.trInit PartrecToTM2.K'.main T =
      match T.reverse with
      | [] => [(true, fun _ => none)]
      | a :: rest => (true, mainSlot a) :: rest.map (fun b => (false, mainSlot b)) := by
  simp only [Turing.TM2to1.trInit, mainSlot]
  cases hrev : T.reverse with
  | nil => simp only [hrev, List.map_nil, List.headI_nil, List.tail_nil]; rfl
  | cons a rest =>
    simp only [hrev, List.map_cons, List.headI_cons, List.tail_cons]

/-! ## Specialising to the unary-block input `trList (replicate n 1)`

`trList (replicate n 1)` is, by `trList_replicate_one`, `n` copies of the two-letter block
`[bit1, cons]` concatenated.  Reversing `n` copies of one fixed block gives `n` copies of the
block reversed (order among identical copies does not matter), so `trInit_main_eq` specialises to
one alternating pattern per `n`, with only the very first cell's bottom tag depending on `n = 0`
vs `n ≥ 1`. -/

theorem flatten_replicate_reverse (n : ℕ) (B : List PartrecToTM2.Γ') :
    (List.replicate n B).flatten.reverse = (List.replicate n B.reverse).flatten := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih,
      List.replicate_succ']
    simp

/-- The machine's initial tape, one entry per bit, for input `n`: a single all-blank bottom cell
when `n = 0`, otherwise a bottom-tagged `cons` cell followed by `bit1` and `(n - 1)` more
`cons, bit1` pairs. -/
def machTapeInit : ℕ → List BigΓ'
  | 0 => [(true, fun _ => none)]
  | n + 1 => (true, mainSlot PartrecToTM2.Γ'.cons) :: (false, mainSlot PartrecToTM2.Γ'.bit1) ::
      (List.replicate n [(false, mainSlot PartrecToTM2.Γ'.cons),
        (false, mainSlot PartrecToTM2.Γ'.bit1)]).flatten

theorem map_flatten_replicate {γ β : Type} (k : ℕ) (B : List γ) (f : γ → β) :
    (List.replicate k B).flatten.map f = (List.replicate k (B.map f)).flatten := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, ih, List.replicate_succ,
      List.flatten_cons]

theorem trInit_replicate_one (n : ℕ) :
    Turing.TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList (List.replicate n 1))
      = machTapeInit n := by
  rw [trList_replicate_one, trInit_main_eq,
    flatten_replicate_reverse n [PartrecToTM2.Γ'.bit1, PartrecToTM2.Γ'.cons]]
  cases n with
  | zero => rfl
  | succ k =>
    show (match (List.replicate (k+1) [PartrecToTM2.Γ'.cons, PartrecToTM2.Γ'.bit1]).flatten with
      | [] => [(true, fun _ => none)]
      | a :: rest => (true, mainSlot a) :: rest.map (fun b => (false, mainSlot b)))
        = machTapeInit (k + 1)
    rw [List.replicate_succ, List.flatten_cons]
    show (true, mainSlot PartrecToTM2.Γ'.cons) ::
        ((PartrecToTM2.Γ'.bit1 :: (List.replicate k [PartrecToTM2.Γ'.cons,
          PartrecToTM2.Γ'.bit1]).flatten).map (fun b => (false, mainSlot b)))
      = machTapeInit (k + 1)
    rw [List.map_cons]
    show (true, mainSlot PartrecToTM2.Γ'.cons) :: (false, mainSlot PartrecToTM2.Γ'.bit1) ::
        ((List.replicate k [PartrecToTM2.Γ'.cons, PartrecToTM2.Γ'.bit1]).flatten.map
          (fun b => (false, mainSlot b)))
      = machTapeInit (k + 1)
    rw [map_flatten_replicate k [PartrecToTM2.Γ'.cons, PartrecToTM2.Γ'.bit1]
      (fun b => (false, mainSlot b))]
    rfl

/-! ## The combined alphabet: machine letters plus fresh scratch markers

`MarkovTM0.Sym Γ Λ` (`Models/MarkovTM0.lean`) does not derive `Fintype`; the decoder needs to
enumerate it (one rule per non-tally letter), so we supply that instance here, generically. -/

theorem MarkovTM0.Sym.fintype_aux {Γ Λ : Type} [Fintype Γ] [Fintype Λ] [DecidableEq Γ]
    [DecidableEq Λ] :
    ∀ x : MarkovTM0.Sym Γ Λ, x ∈
      ((Finset.univ : Finset Γ).toList.map MarkovTM0.Sym.sym ++
        (Finset.univ : Finset Λ).toList.map MarkovTM0.Sym.state ++
        [MarkovTM0.Sym.blank, MarkovTM0.Sym.end_]) := by
  intro x
  cases x with
  | sym a => simp
  | state q => simp
  | blank => simp
  | end_ => simp

noncomputable instance MarkovTM0.Sym.instFintype {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [DecidableEq Γ] [DecidableEq Λ] : Fintype (MarkovTM0.Sym Γ Λ) :=
  Fintype.ofList _ MarkovTM0.Sym.fintype_aux

/-- The scratch letters the I/O-wrapping phases need, disjoint from the machine's own alphabet
by construction (`Sum.inr`-injected, `Models/MarkovFrame.lean`'s intended sum-alphabet frame
usage): the shared unary tally letter (used for *both* the `n`-many input copies and the
`m`-many output copies), the encoder's "processing the first input letter" / "processing a later
input letter" markers, and the decoder's scan marker. -/
inductive Scratch
  | tally
  | encM
  | encM'
  | decM
  | decM'
  deriving DecidableEq, Fintype, Inhabited

variable {Λ1to0 : Type} [Fintype Λ1to0] [DecidableEq Λ1to0] [Inhabited Λ1to0]

/-- The machine's own Markov alphabet (`Models/MarkovTM0.lean`'s simulation alphabet, at the
concrete tape alphabet `BigΓ'` and a to-be-specified finite state type `Λ1to0`). -/
abbrev FullSym (Λ1to0 : Type) : Type := MarkovTM0.Sym BigΓ' Λ1to0

/-- The combined alphabet the I/O-wrapping programs run over. -/
abbrev Λfull (Λ1to0 : Type) : Type := FullSym Λ1to0 ⊕ Scratch

/-! ## The encoder

Turns `unary n` (`n` copies of the scratch tally letter) into the machine's own input word
`encodeCfg default [] (trInit K'.main (trList (replicate n 1)))`.  Two scratch markers do the
work: `encM` fires exactly once, on the first tally letter, laying down the bottom-tagged cell;
`encM'` repeats for every further tally letter, laying down plain cells; a final pair of
one-letter rules close off the word (differently for `n = 0`, which `encM` never leaves, versus
`n ≥ 1`, which ends at `encM'`), and a zero-left-side rule supplies the initial prefix and `encM`
before either marker exists. -/

/-- The encoder's "processing the first input letter" marker. -/
abbrev encM : Λfull Λ1to0 := Sum.inr Scratch.encM

/-- The encoder's "processing a later input letter" marker. -/
abbrev encM' : Λfull Λ1to0 := Sum.inr Scratch.encM'

/-- The shared unary tally letter (both input copies and output copies). -/
abbrev tallyL : Λfull Λ1to0 := Sum.inr Scratch.tally

/-- The two-letter block for the very first input unit: a bottom-tagged `cons` cell followed by
a `bit1` cell (`machTapeInit`'s leading pair, for `n ≥ 1`). -/
def firstBlock : Word (Λfull Λ1to0) :=
  [Sum.inl (MarkovTM0.Sym.sym (true, mainSlot PartrecToTM2.Γ'.cons)),
    Sum.inl (MarkovTM0.Sym.sym (false, mainSlot PartrecToTM2.Γ'.bit1))]

/-- The two-letter block for every input unit after the first (`machTapeInit`'s repeating
pair). -/
def regBlock : Word (Λfull Λ1to0) :=
  [Sum.inl (MarkovTM0.Sym.sym (false, mainSlot PartrecToTM2.Γ'.cons)),
    Sum.inl (MarkovTM0.Sym.sym (false, mainSlot PartrecToTM2.Γ'.bit1))]

/-- The closing block when `n = 0`: the single all-blank bottom cell (`machTapeInit 0`) plus the
tape's closing `end_` sentinel. -/
def n0Block : Word (Λfull Λ1to0) :=
  [Sum.inl (MarkovTM0.Sym.sym (true, fun _ => none)), Sum.inl MarkovTM0.Sym.end_]

/-- The fixed left framing `encodeCfg` puts around any tape: the outer `end_` sentinel and the
`state default` marker for the initial control state. -/
def prependBlock : Word (Λfull Λ1to0) :=
  [Sum.inl MarkovTM0.Sym.end_, Sum.inl (MarkovTM0.Sym.state (default : Λ1to0))]

/-- Rule A: the first tally letter becomes the bottom-tagged block, and control passes from
`encM` to `encM'`. -/
def encRuleA : Rule (Λfull Λ1to0) :=
  ⟨[encM, tallyL], firstBlock ++ [encM'], false⟩

/-- Rule B: every subsequent tally letter becomes a plain block, via the generic scan-emit
primitive (`Models/MarkovScanEmit.lean`). -/
def encRulesB : Program (Λfull Λ1to0) :=
  scanEmitProg encM' [tallyL] (fun _ => regBlock)

/-- Rule C: if `encM` never fired (`n = 0`), close off with the all-blank bottom cell. -/
def encRuleC : Rule (Λfull Λ1to0) :=
  ⟨[encM], n0Block, false⟩

/-- Rule D: once all tally letters are consumed (`n ≥ 1`), close off with `end_`. -/
def encRuleD : Rule (Λfull Λ1to0) :=
  ⟨[encM'], [Sum.inl MarkovTM0.Sym.end_], false⟩

/-- Rule E: before either marker exists, supply the left framing and `encM`. Lowest priority: it
always matches (`rewriteFirst?_nil_lhs`), so it may only ever fire before `encM`/`encM'` exist. -/
def encRuleE : Rule (Λfull Λ1to0) :=
  ⟨[], prependBlock ++ [encM], false⟩

/-- The encoder's four *genuinely conditional* rules, in their original dispatch order —
everything of `encoderProg` except the unconditional fallback `encRuleE`.

Split off here because `Models/PartrecGlue.lean` has to relocate `encRuleE` to the very end of
the glued program (it matches every word, so anywhere earlier it would preempt the core
simulation and the decoder), while this prefix stays exactly where it is.  Every rule of
`firstFour` is anchored at `encM` or `encM'`, which is what makes the relocation sound: after the
encoder's very first step one of those two markers is always present, so `firstFour` keeps
winning by priority over everything spliced in behind it. -/
def firstFour : Program (Λfull Λ1to0) :=
  [encRuleA] ++ encRulesB ++ [encRuleC] ++ [encRuleD]

/-- The encoder program, in dispatch-priority order. -/
def encoderProg : Program (Λfull Λ1to0) :=
  [encRuleA] ++ encRulesB ++ [encRuleC] ++ [encRuleD] ++ [encRuleE]

theorem encoderProg_eq : (encoderProg : Program (Λfull Λ1to0)) = firstFour ++ [encRuleE] := rfl

/-! ### Disjointness facts -/

theorem encM_ne_tallyL : (encM : Λfull Λ1to0) ≠ tallyL := by simp [encM, tallyL]
theorem encM_ne_encM' : (encM : Λfull Λ1to0) ≠ encM' := by simp [encM, encM']
theorem encM'_ne_tallyL : (encM' : Λfull Λ1to0) ≠ tallyL := by simp [encM', tallyL]

theorem encM_not_mem_prependBlock : (encM : Λfull Λ1to0) ∉ prependBlock := by
  simp [prependBlock, encM]
theorem encM_not_mem_firstBlock : (encM : Λfull Λ1to0) ∉ firstBlock := by simp [firstBlock, encM]
theorem encM'_not_mem_prependBlock : (encM' : Λfull Λ1to0) ∉ prependBlock := by
  simp [prependBlock, encM']
theorem encM'_not_mem_firstBlock : (encM' : Λfull Λ1to0) ∉ firstBlock := by simp [firstBlock, encM']
theorem encM'_not_mem_regBlock : (encM' : Λfull Λ1to0) ∉ regBlock := by simp [regBlock, encM']
theorem encM_not_mem_regBlock : (encM : Λfull Λ1to0) ∉ regBlock := by simp [regBlock, encM]
theorem tallyL_not_mem_replicate (n : ℕ) : (encM : Λfull Λ1to0) ∉ List.replicate n tallyL :=
  fun h => encM_ne_tallyL (List.eq_of_mem_replicate h)
theorem encM'_not_mem_replicate (n : ℕ) : (encM' : Λfull Λ1to0) ∉ List.replicate n tallyL :=
  fun h => encM'_ne_tallyL (List.eq_of_mem_replicate h)

/-! ### `firstFour`'s marker discipline

Both directions: `firstFour` is inert exactly when neither marker is present, and applies as soon
as either one is.  These two facts are what let `encRuleE` be relocated safely — the first says
Rule E genuinely gets its turn on the initial word, the second says it never gets another. -/

/-- Every rule of `firstFour` is anchored at `encM` or at `encM'`. -/
theorem pinnedBy_encMarkers_firstFour :
    PinnedBy [(encM : Λfull Λ1to0), encM'] (firstFour : Program (Λfull Λ1to0)) := by
  intro r hr
  simp only [firstFour, List.mem_append, List.mem_singleton] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · subst hr; exact ⟨encM, by simp, by simp [encRuleA]⟩
  · simp only [encRulesB, scanEmitProg, List.mem_map, List.mem_singleton] at hr
    obtain ⟨a, _, rfl⟩ := hr
    exact ⟨encM', by simp, by simp⟩
  · subst hr; exact ⟨encM, by simp, by simp [encRuleC]⟩
  · subst hr; exact ⟨encM', by simp, by simp [encRuleD]⟩

/-- `firstFour` is inert on any word carrying neither marker. -/
theorem not_applies_firstFour_of_not_mem {w : Word (Λfull Λ1to0)}
    (hM : (encM : Λfull Λ1to0) ∉ w) (hM' : (encM' : Λfull Λ1to0) ∉ w) :
    ¬ Applies (firstFour : Program (Λfull Λ1to0)) w := by
  refine not_applies_of_pinnedBy pinnedBy_encMarkers_firstFour ?_
  intro M hMmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMmem
  rcases hMmem with rfl | rfl
  · exact hM
  · exact hM'

/-- Conversely, `encRuleC`'s one-letter left side makes `firstFour` fire on any word containing
`encM`. -/
theorem applies_firstFour_of_mem_encM {w : Word (Λfull Λ1to0)} (hM : (encM : Λfull Λ1to0) ∈ w) :
    Applies (firstFour : Program (Λfull Λ1to0)) w :=
  applies_of_singleton_lhs_mem (r := encRuleC) (by simp [firstFour]) rfl hM

/-- Likewise `encRuleD` for `encM'`. -/
theorem applies_firstFour_of_mem_encM' {w : Word (Λfull Λ1to0)} (hM' : (encM' : Λfull Λ1to0) ∈ w) :
    Applies (firstFour : Program (Λfull Λ1to0)) w :=
  applies_of_singleton_lhs_mem (r := encRuleD) (by simp [firstFour]) rfl hM'

/-! ### Individual rule steps -/

/-- Before `encM`/`encM'` exist, `encoderProg` falls all the way through to Rule E, supplying the
left framing and `encM`. -/
theorem encoderProg_prepend_step (w : Word (Λfull Λ1to0)) (hM : (encM : Λfull Λ1to0) ∉ w)
    (hM' : (encM' : Λfull Λ1to0) ∉ w) :
    step encoderProg w = .next (prependBlock ++ encM :: w) := by
  have hnot : ¬ Applies (firstFour : Program (Λfull Λ1to0)) w :=
    not_applies_firstFour_of_not_mem hM hM'
  rw [encoderProg_eq, step_append_right hnot]
  show step [encRuleE] w = _
  simp only [step, encRuleE]
  rw [rewriteFirst?_nil_lhs]
  rfl

/-- Rule A fires on the first tally letter, laying down the bottom-tagged block and handing
control to `encM'`. -/
theorem encoderProg_ruleA_step (L rest : Word (Λfull Λ1to0))
    (hL : (encM : Λfull Λ1to0) ∉ L) (hrest : (encM : Λfull Λ1to0) ∉ rest) :
    step encoderProg (L ++ encM :: tallyL :: rest)
      = .next (L ++ (firstBlock ++ encM' :: rest)) := by
  have hrw : rewriteFirst? [encM, tallyL] (firstBlock ++ [encM']) (L ++ encM :: tallyL :: rest)
      = some (L ++ (firstBlock ++ encM' :: rest)) := by
    rw [rewriteFirst?_skip _ _ L hL]
    have hrest' : (encM : Λfull Λ1to0) ∉ (tallyL :: rest) := by
      simp only [List.mem_cons, not_or]
      exact ⟨encM_ne_tallyL, hrest⟩
    rw [rewriteFirst?_anchor _ _ hrest']
    simp [startsWith, List.append_assoc]
  have happ : Applies [encRuleA] (L ++ encM :: tallyL :: rest) :=
    ⟨encRuleA, by simp, _, hrw⟩
  show step ([encRuleA] ++ (encRulesB ++ [encRuleC] ++ [encRuleD] ++ [encRuleE]))
      (L ++ encM :: tallyL :: rest) = _
  rw [step_append_left (by simpa [encRuleA] using happ)]
  show step [encRuleA] (L ++ encM :: tallyL :: rest) = _
  simp only [step, encRuleA]
  rw [hrw]
  rfl

/-- A word built entirely from the machine's own alphabet: no scratch letter occurs anywhere in
it.  Every context word (`L`) the three closing rules are applied to, in the actual encoder run,
has this shape. -/
def IsCore (L : Word (Λfull Λ1to0)) : Prop := ∀ x ∈ L, ∃ y : FullSym Λ1to0, x = Sum.inl y

theorem IsCore.not_mem_scratch {L : Word (Λfull Λ1to0)} (h : IsCore L) (s : Scratch) :
    (Sum.inr s : Λfull Λ1to0) ∉ L := by
  intro hm
  obtain ⟨y, hy⟩ := h _ hm
  simp at hy

theorem isCore_prependBlock : IsCore (prependBlock (Λ1to0 := Λ1to0)) := by
  intro x hx
  simp only [prependBlock, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem isCore_firstBlock : IsCore (firstBlock (Λ1to0 := Λ1to0)) := by
  intro x hx
  simp only [firstBlock, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem isCore_regBlock : IsCore (regBlock (Λ1to0 := Λ1to0)) := by
  intro x hx
  simp only [regBlock, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem isCore_n0Block : IsCore (n0Block (Λ1to0 := Λ1to0)) := by
  intro x hx
  simp only [n0Block, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem isCore_append {L R : Word (Λfull Λ1to0)} (hL : IsCore L) (hR : IsCore R) :
    IsCore (L ++ R) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hR x hx

theorem isCore_flatten_replicate {n : ℕ} {B : Word (Λfull Λ1to0)} (hB : IsCore B) :
    IsCore (List.replicate n B).flatten := by
  intro x hx
  induction n with
  | zero => simp at hx
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hB x hx
    · exact ih hx

/-- Once all tally letters are consumed, `encM'` is followed by nothing: Rule D closes the word
with the tape's `end_` sentinel. -/
theorem encoderProg_ruleD_step (L : Word (Λfull Λ1to0)) (hL : IsCore L) :
    step encoderProg (L ++ [encM']) = .next (L ++ [Sum.inl MarkovTM0.Sym.end_]) := by
  have hLM : (encM : Λfull Λ1to0) ∉ L := hL.not_mem_scratch Scratch.encM
  have hLM' : (encM' : Λfull Λ1to0) ∉ L := hL.not_mem_scratch Scratch.encM'
  have hLtal : (tallyL : Λfull Λ1to0) ∉ L := hL.not_mem_scratch Scratch.tally
  have hMnW : (encM : Λfull Λ1to0) ∉ L ++ [encM'] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hLM, encM_ne_encM'⟩
  have htalnW : (tallyL : Λfull Λ1to0) ∉ L ++ [encM'] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hLtal, encM'_ne_tallyL ∘ Eq.symm⟩
  have hnotA : ¬ Applies [encRuleA] (L ++ [encM']) :=
    not_applies_of_not_mem fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨encM, by simp [encRuleA], hMnW⟩
  have hnotB : ¬ Applies encRulesB (L ++ [encM']) :=
    not_applies_of_not_mem fun r hr => by
      simp only [encRulesB, scanEmitProg, List.mem_map, List.mem_singleton] at hr
      obtain ⟨a, rfl, rfl⟩ := hr
      exact ⟨tallyL, by simp, htalnW⟩
  have hnotC : ¬ Applies [encRuleC] (L ++ [encM']) :=
    not_applies_of_not_mem fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨encM, by simp [encRuleC], hMnW⟩
  have hnotABC : ¬ Applies ([encRuleA] ++ encRulesB ++ [encRuleC]) (L ++ [encM']) := by
    intro h
    rcases applies_append.mp h with h | h
    · rcases applies_append.mp h with h | h
      · exact hnotA h
      · exact hnotB h
    · exact hnotC h
  have hrw : rewriteFirst? [encM'] [Sum.inl MarkovTM0.Sym.end_] (L ++ [encM'])
      = some (L ++ [Sum.inl MarkovTM0.Sym.end_]) := by
    rw [rewriteFirst?_skip _ _ L hLM', rewriteFirst?_anchor _ _ (by simp)]
    simp [startsWith]
  have happ : Applies [encRuleD] (L ++ [encM']) := ⟨encRuleD, by simp, _, hrw⟩
  show step (([encRuleA] ++ encRulesB ++ [encRuleC]) ++ ([encRuleD] ++ [encRuleE]))
      (L ++ [encM']) = _
  rw [step_append_right hnotABC, step_append_left (by simpa [encRuleD] using happ)]
  show step [encRuleD] (L ++ [encM']) = _
  simp only [step, encRuleD]
  rw [hrw]
  rfl

/-- If `encM` is never followed by a tally letter (`n = 0`), Rule C closes the word with the
all-blank bottom cell. -/
theorem encoderProg_ruleC_step (L : Word (Λfull Λ1to0)) (hL : IsCore L) :
    step encoderProg (L ++ [encM]) = .next (L ++ n0Block) := by
  have hLtal : (tallyL : Λfull Λ1to0) ∉ L := hL.not_mem_scratch Scratch.tally
  have hLM' : (encM' : Λfull Λ1to0) ∉ L := hL.not_mem_scratch Scratch.encM'
  have hLM : (encM : Λfull Λ1to0) ∉ L := hL.not_mem_scratch Scratch.encM
  have htalnW : (tallyL : Λfull Λ1to0) ∉ L ++ [encM] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hLtal, encM_ne_tallyL ∘ Eq.symm⟩
  have hM'nW : (encM' : Λfull Λ1to0) ∉ L ++ [encM] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hLM', encM_ne_encM'.symm⟩
  have hnotA : ¬ Applies [encRuleA] (L ++ [encM]) :=
    not_applies_of_not_mem fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨tallyL, by simp [encRuleA], htalnW⟩
  have hnotB : ¬ Applies encRulesB (L ++ [encM]) :=
    not_applies_of_not_mem fun r hr => by
      simp only [encRulesB, scanEmitProg, List.mem_map, List.mem_singleton] at hr
      obtain ⟨a, _, rfl⟩ := hr
      exact ⟨encM', by simp, hM'nW⟩
  have hnotAB : ¬ Applies ([encRuleA] ++ encRulesB) (L ++ [encM]) := by
    intro h
    rcases applies_append.mp h with h | h
    · exact hnotA h
    · exact hnotB h
  have hrw : rewriteFirst? [encM] n0Block (L ++ [encM]) = some (L ++ n0Block) := by
    rw [rewriteFirst?_skip _ _ L hLM, rewriteFirst?_anchor _ _ (by simp)]
    simp [startsWith]
  have happ' : Applies [encRuleC] (L ++ [encM]) := ⟨encRuleC, by simp, _, hrw⟩
  show step (([encRuleA] ++ encRulesB) ++ ([encRuleC] ++ ([encRuleD] ++ [encRuleE])))
      (L ++ [encM]) = _
  rw [step_append_right hnotAB, step_append_left (by simpa [encRuleC] using happ')]
  show step [encRuleC] (L ++ [encM]) = _
  simp only [step, encRuleC]
  rw [hrw]
  rfl

/-! ### The encoder's overall correctness theorem -/

/-- The machine's own input word, as it sits inside `encodeCfg default [] (machTapeInit n)`, but
already relabelled into `Λfull Λ1to0` and framed with `prependBlock`/the closing `end_` — the
value the encoder is meant to reach starting from `unary n`. -/
def target (n : ℕ) : Word (Λfull Λ1to0) :=
  prependBlock ++ (machTapeInit n).map (fun a => Sum.inl (MarkovTM0.Sym.sym a)) ++
    [Sum.inl MarkovTM0.Sym.end_]

theorem target_zero : target (Λ1to0 := Λ1to0) 0 = prependBlock ++ n0Block := by
  simp [target, machTapeInit, n0Block, List.append_assoc]

theorem target_succ (k : ℕ) :
    target (Λ1to0 := Λ1to0) (k + 1)
      = prependBlock ++ firstBlock ++ (List.replicate k regBlock).flatten ++
          [Sum.inl MarkovTM0.Sym.end_] := by
  simp only [target, machTapeInit, List.map_cons]
  have hkey :
      (List.replicate k [(false, mainSlot PartrecToTM2.Γ'.cons),
        (false, mainSlot PartrecToTM2.Γ'.bit1)]).flatten.map
          (fun a => Sum.inl (MarkovTM0.Sym.sym a) : BigΓ' → Λfull Λ1to0)
      = (List.replicate k (regBlock (Λ1to0 := Λ1to0))).flatten :=
    map_flatten_replicate k _ _
  simp only [hkey]
  rfl

/-- Anything relabelled out of the machine's own alphabet is a core word. -/
theorem isCore_map_inl (u : Word (FullSym Λ1to0)) :
    IsCore (u.map (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0)) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨y, rfl⟩

/-- **The encoder's target is exactly the machine's own encoded initial configuration.**  This is
the interface equation between `Models/PartrecIOWrap.lean` and the core simulation: `prependBlock`
was *defined* to be the left framing `MarkovTM0.encodeLSR` puts around a tape with `L = []` and
`q = default`, and `target`'s closing `[Sum.inl end_]` is that framing's right sentinel. -/
theorem target_eq_map_encodeCfg (n : ℕ) :
    (target n : Word (Λfull Λ1to0))
      = (MarkovTM0.encodeCfg (default : Λ1to0) [] (machTapeInit n)).map
          (Sum.inl : FullSym Λ1to0 → Λfull Λ1to0) := by
  simp [target, prependBlock, MarkovTM0.encodeCfg, MarkovTM0.encodeLSR, List.map_map,
    Function.comp_def]

theorem isCore_target (n : ℕ) : IsCore (target n : Word (Λfull Λ1to0)) := by
  rw [target_eq_map_encodeCfg]
  exact isCore_map_inl _

/-! ### Reusable pieces of the encoder run

The scan phase and its marker-discipline side conditions are stated as standalone theorems
rather than local `have`s, so that `Models/PartrecGlue.lean` can replay exactly the same run
inside the glued program (where `encRuleE` has been relocated to the very end and only the
four conditional rules `firstFour` remain in the encoder's original position). -/

/-- **The scan phase, as a run of Rule B alone.** With `encM'` sitting just left of the
remaining `k` tally letters, the generic scan-emit primitive rewrites each of them into a
`regBlock`, carrying `encM'` rightwards. -/
theorem encRulesB_scan_reaches (k : ℕ) :
    Reaches (encRulesB : Program (Λfull Λ1to0))
      (prependBlock ++ firstBlock ++ encM' :: List.replicate k tallyL)
      (prependBlock ++ firstBlock ++ ((List.replicate k regBlock).flatten ++ [encM'])) := by
  have hscanRaw := scanEmit_reaches_gen (M := (encM' : Λfull Λ1to0)) (T := [tallyL])
    (emit := fun _ => regBlock) (fun a _ => encM'_not_mem_regBlock)
    (List.replicate k tallyL) (prependBlock ++ firstBlock) []
    (by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact encM'_not_mem_prependBlock hm
      · exact encM'_not_mem_firstBlock hm)
    (by simp)
    (encM'_not_mem_replicate k)
    (fun a ha => List.mem_singleton.mpr (List.eq_of_mem_replicate ha))
  have hmapeq : (List.replicate k tallyL).map (fun _ : Λfull Λ1to0 => regBlock)
      = List.replicate k (regBlock (Λ1to0 := Λ1to0)) := List.map_replicate ..
  simpa [hmapeq, List.append_assoc, encRulesB] using hscanRaw

/-- Rule A is pinned by `encM`: it can only fire while that marker is present. -/
theorem pinnedBy_encM_encRuleA :
    PinnedBy [(encM : Λfull Λ1to0)] [encRuleA] := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact ⟨encM, by simp, by simp [encRuleA]⟩

/-- `encM` is absent from the word the scan phase starts on. -/
theorem encM_not_mem_scanStart (k : ℕ) :
    ∀ M ∈ [(encM : Λfull Λ1to0)],
      M ∉ prependBlock ++ firstBlock ++ (encM' :: List.replicate k tallyL) := by
  intro M hM0
  simp only [List.mem_singleton] at hM0
  subst hM0
  simp only [List.mem_append, List.mem_cons, not_or]
  exact ⟨⟨encM_not_mem_prependBlock, encM_not_mem_firstBlock⟩,
    encM_ne_encM', tallyL_not_mem_replicate k⟩

/-- Rule B never reintroduces `encM`, so Rule A stays inert for the whole scan. -/
theorem rhsAvoids_encM_encRulesB :
    RhsAvoids [(encM : Λfull Λ1to0)] encRulesB := by
  intro r hr M0 hM0
  simp only [List.mem_singleton] at hM0
  subst hM0
  simp only [encRulesB, scanEmitProg, List.mem_map, List.mem_singleton] at hr
  obtain ⟨a, _, rfl⟩ := hr
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨encM_not_mem_regBlock, encM_ne_encM'⟩

/-- The word left of `encM'` when the scan finishes is built entirely from machine letters. -/
theorem isCore_encoderScanned (k : ℕ) :
    IsCore (prependBlock ++ firstBlock ++ (List.replicate k regBlock).flatten
      : Word (Λfull Λ1to0)) :=
  isCore_append (isCore_append isCore_prependBlock isCore_firstBlock)
    (isCore_flatten_replicate isCore_regBlock)

/-- **The encoder run, made relocatable.**  Everything after the encoder's very first step is
driven by `firstFour` alone: from that point on `encM` or `encM'` is always present in the word, so
`firstFour` wins by dispatch priority over *any* suffix `Z` whatsoever (`step_append_left`'s value
never depends on what sits behind the applying prefix).  Only the very first step depends on `Z` —
and that is exactly the step `encRuleE` drives, which is why it is taken as a hypothesis here
rather than proved.

`Models/PartrecGlue.lean` instantiates `Z` with the whole rest of the glued program (decoder-active
block, relabelled core simulation, `decStart`, and the relocated `encRuleE`); `encoderProg_correct`
below instantiates it with the original `[encRuleE]`. -/
theorem firstFour_reaches_target (Z : Program (Λfull Λ1to0)) (n : ℕ)
    (h0 : step (firstFour ++ Z) (List.replicate n tallyL)
        = .next (prependBlock ++ encM :: List.replicate n tallyL)) :
    Reaches (firstFour ++ Z) (List.replicate n (tallyL : Λfull Λ1to0)) (target n) := by
  have key : ∀ {w v : Word (Λfull Λ1to0)}, Applies (firstFour : Program (Λfull Λ1to0)) w →
      step encoderProg w = .next v → step (firstFour ++ Z) w = .next v := by
    intro w v hff h
    rw [step_append_left hff]
    rwa [encoderProg_eq, step_append_left hff] at h
  cases n with
  | zero =>
    have h1 : step (firstFour ++ Z) ([] : Word (Λfull Λ1to0))
        = .next (prependBlock ++ [encM]) := by simpa only [List.replicate_zero] using h0
    have h2 : step (firstFour ++ Z) (prependBlock ++ [encM]) = .next (prependBlock ++ n0Block) :=
      key (applies_firstFour_of_mem_encM (by simp))
        (encoderProg_ruleC_step prependBlock isCore_prependBlock)
    show Reaches _ (List.replicate 0 tallyL) (target 0)
    rw [target_zero, List.replicate_zero]
    exact Reaches.head h1 (Reaches.single h2)
  | succ k =>
    rw [List.replicate_succ] at h0
    have h2 : step (firstFour ++ Z) (prependBlock ++ encM :: tallyL :: List.replicate k tallyL)
        = .next (prependBlock ++ (firstBlock ++ encM' :: List.replicate k tallyL)) :=
      key (applies_firstFour_of_mem_encM (by simp))
        (encoderProg_ruleA_step prependBlock (List.replicate k tallyL)
          encM_not_mem_prependBlock (tallyL_not_mem_replicate k))
    have hscan' : Reaches (firstFour ++ Z)
        (prependBlock ++ firstBlock ++ encM' :: List.replicate k tallyL)
        (prependBlock ++ firstBlock ++ ((List.replicate k regBlock).flatten ++ [encM'])) := by
      have h := reaches_middle_of_pinnedBy (s := [encRuleC] ++ [encRuleD] ++ Z)
        pinnedBy_encM_encRuleA (encM_not_mem_scanStart k) rhsAvoids_encM_encRulesB
        (encRulesB_scan_reaches k)
      simpa only [firstFour, List.append_assoc] using h
    have h3 : step (firstFour ++ Z)
        (prependBlock ++ firstBlock ++ (List.replicate k regBlock).flatten ++ [encM'])
        = .next (prependBlock ++ firstBlock ++ (List.replicate k regBlock).flatten
          ++ [Sum.inl MarkovTM0.Sym.end_]) :=
      key (applies_firstFour_of_mem_encM' (by simp))
        (encoderProg_ruleD_step _ (isCore_encoderScanned k))
    show Reaches _ (List.replicate (k+1) tallyL) (target (k+1))
    rw [target_succ, List.replicate_succ]
    refine Reaches.head h0 (Reaches.head h2 ?_)
    refine Reaches.trans hscan' ?_
    exact Reaches.single h3

/-- **The encoder's overall correctness theorem.** Starting from `unary n` (`n` tally letters),
`encoderProg` reaches exactly the machine's own encoded initial configuration for input `n`. -/
theorem encoderProg_correct (n : ℕ) :
    Reaches encoderProg (List.replicate n (tallyL : Λfull Λ1to0)) (target n) := by
  rw [encoderProg_eq]
  refine firstFour_reaches_target [encRuleE] n ?_
  rw [← encoderProg_eq]
  exact encoderProg_prepend_step _ (tallyL_not_mem_replicate n) (encM'_not_mem_replicate n)

end ComputabilityEquivalence
