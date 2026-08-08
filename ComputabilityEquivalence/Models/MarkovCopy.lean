import ComputabilityEquivalence.Models.MarkovPrimitives

/-!
# Primitive: marker-disciplined copying over a homogeneous `Nat` alphabet

The compiler needs one genuinely stateful data primitive: duplicate the
terminated-cell data word while preserving the original.  We deliberately use
one homogeneous alphabet (`Nat`).  The saved copy is inert not because it lives
in a sum-alphabet frame, but because it contains no active phase marker.

Input and output layouts are

```
left · scan · w · boundary · right
  ↠
left · done · w · boundary · shadow(w) · right
```

for words `w` over `{stick, sep}`.  The proof is organized around the stronger
loop invariant

```
left · proc(pfx) · scan · rest · boundary · shadow(pfx) · right.
```

Every rule is nonterminal.  `copy_reaches` therefore provides a reusable
`Reaches` unit for the totalized Partrec compiler.
-/

namespace ComputabilityEquivalence.MarkovCompiler.Copy

open ComputabilityEquivalence.Markov

/-! ## Concrete letters -/

def stick : Nat := 0
def sep : Nat := 1
def left : Nat := 2
def boundary : Nat := 3
def right : Nat := 4
def scan : Nat := 5
def remStick : Nat := 6
def remSep : Nat := 7
def back : Nat := 8
def restore : Nat := 9
def done : Nat := 10
def procStick : Nat := 11
def procSep : Nat := 12
def shadowStick : Nat := 13
def shadowSep : Nat := 14

abbrev dataLetters : List Nat := [stick, sep]
abbrev remTravelLetters : List Nat :=
  [stick, sep, boundary, shadowStick, shadowSep]
abbrev backTravelLetters : List Nat :=
  [right, shadowStick, shadowSep, boundary, stick, sep]
abbrev procLetters : List Nat := [procStick, procSep]

/-- Original data words contain only the two shared data letters. -/
def DataWord (w : Word Nat) : Prop := ∀ a ∈ w, a = stick ∨ a = sep

/-- Processed and shadow copies use fixed letterwise renamings. -/
def proc : Nat → Nat
  | 0 => procStick
  | _ => procSep

def shadow : Nat → Nat
  | 0 => shadowStick
  | _ => shadowSep

/-- Restore a processed data letter.  Its values outside `procLetters` are
irrelevant to `transmuteLeftProg`. -/
def unproc : Nat → Nat
  | 11 => stick
  | _ => sep

@[simp] theorem proc_stick : proc stick = procStick := rfl
@[simp] theorem proc_sep : proc sep = procSep := rfl
@[simp] theorem shadow_stick : shadow stick = shadowStick := rfl
@[simp] theorem shadow_sep : shadow sep = shadowSep := rfl
@[simp] theorem unproc_proc_stick : unproc procStick = stick := rfl
@[simp] theorem unproc_proc_sep : unproc procSep = sep := rfl

theorem mem_dataLetters_iff {a : Nat} : a ∈ dataLetters ↔ a = stick ∨ a = sep := by
  simp [dataLetters]

theorem dataWord_iff {w : Word Nat} : DataWord w ↔ ∀ a ∈ w, a ∈ dataLetters := by
  simp only [DataWord, mem_dataLetters_iff]

theorem dataWord_nil : DataWord ([] : Word Nat) := by
  intro a ha
  exact (List.not_mem_nil ha).elim

theorem dataWord_cons {a : Nat} {w : Word Nat} (ha : a = stick ∨ a = sep)
    (hw : DataWord w) : DataWord (a :: w) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact hw b hb

theorem DataWord.tail {a : Nat} {w : Word Nat} (h : DataWord (a :: w)) : DataWord w := by
  intro b hb
  exact h b (List.mem_cons_of_mem a hb)

theorem DataWord.head {a : Nat} {w : Word Nat} (h : DataWord (a :: w)) :
    a = stick ∨ a = sep := h a (by simp)

theorem not_mem_dataWord {M : Nat} {w : Word Nat} (hMs : M ≠ stick)
    (hMp : M ≠ sep) (hw : DataWord w) : M ∉ w := by
  intro hM
  rcases hw M hM with h | h
  · exact hMs h
  · exact hMp h

theorem not_mem_procMap {M : Nat} {w : Word Nat} (hw : DataWord w)
    (h1 : M ≠ procStick) (h2 : M ≠ procSep) : M ∉ w.map proc := by
  intro hM
  rcases List.mem_map.mp hM with ⟨b, hb, hEq⟩
  rcases hw b hb with rfl | rfl
  · exact h1 hEq.symm
  · exact h2 hEq.symm

theorem not_mem_shadowMap {M : Nat} {w : Word Nat} (hw : DataWord w)
    (h1 : M ≠ shadowStick) (h2 : M ≠ shadowSep) : M ∉ w.map shadow := by
  intro hM
  rcases List.mem_map.mp hM with ⟨b, hb, hEq⟩
  rcases hw b hb with rfl | rfl
  · exact h1 hEq.symm
  · exact h2 hEq.symm

theorem proc_mem {a : Nat} (ha : a = stick ∨ a = sep) : proc a ∈ procLetters := by
  rcases ha with rfl | rfl <;> simp [procLetters]

theorem shadow_mem_remTravel {a : Nat} (ha : a = stick ∨ a = sep) :
    shadow a ∈ remTravelLetters := by
  rcases ha with rfl | rfl <;> simp [remTravelLetters]

theorem proc_map_letters {w : Word Nat} (hw : DataWord w) :
    ∀ a ∈ w.map proc, a ∈ procLetters := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
  exact proc_mem (hw b hb)

theorem shadow_map_remTravel {w : Word Nat} (hw : DataWord w) :
    ∀ a ∈ w.map shadow, a ∈ remTravelLetters := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
  exact shadow_mem_remTravel (hw b hb)

theorem map_unproc_proc {w : Word Nat} (hw : DataWord w) :
    (w.map proc).map unproc = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      have ha := hw.head
      have hw' := hw.tail
      rcases ha with rfl | rfl <;> simp [ih hw']

/-! The active phases `scan`, `remStick`, and `remSep` occupy the numeric
interval 5--7.  Data, processed data, shadow data, and the copy scaffold all
live outside that interval.  Packaging these elementary disjointness facts
keeps the simulation proof about phases rather than repeated arithmetic. -/

abbrev earlyPhases : List Nat := [scan, remStick, remSep]
abbrev scanRemPhases : List Nat := [scan, remStick]

theorem earlyPhase_not_mem_data {M : Nat} {w : Word Nat}
    (hM : M ∈ earlyPhases) (hw : DataWord w) : M ∉ w := by
  have hMs : M ≠ stick := by
    simp [earlyPhases] at hM
    rcases hM with rfl | rfl | rfl <;> simp [scan, remStick, remSep, stick]
  have hMp : M ≠ sep := by
    simp [earlyPhases] at hM
    rcases hM with rfl | rfl | rfl <;> simp [scan, remStick, remSep, sep]
  exact not_mem_dataWord hMs hMp hw

theorem earlyPhase_not_mem_procMap {M : Nat} {w : Word Nat}
    (hM : M ∈ earlyPhases) : M ∉ w.map proc := by
  intro h
  rcases List.mem_map.mp h with ⟨a, _ha, hEq⟩
  simp [earlyPhases] at hM
  rcases hM with rfl | rfl | rfl <;>
    cases a <;> simp [proc, scan, remStick, remSep, procStick, procSep] at hEq

theorem earlyPhase_not_mem_shadowMap {M : Nat} {w : Word Nat}
    (hM : M ∈ earlyPhases) : M ∉ w.map shadow := by
  intro h
  rcases List.mem_map.mp h with ⟨a, _ha, hEq⟩
  simp [earlyPhases] at hM
  rcases hM with rfl | rfl | rfl <;>
    cases a <;> simp [shadow, scan, remStick, remSep, shadowStick, shadowSep] at hEq

theorem earlyPhase_not_mem_scaffold {M : Nat} (hM : M ∈ earlyPhases) :
    M ∉ [left, boundary, right, back, procStick, procSep, shadowStick, shadowSep] := by
  simp [earlyPhases] at hM
  rcases hM with rfl | rfl | rfl <;>
    simp [left, boundary, right, back, procStick, procSep, shadowStick, shadowSep,
      scan, remStick, remSep]

theorem scanRem_mem_earlyPhases {M : Nat} (hM : M ∈ scanRemPhases) :
    M ∈ earlyPhases := by
  simp [scanRemPhases] at hM
  rcases hM with rfl | rfl <;> simp [earlyPhases]

theorem earlyPhase_not_mem_copyScaffold {M p s : Nat} {pfx rest : Word Nat}
    (hM : M ∈ earlyPhases) (hp : DataWord pfx) (hr : DataWord rest)
    (hpTag : p = procStick ∨ p = procSep)
    (hsTag : s = shadowStick ∨ s = shadowSep) :
    M ∉ left :: (pfx.map proc ++ p ::
      (right :: s :: pfx.map shadow ++ boundary :: rest ++ [back])) := by
  have hpMap : M ∉ pfx.map proc := earlyPhase_not_mem_procMap hM
  have hsMap : M ∉ pfx.map shadow := earlyPhase_not_mem_shadowMap hM
  have hrData : M ∉ rest := earlyPhase_not_mem_data hM hr
  have hfixed := earlyPhase_not_mem_scaffold hM
  simp at hfixed
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfixed
  rcases hpTag with rfl | rfl <;> rcases hsTag with rfl | rfl <;>
    simp [hpMap, hsMap, hrData, h1, h2, h3, h4, h5, h6, h7, h8]

theorem earlyPhase_not_mem_stopScaffold {M p s : Nat} {pfx rest : Word Nat}
    (hM : M ∈ earlyPhases) (hp : DataWord pfx) (hr : DataWord rest)
    (hpTag : p = procStick ∨ p = procSep)
    (hsTag : s = shadowStick ∨ s = shadowSep) :
    M ∉ left :: (pfx.map proc ++ p :: back ::
      (right :: s :: pfx.map shadow ++ boundary :: rest)) := by
  have hpMap : M ∉ pfx.map proc := earlyPhase_not_mem_procMap hM
  have hsMap : M ∉ pfx.map shadow := earlyPhase_not_mem_shadowMap hM
  have hrData : M ∉ rest := earlyPhase_not_mem_data hM hr
  have hfixed := earlyPhase_not_mem_scaffold hM
  simp at hfixed
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfixed
  rcases hpTag with rfl | rfl <;> rcases hsTag with rfl | rfl <;>
    simp [hpMap, hsMap, hrData, h1, h2, h3, h4, h5, h6, h7, h8]

theorem scanRem_not_mem_remSepScaffold {M : Nat} {pfx rest : Word Nat}
    (hM : M ∈ scanRemPhases) (hp : DataWord pfx) (hr : DataWord rest) :
    M ∉ left :: (pfx.map proc ++ procSep :: remSep ::
      (rest ++ boundary :: pfx.map shadow ++ [right])) := by
  have hM3 : M ∈ earlyPhases := scanRem_mem_earlyPhases hM
  have hpMap : M ∉ pfx.map proc := earlyPhase_not_mem_procMap hM3
  have hsMap : M ∉ pfx.map shadow := earlyPhase_not_mem_shadowMap hM3
  have hrData : M ∉ rest := earlyPhase_not_mem_data hM3 hr
  have hfixed := earlyPhase_not_mem_scaffold hM3
  have hne : M ≠ remSep := by
    simp [scanRemPhases] at hM
    rcases hM with rfl | rfl <;> simp [scan, remStick, remSep]
  simp at hfixed
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfixed
  simp [hpMap, hsMap, hrData, hne, h1, h2, h3, h4, h5, h6, h7, h8]

/-! ## Program blocks -/

def scanProg : Program Nat :=
  [ ⟨[scan, stick], [procStick, remStick], false⟩
  , ⟨[scan, sep], [procSep, remSep], false⟩
  , ⟨[scan, boundary], [restore, boundary], false⟩ ]

def remStickFinish : Program Nat :=
  [⟨[remStick, right], [shadowStick, right, back], false⟩]

def remSepFinish : Program Nat :=
  [⟨[remSep, right], [shadowSep, right, back], false⟩]

def remStickProg : Program Nat :=
  travelProg remStick remTravelLetters ++ remStickFinish

def remSepProg : Program Nat :=
  travelProg remSep remTravelLetters ++ remSepFinish

def backStopProg : Program Nat :=
  [ ⟨[procStick, back], [procStick, scan], false⟩
  , ⟨[procSep, back], [procSep, scan], false⟩ ]

def backProg : Program Nat :=
  travelLeftProg back backTravelLetters ++ backStopProg

def restoreFinish : Program Nat :=
  [⟨[left, restore], [left, done], false⟩]

def restoreProg : Program Nat :=
  transmuteLeftProg restore procLetters unproc ++ restoreFinish

def copyProg : Program Nat :=
  scanProg ++ remStickProg ++ remSepProg ++ backProg ++ restoreProg

/-! ## Closed marker-discipline facts -/

theorem scanProg_pinned : PinnedBy [scan] scanProg := by
  intro r hr
  simp [scanProg] at hr
  rcases hr with rfl | rfl | rfl
  all_goals exact ⟨scan, by simp, by simp⟩

theorem remStickProg_pinned : PinnedBy [remStick] remStickProg := by
  intro r hr
  simp [remStickProg, remStickFinish, travelProg, remTravelLetters] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨remStick, by simp, by simp⟩

theorem remSepProg_pinned : PinnedBy [remSep] remSepProg := by
  intro r hr
  simp [remSepProg, remSepFinish, travelProg, remTravelLetters] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨remSep, by simp, by simp⟩

theorem backProg_pinned : PinnedBy [back] backProg := by
  intro r hr
  simp [backProg, backStopProg, travelLeftProg, backTravelLetters] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨back, by simp, by simp⟩

theorem restoreProg_pinned : PinnedBy [restore] restoreProg := by
  intro r hr
  simp [restoreProg, restoreFinish, transmuteLeftProg, procLetters] at hr
  rcases hr with rfl | rfl | rfl
  all_goals exact ⟨restore, by simp, by simp⟩

theorem prefixBeforeRemStick_pinned : PinnedBy [scan] scanProg := scanProg_pinned

theorem prefixBeforeRemSep_pinned :
    PinnedBy [scan, remStick] (scanProg ++ remStickProg) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨M, hM, hMl⟩ := scanProg_pinned r hr
    exact ⟨M, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢; omega, hMl⟩
  · obtain ⟨M, hM, hMl⟩ := remStickProg_pinned r hr
    exact ⟨M, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢; omega, hMl⟩

theorem prefixBeforeBack_pinned :
    PinnedBy [scan, remStick, remSep]
      (scanProg ++ remStickProg ++ remSepProg) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨M, hM, hMl⟩ := scanProg_pinned r hr
      exact ⟨M, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢; omega, hMl⟩
    · obtain ⟨M, hM, hMl⟩ := remStickProg_pinned r hr
      exact ⟨M, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢; omega, hMl⟩
  · obtain ⟨M, hM, hMl⟩ := remSepProg_pinned r hr
    exact ⟨M, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢; omega, hMl⟩

theorem prefixBeforeRestore_pinned :
    PinnedBy [scan, remStick, remSep, back]
      (scanProg ++ remStickProg ++ remSepProg ++ backProg) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨M, hM, hMl⟩ := prefixBeforeBack_pinned r hr
    exact ⟨M, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢; omega, hMl⟩
  · obtain ⟨M, hM, hMl⟩ := backProg_pinned r hr
    exact ⟨M, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢; omega, hMl⟩

theorem remStick_rhs_avoids_scan : RhsAvoids [scan] remStickProg := by
  intro r hr M hM
  simp at hM
  subst M
  simp [remStickProg, remStickFinish, travelProg, remTravelLetters] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem remSep_rhs_avoids_prefix : RhsAvoids [scan, remStick] remSepProg := by
  intro r hr M hM
  simp [remSepProg, remSepFinish, travelProg, remTravelLetters] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at hM <;> rcases hM with rfl | rfl <;> decide

theorem backTravel_rhs_avoids_prefix :
    RhsAvoids [scan, remStick, remSep]
      (travelLeftProg back backTravelLetters) := by
  intro r hr M hM
  simp [travelLeftProg, backTravelLetters] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at hM <;> rcases hM with rfl | rfl | rfl <;> decide

theorem restore_rhs_avoids_prefix :
    RhsAvoids [scan, remStick, remSep, back] restoreProg := by
  intro r hr M hM
  simp [restoreProg, restoreFinish, transmuteLeftProg, procLetters] at hr
  rcases hr with rfl | rfl | rfl <;>
    simp at hM <;> rcases hM with rfl | rfl | rfl | rfl <;> decide

/-! ## Local phase runs -/

theorem scan_stick_step {L R : Word Nat} (hL : scan ∉ L) (hR : scan ∉ R) :
    step scanProg (L ++ scan :: stick :: R) =
      .next (L ++ procStick :: remStick :: R) := by
  simp only [scanProg, step]
  have hrw : rewriteFirst? [scan, stick] [procStick, remStick]
      (L ++ scan :: stick :: R) = some (L ++ procStick :: remStick :: R) := by
    rw [rewriteFirst?_skip _ _ L hL]
    rw [rewriteFirst?_anchor _ _ (by simp only [List.mem_cons, not_or]; exact ⟨by decide, hR⟩)]
    simp [startsWith, List.append_assoc]
  rw [hrw]
  rfl

theorem scan_sep_step {L R : Word Nat} (hL : scan ∉ L) (hR : scan ∉ R) :
    step scanProg (L ++ scan :: sep :: R) =
      .next (L ++ procSep :: remSep :: R) := by
  simp only [scanProg, step]
  have hrest : scan ∉ sep :: R := by simp only [List.mem_cons, not_or]; exact ⟨by decide, hR⟩
  have h0 : rewriteFirst? [scan, stick] [procStick, remStick]
      (L ++ scan :: sep :: R) = none := by
    rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
    simp [startsWith, stick, sep]
  rw [h0]
  have h1 : rewriteFirst? [scan, sep] [procSep, remSep]
      (L ++ scan :: sep :: R) = some (L ++ procSep :: remSep :: R) := by
    rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
    simp [startsWith, List.append_assoc]
  rw [h1]
  rfl

theorem scan_boundary_step {L R : Word Nat} (hL : scan ∉ L) (hR : scan ∉ R) :
    step scanProg (L ++ scan :: boundary :: R) =
      .next (L ++ restore :: boundary :: R) := by
  simp only [scanProg, step]
  have hrest : scan ∉ boundary :: R := by simp only [List.mem_cons, not_or]; exact ⟨by decide, hR⟩
  have h0 : rewriteFirst? [scan, stick] [procStick, remStick]
      (L ++ scan :: boundary :: R) = none := by
    rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
    simp [startsWith, stick, boundary]
  rw [h0]
  have h1 : rewriteFirst? [scan, sep] [procSep, remSep]
      (L ++ scan :: boundary :: R) = none := by
    rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
    simp [startsWith, sep, boundary]
  rw [h1]
  have h2 : rewriteFirst? [scan, boundary] [restore, boundary]
      (L ++ scan :: boundary :: R) = some (L ++ restore :: boundary :: R) := by
    rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ hrest]
    simp [startsWith, List.append_assoc]
  rw [h2]
  rfl

theorem travel_remStick_reaches (w L : Word Nat)
    (hL : remStick ∉ L) (hwM : remStick ∉ w)
    (hw : ∀ a ∈ w, a ∈ remTravelLetters) :
    Reaches remStickProg (L ++ remStick :: (w ++ [right]))
      (L ++ (w ++ [remStick, right])) := by
  have h := travel_reaches_gen (M := remStick) (T := remTravelLetters)
    w L [right] hL (by decide) hwM hw
  exact reaches_append_left (q := remStickFinish) h

theorem remStick_finish_step {L : Word Nat} (hL : remStick ∉ L) :
    step remStickProg (L ++ [remStick, right]) =
      .next (L ++ [shadowStick, right, back]) := by
  simp only [remStickProg]
  rw [step_append_right]
  · have hrw : rewriteFirst? [remStick, right] [shadowStick, right, back]
        (L ++ [remStick, right]) = some (L ++ [shadowStick, right, back]) := by
      rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ (by decide)]
      simp [startsWith]
    simp only [remStickFinish, step, hrw]
    rfl
  · rintro ⟨r, hr, w', hw'⟩
    simp [travelProg, remTravelLetters] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [rewriteFirst?_skip _ _ L hL,
        rewriteFirst?_anchor _ _ (by decide)] at hw' <;>
      simp [startsWith, stick, sep, boundary, shadowStick, shadowSep,
        remStick, right] at hw'

theorem remStick_phase_reaches (w L : Word Nat)
    (hL : remStick ∉ L) (hwM : remStick ∉ w)
    (hw : ∀ a ∈ w, a ∈ remTravelLetters) :
    Reaches remStickProg (L ++ remStick :: (w ++ [right]))
      (L ++ (w ++ [shadowStick, right, back])) := by
  have htravel := travel_remStick_reaches w L hL hwM hw
  have hfinish := remStick_finish_step (L := L ++ w) (by
    simp [hL, hwM])
  exact htravel.trans (by
    simpa [List.append_assoc] using Reaches.single hfinish)

theorem travel_remSep_reaches (w L : Word Nat)
    (hL : remSep ∉ L) (hwM : remSep ∉ w)
    (hw : ∀ a ∈ w, a ∈ remTravelLetters) :
    Reaches remSepProg (L ++ remSep :: (w ++ [right]))
      (L ++ (w ++ [remSep, right])) := by
  have h := travel_reaches_gen (M := remSep) (T := remTravelLetters)
    w L [right] hL (by decide) hwM hw
  exact reaches_append_left (q := remSepFinish) h

theorem remSep_finish_step {L : Word Nat} (hL : remSep ∉ L) :
    step remSepProg (L ++ [remSep, right]) =
      .next (L ++ [shadowSep, right, back]) := by
  simp only [remSepProg]
  rw [step_append_right]
  · have hrw : rewriteFirst? [remSep, right] [shadowSep, right, back]
        (L ++ [remSep, right]) = some (L ++ [shadowSep, right, back]) := by
      rw [rewriteFirst?_skip _ _ L hL, rewriteFirst?_anchor _ _ (by decide)]
      simp [startsWith]
    simp only [remSepFinish, step, hrw]
    rfl
  · rintro ⟨r, hr, w', hw'⟩
    simp [travelProg, remTravelLetters] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [rewriteFirst?_skip _ _ L hL,
        rewriteFirst?_anchor _ _ (by decide)] at hw' <;>
      simp [startsWith, stick, sep, boundary, shadowStick, shadowSep,
        remSep, right] at hw'

theorem remSep_phase_reaches (w L : Word Nat)
    (hL : remSep ∉ L) (hwM : remSep ∉ w)
    (hw : ∀ a ∈ w, a ∈ remTravelLetters) :
    Reaches remSepProg (L ++ remSep :: (w ++ [right]))
      (L ++ (w ++ [shadowSep, right, back])) := by
  have htravel := travel_remSep_reaches w L hL hwM hw
  have hfinish := remSep_finish_step (L := L ++ w) (by
    simp [hL, hwM])
  exact htravel.trans (by
    simpa [List.append_assoc] using Reaches.single hfinish)

theorem back_travel_reaches (w L : Word Nat)
    (hL : back ∉ L) (hwM : back ∉ w)
    (hw : ∀ a ∈ w, a ∈ backTravelLetters) :
    Reaches backProg (L ++ (w ++ [back])) (L ++ back :: w) := by
  have h := travelLeft_reaches (M := back) (T := backTravelLetters)
    (by decide) w L hL hwM hw
  exact reaches_append_left (q := backStopProg) h

theorem back_stop_stick_step {L R : Word Nat} (hL : back ∉ L) (hR : back ∉ R) :
    step backProg (L ++ procStick :: back :: R) =
      .next (L ++ procStick :: scan :: R) := by
  simp only [backProg]
  rw [step_append_right]
  · simp only [backStopProg, step]
    have h0 : rewriteFirst? [procStick, back] [procStick, scan]
        (L ++ procStick :: back :: R) = some (L ++ procStick :: scan :: R) := by
      simpa [startsWith, List.append_assoc] using
        (rewriteFirst?_pre1 (M := back) (a := procStick) (b := procStick)
          [] [procStick, scan] (by simp [back, procStick])
          (by simp [back, procStick]) L R hL hR)
    rw [h0]
    rfl
  · rintro ⟨r, hr, w', hw'⟩
    simp [travelLeftProg, backTravelLetters] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [rewriteFirst?_pre1 (M := back) (b := procStick)
        [] _ (by decide) (by decide) L R hL hR] at hw' <;>
      simp [startsWith, stick, sep, right, boundary, shadowStick, shadowSep,
        procStick] at hw'

theorem back_stop_sep_step {L R : Word Nat} (hL : back ∉ L) (hR : back ∉ R) :
    step backProg (L ++ procSep :: back :: R) =
      .next (L ++ procSep :: scan :: R) := by
  simp only [backProg]
  rw [step_append_right]
  · simp only [backStopProg, step]
    have h0 : rewriteFirst? [procStick, back] [procStick, scan]
        (L ++ procSep :: back :: R) = none := by
      simpa [procStick, procSep] using
        (rewriteFirst?_pre1 (M := back) (a := procStick) (b := procSep)
          [] [procStick, scan] (by simp [back, procStick])
          (by simp [back, procSep]) L R hL hR)
    rw [h0]
    have h1 : rewriteFirst? [procSep, back] [procSep, scan]
        (L ++ procSep :: back :: R) = some (L ++ procSep :: scan :: R) := by
      simpa [startsWith, List.append_assoc] using
        (rewriteFirst?_pre1 (M := back) (a := procSep) (b := procSep)
          [] [procSep, scan] (by simp [back, procSep])
          (by simp [back, procSep]) L R hL hR)
    rw [h1]
    rfl
  · rintro ⟨r, hr, w', hw'⟩
    simp [travelLeftProg, backTravelLetters] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [rewriteFirst?_pre1 (M := back) (b := procSep)
        [] _ (by decide) (by decide) L R hL hR] at hw' <;>
      simp [startsWith, stick, sep, right, boundary, shadowStick, shadowSep,
        procSep] at hw'

theorem restore_phase_reaches (w : Word Nat) (hw : DataWord w) :
    Reaches restoreProg
      (left :: (w.map proc ++ restore :: (boundary :: w.map shadow ++ [right])))
      (left :: done :: (w ++ boundary :: w.map shadow ++ [right])) := by
  have hp : ∀ a ∈ w.map proc, a ∈ procLetters := proc_map_letters hw
  have htrans := transmuteLeft_reaches (M := restore) (T := procLetters)
    (σ := unproc) (by simp [procLetters, restore, procStick, procSep])
    (by intro a ha; simp [procLetters] at ha; rcases ha with rfl | rfl <;>
      decide)
    (w.map proc) [left] (boundary :: w.map shadow ++ [right])
    (by simp [left, restore])
    (by
      intro h
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at h
      rcases h with (h | h) | h
      · exact absurd h (by decide)
      · exact not_mem_shadowMap hw (by decide) (by decide) h
      · exact absurd h (by decide))
    (not_mem_procMap hw (by decide) (by decide))
    hp
  have htrans' : Reaches restoreProg
      (left :: (w.map proc ++ restore :: (boundary :: w.map shadow ++ [right])))
      (left :: restore :: ((w.map proc).map unproc ++
        boundary :: w.map shadow ++ [right])) := by
    simp only [restoreProg]
    have h := reaches_append_left (q := restoreFinish) htrans
    simpa [List.append_assoc] using h
  have hfinish : step restoreProg
      (left :: restore :: (w ++ boundary :: w.map shadow ++ [right])) =
      .next (left :: done :: (w ++ boundary :: w.map shadow ++ [right])) := by
    simp only [restoreProg]
    rw [step_append_right]
    · simp [restoreFinish, step, rewriteFirst?, startsWith, left, restore, done]
    · apply not_applies_of_not_mem
      intro r hr
      simp [transmuteLeftProg, procLetters] at hr
      have hword : ∀ x : Nat, x = procStick ∨ x = procSep →
          x ∉ left :: restore :: (w ++ boundary :: w.map shadow ++ [right]) := by
        intro x hx h
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false, or_assoc] at h
        rcases h with h | h | h | h | h | h
        · rcases hx with rfl | rfl <;> exact absurd h (by decide)
        · rcases hx with rfl | rfl <;> exact absurd h (by decide)
        · rcases hw x h with rfl | rfl <;>
            rcases hx with h' | h' <;> exact absurd h' (by decide)
        · rcases hx with rfl | rfl <;> exact absurd h (by decide)
        · rcases hx with rfl | rfl <;>
            exact not_mem_shadowMap hw (by decide) (by decide) h
        · rcases hx with rfl | rfl <;> exact absurd h (by decide)
      rcases hr with rfl | rfl
      · exact ⟨procStick, by simp, hword procStick (Or.inl rfl)⟩
      · exact ⟨procSep, by simp, hword procSep (Or.inr rfl)⟩
  rw [map_unproc_proc hw] at htrans'
  exact htrans'.trans (Reaches.single hfinish)

/-! ## Full copy invariant and correctness -/

/-- One full scan/copy/back cycle extends the processed pfx by one data
letter and returns control to `scan`. -/
theorem copy_cycle {a : Nat} (ha : a = stick ∨ a = sep)
    (pfx rest : Word Nat) (hp : DataWord pfx) (hr : DataWord rest) :
    Reaches copyProg
      (left :: (pfx.map proc ++ scan ::
        (a :: rest ++ boundary :: pfx.map shadow ++ [right])))
      (left :: ((pfx ++ [a]).map proc ++ scan ::
        (rest ++ boundary :: (pfx ++ [a]).map shadow ++ [right]))) := by
  have hprefixScan : scan ∉ left :: pfx.map proc := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, not_mem_procMap hp (by decide) (by decide)⟩
  have hrestScan : scan ∉ rest ++ boundary :: pfx.map shadow ++ [right] := by
    intro h
    simp only [List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with h | (h | h) | h
    · exact not_mem_dataWord (by decide) (by decide) hr h
    · exact absurd h (by decide)
    · exact not_mem_shadowMap hp (by decide) (by decide) h
    · exact absurd h (by decide)
  rcases ha with rfl | rfl
  · have hsLocal := scan_stick_step
      (L := left :: pfx.map proc)
      (R := rest ++ boundary :: pfx.map shadow ++ [right])
      hprefixScan hrestScan
    have hs : step copyProg
        (left :: (pfx.map proc ++ scan ::
          (stick :: rest ++ boundary :: pfx.map shadow ++ [right]))) =
        .next (left :: (pfx.map proc ++ procStick :: remStick ::
          (rest ++ boundary :: pfx.map shadow ++ [right]))) := by
      have happ : Applies scanProg
          (left :: (pfx.map proc ++ scan ::
            (stick :: rest ++ boundary :: pfx.map shadow ++ [right]))) :=
        applies_of_step_next (by simpa [List.append_assoc] using hsLocal)
      rw [copyProg,
        step_append_left (applies_append.mpr (Or.inl (applies_append.mpr
          (Or.inl (applies_append.mpr (Or.inl happ)))))),
        step_append_left (applies_append.mpr (Or.inl (applies_append.mpr
          (Or.inl happ)))),
        step_append_left (applies_append.mpr (Or.inl happ)),
        step_append_left happ]
      simpa [List.append_assoc] using hsLocal
    refine Reaches.head hs ?_
    let travelWord := rest ++ boundary :: pfx.map shadow
    have hTravelLetters : ∀ b ∈ travelWord, b ∈ remTravelLetters := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · have hbd := hr b hb
        rcases hbd with rfl | rfl <;> simp [remTravelLetters]
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · decide
        · exact shadow_map_remTravel hp b hb
    have hRemLocal := remStick_phase_reaches travelWord
      (left :: (pfx.map proc ++ [procStick]))
      (by
        intro h
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at h
        rcases h with h | h | h
        · exact absurd h (by decide)
        · exact not_mem_procMap hp (by decide) (by decide) h
        · exact absurd h (by decide))
      (by
        intro h
        simp only [travelWord, List.mem_append, List.mem_cons] at h
        rcases h with h | h | h
        · exact not_mem_dataWord (by decide) (by decide) hr h
        · exact absurd h (by decide)
        · exact not_mem_shadowMap hp (by decide) (by decide) h)
      hTravelLetters
    have hRem : Reaches copyProg
        (left :: (pfx.map proc ++ procStick :: remStick ::
          (travelWord ++ [right])))
        (left :: (pfx.map proc ++ procStick ::
          (travelWord ++ [shadowStick, right, back]))) := by
      have hpfx := scanProg_pinned
      have hu : ∀ M ∈ [scan], M ∉
          (left :: (pfx.map proc ++ procStick :: remStick ::
            (travelWord ++ [right]))) := by
        intro M hM
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        subst hM
        intro h
        simp only [travelWord, List.append_assoc, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | (h | h) | h
        · exact absurd h (by decide)
        · exact not_mem_procMap hp (by decide) (by decide) h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact not_mem_dataWord (by decide) (by decide) hr h
        · exact absurd h (by decide)
        · exact not_mem_shadowMap hp (by decide) (by decide) h
        · exact absurd h (by decide)
      exact reaches_append_left (q := remSepProg ++ backProg ++ restoreProg)
        (reaches_append_right_of_pinnedBy hpfx hu remStick_rhs_avoids_scan
          (by simpa [List.append_assoc] using hRemLocal))
    simp only [travelWord] at hRem
    refine hRem.trans ?_
    let backWord := rest ++ boundary :: pfx.map shadow ++ [shadowStick, right]
    have hEarlyBW : ∀ M ∈ [scan, remStick, remSep], M ∉ backWord := by
      intro M hM h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      simp only [backWord, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases hM with rfl | rfl | rfl <;>
        rcases h with (h | h | h) | (h | h) <;>
        first
          | exact not_mem_dataWord (by decide) (by decide) hr h
          | exact not_mem_shadowMap hp (by decide) (by decide) h
          | exact absurd h (by decide)
    have hBackLetters : ∀ b ∈ backWord, b ∈ backTravelLetters := by
      intro b hb
      simp only [backWord, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rcases hb with (hb | rfl | hb) | (rfl | rfl)
      · rcases hr b hb with rfl | rfl <;> decide
      · decide
      · rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        rcases hp c hc with rfl | rfl <;> decide
      · decide
      · decide
    have hBackNotMem : back ∉ backWord := by
      intro h
      simp only [backWord, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with (h | h | h) | (h | h)
      · exact not_mem_dataWord (by decide) (by decide) hr h
      · exact absurd h (by decide)
      · exact not_mem_shadowMap hp (by decide) (by decide) h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have hTravelOnly := travelLeft_reaches (M := back) (T := backTravelLetters)
      (by decide) backWord (left :: pfx.map proc ++ [procStick])
      (by
        intro h
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at h
        rcases h with (h | h) | h
        · exact absurd h (by decide)
        · exact not_mem_procMap hp (by decide) (by decide) h
        · exact absurd h (by decide))
      hBackNotMem
      hBackLetters
    have hBackTravel : Reaches copyProg
        (left :: (pfx.map proc ++ procStick ::
          (backWord ++ [back])))
        (left :: (pfx.map proc ++ procStick :: back :: backWord)) := by
      have hpfx := prefixBeforeBack_pinned
      have hu : ∀ M ∈ [scan, remStick, remSep], M ∉
          ((left :: pfx.map proc ++ [procStick]) ++ (backWord ++ [back])) := by
        intro M hM h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        simp only [List.cons_append, List.nil_append, List.append_assoc,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · rcases hM with rfl | rfl | rfl <;>
            exact not_mem_procMap hp (by decide) (by decide) h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · exact hEarlyBW M (by simpa using hM) h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
      have h1 := reaches_append_right_of_pinnedBy hpfx hu
        backTravel_rhs_avoids_prefix hTravelOnly
      have h2 := reaches_append_left (q := restoreProg)
        (reaches_append_left (q := backStopProg) h1)
      simp only [copyProg, backProg, List.append_assoc, List.cons_append,
        List.nil_append] at h2 ⊢
      exact h2
    rw [show (rest ++ boundary :: pfx.map shadow ++ [shadowStick, right, back])
        = backWord ++ [back] from by simp [backWord, List.append_assoc]]
    refine hBackTravel.trans ?_
    have hStopLocal := back_stop_stick_step
      (L := left :: pfx.map proc)
      (R := backWord)
      (by
        intro h
        simp only [List.mem_cons] at h
        rcases h with h | h
        · exact absurd h (by decide)
        · exact not_mem_procMap hp (by decide) (by decide) h)
      hBackNotMem
    have hStop : step copyProg
        (left :: (pfx.map proc ++ procStick :: back :: backWord)) =
        .next (left :: (pfx.map proc ++ procStick :: scan :: backWord)) := by
      simp only [copyProg]
      refine step_middle_of_pinnedBy prefixBeforeBack_pinned ?_ ?_
      · intro M hM h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at h
        rcases h with h | h | h | h | h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · rcases hM with rfl | rfl | rfl <;>
            exact not_mem_procMap hp (by decide) (by decide) h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · exact hEarlyBW M (by simpa using hM) h
      · simpa [List.cons_append] using hStopLocal
    refine (Reaches.single hStop).trans ?_
    have hfin : Reaches copyProg
        (left :: (pfx.map proc ++ procStick :: scan :: backWord))
        (left :: (pfx.map proc ++ procStick :: scan :: backWord)) := .refl _
    simpa [backWord, List.map_append, List.append_assoc] using hfin
  · have hsLocal := scan_sep_step
      (L := left :: pfx.map proc)
      (R := rest ++ boundary :: pfx.map shadow ++ [right])
      hprefixScan hrestScan
    have hs : step copyProg
        (left :: (pfx.map proc ++ scan ::
          (sep :: rest ++ boundary :: pfx.map shadow ++ [right]))) =
        .next (left :: (pfx.map proc ++ procSep :: remSep ::
          (rest ++ boundary :: pfx.map shadow ++ [right]))) := by
      have happ : Applies scanProg
          (left :: (pfx.map proc ++ scan ::
            (sep :: rest ++ boundary :: pfx.map shadow ++ [right]))) :=
        applies_of_step_next (by simpa [List.append_assoc] using hsLocal)
      rw [copyProg,
        step_append_left (applies_append.mpr (Or.inl (applies_append.mpr
          (Or.inl (applies_append.mpr (Or.inl happ)))))),
        step_append_left (applies_append.mpr (Or.inl (applies_append.mpr
          (Or.inl happ)))),
        step_append_left (applies_append.mpr (Or.inl happ)),
        step_append_left happ]
      simpa [List.append_assoc] using hsLocal
    refine Reaches.head hs ?_
    let travelWord := rest ++ boundary :: pfx.map shadow
    have hTravelLetters : ∀ b ∈ travelWord, b ∈ remTravelLetters := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · have hbd := hr b hb
        rcases hbd with rfl | rfl <;> simp [remTravelLetters]
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · decide
        · exact shadow_map_remTravel hp b hb
    have hRemLocal := remSep_phase_reaches travelWord
      (left :: (pfx.map proc ++ [procSep]))
      (by
        intro h
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at h
        rcases h with h | h | h
        · exact absurd h (by decide)
        · exact not_mem_procMap hp (by decide) (by decide) h
        · exact absurd h (by decide))
      (by
        intro h
        simp only [travelWord, List.mem_append, List.mem_cons] at h
        rcases h with h | h | h
        · exact not_mem_dataWord (by decide) (by decide) hr h
        · exact absurd h (by decide)
        · exact not_mem_shadowMap hp (by decide) (by decide) h)
      hTravelLetters
    have hRem : Reaches copyProg
        (left :: (pfx.map proc ++ procSep :: remSep ::
          (travelWord ++ [right])))
        (left :: (pfx.map proc ++ procSep ::
          (travelWord ++ [shadowSep, right, back]))) := by
      have hu : ∀ M ∈ [scan, remStick], M ∉
          (left :: (pfx.map proc ++ procSep :: remSep ::
            (travelWord ++ [right]))) := by
        intro M hM
        have hM' : M ∈ scanRemPhases := by simpa [scanRemPhases] using hM
        simpa [travelWord, List.append_assoc] using
          (scanRem_not_mem_remSepScaffold (M := M) hM' hp hr)
      exact reaches_append_left (q := backProg ++ restoreProg)
        (reaches_append_right_of_pinnedBy prefixBeforeRemSep_pinned hu
          remSep_rhs_avoids_prefix (by simpa [List.append_assoc] using hRemLocal))
    simp only [travelWord] at hRem
    refine hRem.trans ?_
    let backWord := rest ++ boundary :: pfx.map shadow ++ [shadowSep, right]
    have hEarlyBW : ∀ M ∈ [scan, remStick, remSep], M ∉ backWord := by
      intro M hM h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      simp only [backWord, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases hM with rfl | rfl | rfl <;>
        rcases h with (h | h | h) | (h | h) <;>
        first
          | exact not_mem_dataWord (by decide) (by decide) hr h
          | exact not_mem_shadowMap hp (by decide) (by decide) h
          | exact absurd h (by decide)
    have hBackLetters : ∀ b ∈ backWord, b ∈ backTravelLetters := by
      intro b hb
      simp only [backWord, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rcases hb with (hb | rfl | hb) | (rfl | rfl)
      · rcases hr b hb with rfl | rfl <;> decide
      · decide
      · rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        rcases hp c hc with rfl | rfl <;> decide
      · decide
      · decide
    have hBackNotMem : back ∉ backWord := by
      intro h
      simp only [backWord, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with (h | h | h) | (h | h)
      · exact not_mem_dataWord (by decide) (by decide) hr h
      · exact absurd h (by decide)
      · exact not_mem_shadowMap hp (by decide) (by decide) h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have hTravelOnly := travelLeft_reaches (M := back) (T := backTravelLetters)
      (by decide) backWord (left :: pfx.map proc ++ [procSep])
      (by
        intro h
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at h
        rcases h with (h | h) | h
        · exact absurd h (by decide)
        · exact not_mem_procMap hp (by decide) (by decide) h
        · exact absurd h (by decide))
      hBackNotMem
      hBackLetters
    have hBackTravel : Reaches copyProg
        (left :: (pfx.map proc ++ procSep ::
          (backWord ++ [back])))
        (left :: (pfx.map proc ++ procSep :: back :: backWord)) := by
      have hpfx := prefixBeforeBack_pinned
      have hu : ∀ M ∈ [scan, remStick, remSep], M ∉
          ((left :: pfx.map proc ++ [procSep]) ++ (backWord ++ [back])) := by
        intro M hM h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        simp only [List.cons_append, List.nil_append, List.append_assoc,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · rcases hM with rfl | rfl | rfl <;>
            exact not_mem_procMap hp (by decide) (by decide) h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · exact hEarlyBW M (by simpa using hM) h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
      have h1 := reaches_append_right_of_pinnedBy hpfx hu
        backTravel_rhs_avoids_prefix hTravelOnly
      have h2 := reaches_append_left (q := restoreProg)
        (reaches_append_left (q := backStopProg) h1)
      simp only [copyProg, backProg, List.append_assoc, List.cons_append,
        List.nil_append] at h2 ⊢
      exact h2
    rw [show (rest ++ boundary :: pfx.map shadow ++ [shadowSep, right, back])
        = backWord ++ [back] from by simp [backWord, List.append_assoc]]
    refine hBackTravel.trans ?_
    have hStopLocal := back_stop_sep_step
      (L := left :: pfx.map proc)
      (R := backWord)
      (by
        intro h
        simp only [List.mem_cons] at h
        rcases h with h | h
        · exact absurd h (by decide)
        · exact not_mem_procMap hp (by decide) (by decide) h)
      hBackNotMem
    have hStop : step copyProg
        (left :: (pfx.map proc ++ procSep :: back :: backWord)) =
        .next (left :: (pfx.map proc ++ procSep :: scan :: backWord)) := by
      simp only [copyProg]
      refine step_middle_of_pinnedBy prefixBeforeBack_pinned ?_ ?_
      · intro M hM h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at h
        rcases h with h | h | h | h | h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · rcases hM with rfl | rfl | rfl <;>
            exact not_mem_procMap hp (by decide) (by decide) h
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · rcases hM with rfl | rfl | rfl <;> exact absurd h (by decide)
        · exact hEarlyBW M (by simpa using hM) h
      · simpa [List.cons_append] using hStopLocal
    refine (Reaches.single hStop).trans ?_
    have hfin : Reaches copyProg
        (left :: (pfx.map proc ++ procSep :: scan :: backWord))
        (left :: (pfx.map proc ++ procSep :: scan :: backWord)) := .refl _
    simpa [backWord, List.map_append, List.append_assoc] using hfin

/-- Iterating `copy_cycle` over the unprocessed suffix establishes the final
restore configuration. -/
theorem copy_scan_all (pfx rest : Word Nat) (hp : DataWord pfx)
    (hr : DataWord rest) :
    Reaches copyProg
      (left :: (pfx.map proc ++ scan ::
        (rest ++ boundary :: pfx.map shadow ++ [right])))
      (left :: ((pfx ++ rest).map proc ++ restore ::
        (boundary :: (pfx ++ rest).map shadow ++ [right]))) := by
  induction rest generalizing pfx with
  | nil =>
      have hsLocal := scan_boundary_step
        (L := left :: pfx.map proc)
        (R := pfx.map shadow ++ [right])
        (by
          intro h
          simp only [List.mem_cons] at h
          rcases h with h | h
          · exact absurd h (by decide)
          · exact not_mem_procMap hp (by decide) (by decide) h)
        (by
          intro h
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at h
          rcases h with h | h
          · exact not_mem_shadowMap hp (by decide) (by decide) h
          · exact absurd h (by decide))
      have happ : Applies scanProg
          (left :: (pfx.map proc ++ scan ::
            (boundary :: pfx.map shadow ++ [right]))) :=
        applies_of_step_next (by simpa [List.append_assoc] using hsLocal)
      have hs : step copyProg
          (left :: (pfx.map proc ++ scan ::
            (boundary :: pfx.map shadow ++ [right]))) =
          .next (left :: (pfx.map proc ++ restore ::
            (boundary :: pfx.map shadow ++ [right]))) := by
        rw [copyProg,
          step_append_left (applies_append.mpr (Or.inl (applies_append.mpr
            (Or.inl (applies_append.mpr (Or.inl happ)))))),
          step_append_left (applies_append.mpr (Or.inl (applies_append.mpr
            (Or.inl happ)))),
          step_append_left (applies_append.mpr (Or.inl happ)),
          step_append_left happ]
        simpa [List.append_assoc] using hsLocal
      simpa using Reaches.single hs
  | cons a rest ih =>
      have ha : a = stick ∨ a = sep := hr a (by simp)
      have hr' : DataWord rest := fun b hb => hr b (by simp [hb])
      have hcycle := copy_cycle ha pfx rest hp hr'
      have hnext := ih (pfx ++ [a]) (by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hp b hb
        · simp at hb
          subst b
          exact ha) hr'
      exact hcycle.trans (by simpa [List.append_assoc] using hnext)

/-- **Copy primitive correctness.** -/
theorem copy_reaches (w : Word Nat) (hw : DataWord w) :
    Reaches copyProg
      ([left, scan] ++ w ++ [boundary, right])
      ([left, done] ++ w ++ [boundary] ++ w.map shadow ++ [right]) := by
  have hscan := copy_scan_all [] w dataWord_nil hw
  have hrestore := restore_phase_reaches w hw
  simp only [List.nil_append, List.map_nil] at hscan
  have pin4 : PinnedBy [scan, remStick, remSep, back]
      (scanProg ++ remStickProg ++ remSepProg ++ backProg) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨M, hM, hMl⟩ := prefixBeforeBack_pinned r hr
      refine ⟨M, ?_, hMl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM ⊢
      omega
    · refine ⟨back, by simp, ?_⟩
      simp [backProg, travelLeftProg, backTravelLetters, backStopProg] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have avoid4 : RhsAvoids [scan, remStick, remSep, back] restoreProg := by
    intro r hr M hM
    simp [restoreProg, transmuteLeftProg, procLetters, restoreFinish] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hr with rfl | rfl | rfl <;>
      rcases hM with rfl | rfl | rfl | rfl <;> decide
  have hu4 : ∀ M ∈ [scan, remStick, remSep, back], M ∉
      (left :: (w.map proc ++ restore ::
        (boundary :: w.map shadow ++ [right]))) := by
    intro M hM h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h | (h | h) | h
    · rcases hM with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
    · rcases hM with rfl | rfl | rfl | rfl <;>
        exact not_mem_procMap hw (by decide) (by decide) h
    · rcases hM with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
    · rcases hM with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
    · rcases hM with rfl | rfl | rfl | rfl <;>
        exact not_mem_shadowMap hw (by decide) (by decide) h
    · rcases hM with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  have hrestore' := reaches_append_right_of_pinnedBy pin4 hu4 avoid4 hrestore
  have hrestore'' : Reaches copyProg
      (left :: (w.map proc ++ restore ::
        (boundary :: w.map shadow ++ [right])))
      (left :: done :: (w ++ boundary :: w.map shadow ++ [right])) := by
    simp only [copyProg]
    exact hrestore'
  simpa [List.append_assoc] using hscan.trans hrestore''

end ComputabilityEquivalence.MarkovCompiler.Copy
