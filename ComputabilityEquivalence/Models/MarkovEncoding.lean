import ComputabilityEquivalence.Models.Markov

/-!
# Word encoding of `List Nat`

The data representation used by the compiler direction
(`docs/ARCHITECTURE.md`): each entry `n` becomes `n` copies of a
`stick` letter followed by one `sep` letter.  Termination by `sep`
disambiguates `[]` from `[0]`.  Injectivity is obtained through an explicit
greedy decoder.
-/

namespace ComputabilityEquivalence.Markov

variable {α : Type}

/-- `sep`-terminated unary encoding: `[2,0,1] ↦ [s,s,‖,‖,s,‖]`. -/
def encList (stick sep : α) : List Nat → Word α
  | [] => []
  | n :: l => List.replicate n stick ++ sep :: encList stick sep l

/-- Greedy parser inverse to `encList`; `none` on malformed words
(trailing sticks or foreign letters). -/
def decodeList [DecidableEq α] (stick sep : α) : Word α → Option (List Nat)
  | [] => some []
  | x :: w =>
    if x = sep then (decodeList stick sep w).map (0 :: ·)
    else if x = stick then
      (decodeList stick sep w).bind fun l =>
        match l with
        | [] => none
        | n :: l' => some ((n + 1) :: l')
    else none

theorem decodeList_replicate [DecidableEq α] {stick sep : α}
    (hne : stick ≠ sep) :
    ∀ (n : Nat) (w : Word α) (m : Nat) (l : List Nat),
      decodeList stick sep w = some (m :: l) →
      decodeList stick sep (List.replicate n stick ++ w)
        = some ((n + m) :: l)
  | 0, w, m, l, hw => by simpa using hw
  | n + 1, w, m, l, hw => by
    have ih := decodeList_replicate hne n w m l hw
    have harith : n + 1 + m = (n + m) + 1 := by omega
    rw [List.replicate_succ, List.cons_append, harith]
    simp [decodeList, hne, ih]

theorem decodeList_encList [DecidableEq α] {stick sep : α}
    (hne : stick ≠ sep) :
    ∀ l : List Nat, decodeList stick sep (encList stick sep l) = some l
  | [] => rfl
  | n :: l => by
    have hd : decodeList stick sep (sep :: encList stick sep l)
        = some (0 :: l) := by
      simp [decodeList, decodeList_encList hne l]
    have hrep := decodeList_replicate hne n (sep :: encList stick sep l) 0 l hd
    simpa [encList] using hrep

theorem encList_injective [DecidableEq α] {stick sep : α}
    (hne : stick ≠ sep) {l₁ l₂ : List Nat}
    (h : encList stick sep l₁ = encList stick sep l₂) : l₁ = l₂ := by
  have h₁ := decodeList_encList hne l₁
  rw [h, decodeList_encList hne l₂] at h₁
  exact (Option.some.inj h₁).symm

/-- Every letter of an encoded list is `stick` or `sep`. -/
theorem mem_encList {stick sep x : α} :
    ∀ {l : List Nat}, x ∈ encList stick sep l → x = stick ∨ x = sep
  | [], h => (List.not_mem_nil h).elim
  | n :: l, h => by
    simp only [encList, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr h
    · exact mem_encList h

end ComputabilityEquivalence.Markov
