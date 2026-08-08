import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Num.Lemmas

/-!
# Decoding `PartrecToTM2.trList`'s binary numeral encoding

`Turing.PartrecToTM2.trNat : ℕ → List Γ'` encodes a natural number as a little-endian list of
`Γ'.bit0`/`Γ'.bit1` tokens (no trailing `bit0`), and `Turing.PartrecToTM2.trList : List ℕ →
List Γ'` concatenates such encodings separated by `Γ'.cons`. Mathlib never proves these
injective or decodes them anywhere: they are used only in the forward direction, to support
`PartrecToTM2.tr`'s own correctness proof. This file supplies the missing decoder and its
roundtrip correctness fact (`decodeList (trList v) = some v`), the first piece of the output-decode
step of the machine-simulation route.

`decodeList` is a single structurally-recursive pass — it only ever calls itself on the list
tail, so no separate termination argument is needed. Reading the token list left to right
(= least-significant-bit first, per `trNat`'s own convention), a `bit0`/`bit1` token updates the
*front* entry of whatever the rest of the list decodes to (computed first, since recursion hits
the tail before returning), and a `cons` token starts a fresh entry (initially `0`) in front of
that. The roundtrip proof never unpacks `trNat`'s underlying `Num`/`PosNum` representation by
hand: it goes through ordinary `Num`/`PosNum` induction using Mathlib's own
`cast_bit0`/`cast_bit1`/`cast_pos`/`to_of_nat` cast lemmas (`Mathlib.Data.Num.Lemmas`).

Note `decodeList` is deliberately **not** required to behave sensibly on arbitrary
(non-canonical) input lists — e.g. it silently discards a pending numeral not closed off by a
`cons`, and a `consₗ` token anywhere aborts to `none`. The only fact needed, and proved here, is
that it correctly inverts the actual images of `trList`.
-/

namespace ComputabilityEquivalence

open Turing PartrecToTM2

/-- Decode a `trList`-encoded tape back into the list of naturals it represents. Reads the token
list from the front: `bit0`/`bit1` update the front (currently-being-built) entry of the
recursively-decoded rest of the list, and `cons` starts a fresh (initially `0`) entry. -/
def decodeList : List Γ' → Option (List ℕ)
  | [] => some []
  | Γ'.bit0 :: rest =>
      (decodeList rest).map fun
        | [] => []
        | v :: vs => (2 * v) :: vs
  | Γ'.bit1 :: rest =>
      (decodeList rest).map fun
        | [] => []
        | v :: vs => (2 * v + 1) :: vs
  | Γ'.cons :: rest => (decodeList rest).map (0 :: ·)
  | Γ'.consₗ :: _ => none

/-- **Key induction step.** Prepending a positive numeral's token block `trPosNum p` in front of
a tape whose decode is `some (0 :: ns)` (a *pending* zero entry, ready to be built up — exactly
the shape the `cons` clause of `decodeList` produces) turns that pending entry into `(p : ℕ)`,
leaving the rest `ns` untouched. -/
theorem decodeList_trPosNum_append :
    ∀ (p : PosNum) (rest : List Γ') (ns : List ℕ), decodeList rest = some (0 :: ns) →
      decodeList (trPosNum p ++ rest) = some ((p : ℕ) :: ns)
  | PosNum.one, rest, ns, h => by
      have step : decodeList (trPosNum PosNum.one ++ rest) = decodeList (Γ'.bit1 :: rest) := rfl
      rw [step]
      simp [decodeList, h, PosNum.cast_one']
  | PosNum.bit0 q, rest, ns, h => by
      have step : decodeList (trPosNum (PosNum.bit0 q) ++ rest)
          = (decodeList (trPosNum q ++ rest)).map fun
              | ([] : List ℕ) => ([] : List ℕ)
              | v :: vs => (2 * v) :: vs := rfl
      rw [step, decodeList_trPosNum_append q rest ns h]
      simp [PosNum.cast_bit0, two_mul]
  | PosNum.bit1 q, rest, ns, h => by
      have step : decodeList (trPosNum (PosNum.bit1 q) ++ rest)
          = (decodeList (trPosNum q ++ rest)).map fun
              | ([] : List ℕ) => ([] : List ℕ)
              | v :: vs => (2 * v + 1) :: vs := rfl
      rw [step, decodeList_trPosNum_append q rest ns h]
      simp [PosNum.cast_bit1, two_mul]

/-- **Roundtrip correctness.** `decodeList` inverts `trList` exactly. -/
theorem decodeList_trList : ∀ v : List ℕ, decodeList (trList v) = some v
  | [] => rfl
  | n :: ns => by
      have ih := decodeList_trList ns
      have hcons : decodeList (Γ'.cons :: trList ns) = some (0 :: ns) := by
        simp [decodeList, ih]
      have step : decodeList (trList (n :: ns)) = decodeList (trNat n ++ Γ'.cons :: trList ns) :=
        rfl
      rw [step]
      cases hcast : (n : Num) with
      | zero =>
        have h0 : n = 0 := by
          have hc := congrArg (fun m : Num => (m : ℕ)) hcast
          simpa [Num.to_of_nat, Num.cast_zero'] using hc
        subst h0
        have htr : trNat 0 = ([] : List Γ') := rfl
        rw [htr, List.nil_append]
        simpa using hcons
      | pos p =>
        have hp : n = (p : ℕ) := by
          have hc := congrArg (fun m : Num => (m : ℕ)) hcast
          simpa [Num.to_of_nat, Num.cast_pos] using hc
        have htr : trNat n = trPosNum p := by
          show trNum (n : Num) = trPosNum p
          rw [hcast]
          rfl
        rw [htr, decodeList_trPosNum_append p (Γ'.cons :: trList ns) ns hcons, hp]

/-- Specialised to a singleton list — the shape `markov_outputs_of_partrec` actually produces
(`S K'.main = PartrecToTM2.trList [m]`). -/
theorem decodeList_trList_singleton (m : ℕ) : decodeList (trList [m]) = some [m] :=
  decodeList_trList [m]

/-! ## The unary-friendly corner of the encoding

`trNat 0 = []`, so a list of `n` zeros encodes to exactly `n` `cons` tokens and **no
`bit0`/`bit1` tokens at all**.  This is the foundation of the "replicate trick" for the I/O
bridge: if the compiled `ToPartrec.Code` is arranged to consume and
produce `List.replicate · 0` values instead of `[n]`, the machine chain's tape encodings of the
input and output values are already **unary in the single letter `Γ'.cons`** — no binary
arithmetic ever needs to be performed by a Markov program. -/

/-- A list of `n` zeros encodes as `n` copies of `Γ'.cons` — unary. -/
theorem trList_replicate_zero : ∀ n : ℕ, trList (List.replicate n 0) = List.replicate n Γ'.cons
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, List.replicate_succ]
      show trNat 0 ++ Γ'.cons :: trList (List.replicate n 0)
          = Γ'.cons :: List.replicate n Γ'.cons
      rw [trNat_zero, List.nil_append, trList_replicate_zero n]

/-- The decoder reads `n` copies of `Γ'.cons` back as `n` zeros. -/
theorem decodeList_replicate_cons (n : ℕ) :
    decodeList (List.replicate n Γ'.cons) = some (List.replicate n 0) := by
  rw [← trList_replicate_zero]
  exact decodeList_trList _

/-- A list of `n` ones encodes as `n` copies of the two-letter block `[Γ'.bit1, Γ'.cons]` —
unary in blocks.  (Ones rather than zeros are what `lengthOnesCode`
(`Models/ReplicateCode.lean`) needs on the *input* side, since `ToPartrec.Code`'s only
branching primitive cannot distinguish an empty list from a list of zeros.) -/
theorem trList_replicate_one :
    ∀ n : ℕ, trList (List.replicate n 1) = (List.replicate n [Γ'.bit1, Γ'.cons]).flatten
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, List.replicate_succ, List.flatten_cons]
      show trNat 1 ++ Γ'.cons :: trList (List.replicate n 1)
          = [Γ'.bit1, Γ'.cons] ++ (List.replicate n [Γ'.bit1, Γ'.cons]).flatten
      have h1 : trNat 1 = [Γ'.bit1] := by rw [trNat, Nat.cast_one]; rfl
      rw [h1, trList_replicate_one n]
      rfl

end ComputabilityEquivalence
