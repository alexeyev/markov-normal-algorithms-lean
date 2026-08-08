/-!
# Markov normal algorithms

Literal ordered string-rewriting semantics:
* choose the first rule in program order whose left side occurs;
* in that rule, replace the leftmost occurrence;
* a terminal rule halts immediately after its rewrite;
* if no rule applies, the algorithm halts with the current word.
-/

namespace ComputabilityEquivalence.Markov

abbrev Word (α : Type) := List α

structure Rule (α : Type) where
  lhs : Word α
  rhs : Word α
  terminal : Bool
  deriving Repr

abbrev Program (α : Type) := List (Rule α)

/-- Boolean prefix test, kept local so the rewriting semantics is explicit. -/
def startsWith [DecidableEq α] : Word α → Word α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && startsWith as bs

/-- Replace the leftmost occurrence of `lhs`. -/
def rewriteFirst? [DecidableEq α] (lhs rhs : Word α) : Word α → Option (Word α)
  | [] =>
      match lhs with
      | [] => some rhs
      | _ :: _ => none
  | w@(a :: tail) =>
      if startsWith lhs w = true then
        some (rhs ++ w.drop lhs.length)
      else
        match rewriteFirst? lhs rhs tail with
        | none => none
        | some tail' => some (a :: tail')

inductive StepResult (α : Type) where
  | next (word : Word α)
  | halt (word : Word α)
  deriving Repr

/-- Apply the first applicable rule in program order. -/
def step [DecidableEq α] : Program α → Word α → StepResult α
  | [], w => .halt w
  | rule :: rules, w =>
      match rewriteFirst? rule.lhs rule.rhs w with
      | none => step rules w
      | some w' => if rule.terminal = true then .halt w' else .next w'

/-- Fuelled execution of a normal algorithm. -/
def run [DecidableEq α] : Nat → Program α → Word α → Option (Word α)
  | 0, _, _ => none
  | fuel + 1, p, w =>
      match step p w with
      | .halt out => some out
      | .next w' => run fuel p w'

/-- Graph semantics of a normal algorithm. -/
def Outputs [DecidableEq α] (p : Program α) (input output : Word α) : Prop :=
  ∃ fuel, run fuel p input = some output

end ComputabilityEquivalence.Markov
