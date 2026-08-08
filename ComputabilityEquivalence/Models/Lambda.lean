/-!
# Untyped lambda calculus

De Bruijn syntax with deterministic full normal-order reduction. This file
fixes the concrete calculus and operational semantics. No equivalence is
asserted until the coding and interpreter proofs are present.
-/

namespace ComputabilityEquivalence.Lambda

inductive Term where
  | var (index : Nat)
  | app (fn arg : Term)
  | lam (body : Term)
  deriving DecidableEq, Repr

namespace Term

/-- Raise free de Bruijn indices at or above `cutoff`. -/
def raiseAbove (amount cutoff : Nat) : Term → Term
  | .var k =>
      if cutoff ≤ k then .var (k + amount) else .var k
  | .app f a => .app (raiseAbove amount cutoff f) (raiseAbove amount cutoff a)
  | .lam body => .lam (raiseAbove amount (cutoff + 1) body)

/-- Lower free indices strictly above `cutoff`; used after eliminating one binder. -/
def lowerAbove (cutoff : Nat) : Term → Term
  | .var k =>
      if cutoff < k then .var (k - 1) else .var k
  | .app f a => .app (lowerAbove cutoff f) (lowerAbove cutoff a)
  | .lam body => .lam (lowerAbove (cutoff + 1) body)

/-- Capture-avoiding substitution for a de Bruijn variable. -/
def subst (index : Nat) (replacement : Term) : Term → Term
  | .var k => if k = index then replacement else .var k
  | .app f a => .app (subst index replacement f) (subst index replacement a)
  | .lam body =>
      .lam (subst (index + 1) (raiseAbove 1 0 replacement) body)

/-- Substitute for the outermost binder and remove that binder. -/
def substTop (argument body : Term) : Term :=
  lowerAbove 0 (subst 0 (raiseAbove 1 0 argument) body)

/-- One deterministic full normal-order beta-reduction step. -/
def step : Term → Option Term
  | .var _ => none
  | .app (.lam body) arg => some (substTop arg body)
  | .app f a =>
      match step f with
      | some f' => some (.app f' a)
      | none => (fun a' => .app f a') <$> step a
  | .lam body => .lam <$> step body

/-- Fuelled normalization. `none` means only that the supplied fuel was exhausted. -/
def normalize : Nat → Term → Option Term
  | 0, _ => none
  | fuel + 1, t =>
      match step t with
      | none => some t
      | some t' => normalize fuel t'

end Term
end ComputabilityEquivalence.Lambda
