/-!
# Unlimited register machines

A literal URM-style model with zero, successor, transfer, and conditional jump.
Registers not explicitly initialized contain zero. A program halts when the
program counter is outside the finite instruction list.
-/

namespace ComputabilityEquivalence.Register

inductive Instr where
  | zero (r : Nat)
  | succ (r : Nat)
  | copy (src dst : Nat)
  | jumpEq (r s target : Nat)
  deriving DecidableEq, Repr

abbrev Program := List Instr
abbrev Registers := Nat → Nat

structure Config where
  pc : Nat
  regs : Registers

/-- All registers initially contain zero. -/
def zeroRegisters : Registers := fun _ => 0

/-- Functional register update. -/
def write (rs : Registers) (r value : Nat) : Registers :=
  fun i => if i = r then value else rs i

/-- Fetch instruction `pc`; `none` is the halting condition. -/
def fetch : Program → Nat → Option Instr
  | [], _ => none
  | i :: _, 0 => some i
  | _ :: is, n + 1 => fetch is n

/-- Execute one already-fetched instruction. -/
def execInstr : Instr → Config → Config
  | .zero r, c =>
      { pc := c.pc + 1, regs := write c.regs r 0 }
  | .succ r, c =>
      { pc := c.pc + 1, regs := write c.regs r (c.regs r + 1) }
  | .copy src dst, c =>
      { pc := c.pc + 1, regs := write c.regs dst (c.regs src) }
  | .jumpEq r s target, c =>
      if c.regs r = c.regs s then
        { c with pc := target }
      else
        { c with pc := c.pc + 1 }

/-- One machine transition. `none` means that the machine is halted. -/
def step (p : Program) (c : Config) : Option Config :=
  (fetch p c.pc).map (fun i => execInstr i c)

/-- Fuelled evaluator. `some c` is returned when a halting state is seen within the fuel. -/
def run : Nat → Program → Config → Option Config
  | 0, _, _ => none
  | fuel + 1, p, c =>
      match step p c with
      | none => some c
      | some c' => run fuel p c'

/-- Unary convention: register 0 is input and output. -/
def initial (x : Nat) : Config :=
  { pc := 0, regs := write zeroRegisters 0 x }

/-- Extensional graph semantics for a register program. -/
def Outputs (p : Program) (x y : Nat) : Prop :=
  ∃ fuel final, run fuel p (initial x) = some final ∧ final.regs 0 = y

end ComputabilityEquivalence.Register
