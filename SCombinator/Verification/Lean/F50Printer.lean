import F50Bank
import RelayStandard

/- Emit the actual syntax from one left-to-right pass on file # data.
   Nothing in the two-state control can evaluate a machine, check its
   termination or consult a previously emitted letter. -/
namespace Fixed50.Printer
open Bare Relay Physical
open Relay.Input (raw)
open LinearBridge (block literal introBits)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev Letter := Option Bool
abbrev Tape := List Letter
def digit (b : Bool) : Word := Blocks.slice .balanced b
def pair (b : Bool) : Word := digit true ++ digit b
def payload (b : Bool) : Word := (block b).flatMap pair
def seam : Word := digit false ++ introBits.flatMap pair
def next : Bool → Letter → Bool × Word
  | _, none => (true,seam)
  | false, some b => (false,pair b)
  | true, some b => (true,payload b)
def printFrom : Bool → Tape → Word
  | _,[] => []
  | q,j::w => (next q j).2 ++ printFrom (next q j).1 w
def printTape (w : Tape) := Input.intro store ++ printFrom false w ++ Syntax.code Z
def request (p x : Word) : Tape := p.map some ++ none::x.map some

theorem pairs (p : Word) : (raw p).flatMap digit = p.flatMap pair := by
  induction p with
  | nil => rfl
  | cons b p h =>
    change (true::b::raw p).flatMap digit = _
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,h,pair,List.append_assoc]

theorem cells (x : Word) : (x.flatMap block).flatMap pair = x.flatMap payload := by
  induction x with
  | nil => rfl
  | cons b x h =>
    rw [List.flatMap_cons,List.flatMap_append,h,List.flatMap_cons]; rfl

theorem right (x : Word) : printFrom true (x.map some) = x.flatMap payload := by
  induction x with
  | nil => rfl
  | cons b x h => exact congrArg (fun w => payload b ++ w) h

theorem left (p : Word) (v : Tape) :
    printFrom false (p.map some ++ v)=p.flatMap pair ++ printFrom false v := by
  induction p with
  | nil => rfl
  | cons b p h =>
    rw [List.map_cons,List.cons_append,printFrom,List.flatMap_cons,List.append_assoc]
    exact congrArg (fun w => pair b ++ w) h

theorem exactCode (p x : Word) :
    printTape (request p x) = Syntax.code (seed (channel p (Standard.input x))) := by
  rw [Physical.substitution]
  change printTape (request p x) = Input.intro store ++
    (raw p ++ false::raw (literal x)).flatMap digit ++ Syntax.code Z
  rw [printTape,request,left,printFrom,List.flatMap_append,List.flatMap_cons,
      pairs,pairs,literal,List.flatMap_append,cells]
  change Input.intro store ++ (p.flatMap pair ++ (seam ++ printFrom true (x.map some))) ++ _ = _
  rw [right,seam]
  simp only [List.append_assoc]

theorem width (b : Bool) : (pair b).length=1296 := by
  rw [pair,List.length_append]
  change (Blocks.slice .balanced true).length + (Blocks.slice .balanced b).length = _
  rw [Blocks.charge,Blocks.charge]; rfl

theorem widths (p : Word) : (p.flatMap pair).length = 1296*p.length := by
  induction p with
  | nil => rfl
  | cons b p h =>
    rw [List.flatMap_cons,List.length_append,width,h,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem dataWidth (b : Bool) : (payload b).length=16848 := by
  rw [payload,widths]
  have e : (block b).length=13 := by cases b <;> rfl'
  rw [e]

theorem seamWidth : seam.length=34344 := by
  have t : introBits.length=26 := by rfl'
  rw [seam,List.length_append,widths,t,digit,Blocks.charge]; rfl

theorem stepLimit (q : Bool) (j : Letter) : (next q j).2.length ≤ 34344 := by
  cases j with
  | none => exact Nat.le_of_eq seamWidth
  | some b =>
    cases q with
    | false => change (pair b).length ≤ _; rw [width]; decide
    | true => change (payload b).length ≤ _; rw [dataWidth]; decide

theorem limit (q : Bool) (w : Tape) :
    (printFrom q w).length ≤ 34344*w.length := by
  induction w generalizing q with
  | nil => exact Nat.le_refl _
  | cons j w h =>
    have one := stepLimit q j
    have tail := h (next q j).1
    rw [printFrom,List.length_append,List.length_cons]
    omega

end

#print axioms Fixed50.Printer.pairs
#print axioms Fixed50.Printer.cells
#print axioms Fixed50.Printer.right
#print axioms Fixed50.Printer.left
#print axioms Fixed50.Printer.exactCode
#print axioms Fixed50.Printer.width
#print axioms Fixed50.Printer.widths
#print axioms Fixed50.Printer.dataWidth
#print axioms Fixed50.Printer.seamWidth
#print axioms Fixed50.Printer.stepLimit
#print axioms Fixed50.Printer.limit
end Fixed50.Printer
