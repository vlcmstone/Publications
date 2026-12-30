import F50Filter
import F50RawTime

/- Optional complete-cell parity decoder. It has no tape, seed, clock,
   tree, or machine as input. Validation passes through immediately. -/
namespace Fixed50.CellStream
open Bare Relay
open Fixed50.CellReader (Mode fire send)
open Relay.Schedule (digit)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

abbrev State := Relay.Capacity.State 106 × Mode
def initial : State := (⟨1,by decide⟩,CellReader.first)
def adapt (p : Mode) (c : Nat) : Mode × List Nat :=
  if c=0 then (p,[]) else if c=3 then (p,[3])
  else let t := fire p (decide (c=2))
       (t.1,t.2.map digit)

def feed : Mode → List Nat → List Nat
  | _, [] => []
  | p, c::w => (adapt p c).2 ++ feed (adapt p c).1 w

def step (q : State) (b : Bool) : State × List Nat :=
  let v := Product.unit Product.small q.1.val b
  let t := adapt q.2 (v%4)
  ((⟨v/4,Capacity.inside Capacity.sizes.1 q.1.property.1 q.1.property.2 b⟩,t.1),t.2)

def run : State → Word → List Nat
  | _, [] => []
  | q, b::w => (step q b).2 ++ run (step q b).1 w

def decode (w : Word) := Character.decode (run initial w)
theorem small (p : Mode) (c : Nat) : (adapt p c).2.length ≤ 1 := by
  unfold adapt
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  change ((fire p (decide (c=2))).2.map digit).length ≤ 1
  rw [List.length_map]
  exact CellReader.tiny _ _

theorem one (q : State) (b : Bool) : (step q b).2.length ≤ 1 :=
  small q.2 (Product.unit Product.small q.1.val b % 4)

theorem forwards (p : Mode) (c : Nat) : 3 ∈ (adapt p c).2 ↔ c=3 := by
  by_cases a : c=0
  · subst c; simp [adapt]
  by_cases b : c=3
  · subst c; simp [adapt]
  have u : ∀ x : Bool, digit x ≠ 3 := by intro x; cases x <;> decide
  simp [adapt,a,b,u]

theorem alarm (p : Mode) (l : List Nat) : 3 ∈ feed p l ↔ 3 ∈ l := by
  induction l generalizing p with
  | nil => simp [feed]
  | cons c l h =>
    rw [feed,List.mem_append,forwards,h,List.mem_cons,eq_comm (a:=c) (b:=3)]

theorem silent (p : Mode) (l : List Nat) : feed p (Pace.pay l)=feed p l := by
  induction l generalizing p with
  | nil => rfl
  | cons c l h =>
    by_cases v : c=0
    · subst c
      change feed p (Pace.pay l) = feed p (0::l)
      exact h p
    · have a : Pace.pay (c::l)=c::Pace.pay l := by simp [Pace.pay,v]
      simp only [a,feed,h]

theorem primitive (p : Mode) (b : Bool) :
    adapt p (digit b) = ((fire p b).1,(fire p b).2.map digit) := by
  cases b <;> rfl

theorem complete (p : Mode) (w : Word) :
    feed p (w.map digit ++ [3]) = Character.output (send fire p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w h =>
    rw [List.map_cons,List.cons_append,feed,primitive,send,h]
    simp only [Character.output,List.map_append,List.append_assoc]

theorem composes (q : State) (w : Word) :
    run q w=feed q.2 (Capacity.scan Capacity.sizes.1 q.1 w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w h => rw [run,h,Capacity.scan,feed]; rfl

theorem raw (a : Tree) (i : Nat) :
    run initial (Observable.bits a i)=feed CellReader.first (RawTime.raw a i) := by
  rw [composes,RawTime.raw,silent]; rfl

theorem committed (w : Word) :
    feed CellReader.first (w.map digit ++ [3]) = Character.output (Standard.out w) := by
  rw [complete,← CellReader.exactTape]; rfl

end

#print axioms Fixed50.CellStream.small
#print axioms Fixed50.CellStream.one
#print axioms Fixed50.CellStream.forwards
#print axioms Fixed50.CellStream.alarm
#print axioms Fixed50.CellStream.silent
#print axioms Fixed50.CellStream.primitive
#print axioms Fixed50.CellStream.complete
#print axioms Fixed50.CellStream.composes
#print axioms Fixed50.CellStream.raw
#print axioms Fixed50.CellStream.committed
end Fixed50.CellStream
