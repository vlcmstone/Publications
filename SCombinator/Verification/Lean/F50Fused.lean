import F50Output
import F50Filter

/- Follow the left spine, feeding the complete-cell adapter immediately.
   No reversal, length query, enumeration of configurations or final flush.
   The 36-unit tariff is the one defined by Interfaces.scan. -/
namespace Fixed50.CellReader
open Bare Bare.Tree Relay
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {α : Type}

open Interfaces (stream depth scan visits)
open SizeH (nodes)

def along (q : Mode) : Tree → Word
  | S => []
  | app f x =>
    match Lock.check x with
    | none => along q f
    | some b => (fire q b).2 ++ along (fire q b).1 f

theorem fused (q : Mode) (t : Tree) : along q t = send fire q (stream t) := by
  induction t generalizing q with
  | S => rfl
  | app f x h _ =>
    rw [along,stream]
    cases Lock.check x with
    | none => exact h q
    | some b => exact congrArg (fun w => (fire q b).2 ++ w) (h (fire q b).1)

theorem decoder (t : Tree) : along first t = Standard.out (stream t) :=
  (fused _ _).trans (exactTape _)

def read (t : Tree) : Option Word :=
  match Beacon.detect t with
  | .yes => some (along first t)
  | _ => none

theorem allTrees (t : Tree) : read t = Observable.read t := by
  unfold read Observable.read
  cases Beacon.detect t <;> simp only [decoder]

def moves : Tree → Nat
  | S => 0
  | app f x => (Lock.check x).toList.length + moves f

def tariff (t : Tree) := visits t + Interfaces.scan t + moves t

theorem count (t : Tree) : moves t = (stream t).length := by
  induction t with
  | S => rfl
  | app f x h _ => rw [moves,stream,List.length_append,h]

theorem costs (t : Tree) :
    (along first t).length ≤ moves t ∧ moves t ≤ depth t ∧
    visits t=nodes t ∧ Interfaces.scan t=1+36*depth t ∧
    22 * tariff t + 375 ≤ 419 * nodes t := by
  obtain ⟨v,j,_,_⟩ := Interfaces.costs t
  obtain ⟨a,b,c⟩ := Interfaces.bound t
  rw [tariff,count,fused]
  exact ⟨length _ _,b,v,j,by omega⟩

end

#print axioms Fixed50.CellReader.fused
#print axioms Fixed50.CellReader.decoder
#print axioms Fixed50.CellReader.allTrees
#print axioms Fixed50.CellReader.count
#print axioms Fixed50.CellReader.costs
end Fixed50.CellReader
