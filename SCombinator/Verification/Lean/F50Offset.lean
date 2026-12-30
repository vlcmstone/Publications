import F50Filter
import F50Observable

/- A real two-state source program, with the usual (fully framed) input.
   The machine moves past precisely three raw tape pairs and stops. All
   letters of the output need not be a new complete literal. -/
namespace Fixed50.Offset
open Bare Relay
open LinearBridge (block introBits literal)
open Fixed50.CellReader (fire send)
open Fixed50.CellReader.Mode
open Relay.Schedule (digit)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def scanner : Tape.TM 2 := fun q b =>
  if q.val=0 then some ((bif b then 0 else 1),b,true) else none
def fileBits := file 0 (Blocks.twin scanner)
def inputTree (x : Word) := Result.tree fileBits x
def front23 := introBits.drop 3
def word (x : Word) := front23 ++ x.flatMap block
def zeros (x : Word) := x.map (fun _ => false)

theorem sizes (x : Word) :
    fileBits.length=28 ∧ (word x).length=23+13*x.length := by
  refine ⟨by rfl',?_⟩
  rw [word,List.length_append,LinearBridge.blockLength]; rfl'

theorem tape (x : Word) :
    Standard.input x = [true,true,true,true,true,false] ++ Input.raw (word x) := by
  rfl'

theorem six (x : Word) : LogProof.Result scanner (Contract.input 0 (Standard.input x)) (word x) := by
  rw [tape]
  refine ⟨6,?_,?_⟩
  · rfl'
  · change LogProof.readTape (Input.raw (word x)) = word x
    exact Input.readRaw _

theorem notLiteral (x y : Word) : word x ≠ literal y := by
  intro e
  have v := congrArg List.length e
  rw [(sizes x).2,literal,List.length_append,LinearBridge.blockLength,
      show introBits.length=26 by rfl'] at v
  omega

theorem heard (x : Word) :
    Stream.strip 36 ((x.flatMap block).map digit ++ [3]) = Character.output (zeros x) := by
  have advance (b : Bool) (z : List Nat) :
      Stream.strip 36 ((block b).map digit ++ z) = 1::Stream.strip 36 z := by
    cases b <;> rfl'
  induction x with
  | nil => rfl
  | cons b x h =>
    rw [List.flatMap_cons,List.map_append,List.append_assoc,advance,h]; rfl

theorem early (x : Word) :
    Stream.strip 0 ((word x).map digit ++ [3]) = Character.output (zeros x) := by
  have warm (z : List Nat) :
      Stream.strip 0 (front23.map digit ++ z) = Stream.strip 23 z := by rfl'
  have init (b : Bool) (z : List Nat) :
      Stream.strip 23 ((block b).map digit ++ z) = 1::Stream.strip 36 z := by
    cases b <;> rfl'
  rw [word,List.map_append,List.append_assoc,warm]
  cases x with
  | nil => rfl
  | cons b x =>
    rw [List.flatMap_cons,List.map_append,List.append_assoc,init,heard]; rfl

theorem pending (x : Word) :
    send fire (hold 2 false) (x.flatMap block) = zeros x := by
  have pay (b : Bool) (z : Word) :
      send fire (hold 2 false) (block b ++ z) = false :: send fire (hold 2 false) z := by
    cases b <;> rfl'
  induction x with
  | nil => rfl
  | cons b x h => rw [List.flatMap_cons,pay,h]; rfl

theorem delayed (x : Word) : Standard.out (word x)=zeros x.tail := by
  have warm (z : Word) :
      send fire CellReader.first (front23 ++ z)=send fire (seek 6) z := by rfl'
  have init (b : Bool) (z : Word) :
      send fire (seek 6) (block b ++ z)=send fire (hold 2 false) z := by
    cases b <;> rfl'
  rw [← CellReader.exactTape,CellReader.decode,word,warm]
  cases x with
  | nil => rfl
  | cons b x => rw [List.flatMap_cons,init,pending]; rfl

theorem different {x : Word} (h : x ≠ []) : zeros x.tail ≠ zeros x := by
  intro d
  cases x with
  | nil => contradiction
  | cons b x =>
    have u := congrArg List.length d
    simp [zeros] at u

end

#print axioms Fixed50.Offset.sizes
#print axioms Fixed50.Offset.tape
#print axioms Fixed50.Offset.six
#print axioms Fixed50.Offset.notLiteral
#print axioms Fixed50.Offset.heard
#print axioms Fixed50.Offset.early
#print axioms Fixed50.Offset.pending
#print axioms Fixed50.Offset.delayed
#print axioms Fixed50.Offset.different
end Fixed50.Offset
