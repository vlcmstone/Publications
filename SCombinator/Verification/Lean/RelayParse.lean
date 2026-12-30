import RelayTrailer
import RelayHeader

/- Fixed dictionaries of the two physical alphabets. The tape reader may
   return a whole word. Only validity is needed for the root-state query. -/
namespace Relay.Parse
open Bare Bare.Tree Input Compile
open Blocks (digit Version)
open Search (Bits)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def stride : Version → Nat
  | .relay => 12
  | .balanced => 10
def finish := romEnd 0
theorem width (v : Version) (b : Bool) : (digit v b).length = stride v := Blocks.width v b
theorem positive (v : Version) : 0 < stride v := by cases v <;> decide
theorem short (v : Version) : stride v ≤ finish.length := by cases v <;> decide
theorem separate (v : Version) : digit v true ≠ digit v false := by
  cases v <;> simp [digit,Blocks.compact,letters,tile,mass] <;> decide
theorem distinct (v : Version) (b : Bool) : digit v b ≠ finish.take (stride v) := by
  cases v <;> cases b <;>
    simp [finish,romEnd,digit,Blocks.compact,letters,tile,mass,stride] <;> decide

def next (v : Version) (xs : List Tree) :=
  if xs.take (stride v) = digit v false then some false
  else if xs.take (stride v) = digit v true then some true else none

theorem bit (v : Version) (b : Bool) (xs : List Tree) :
    next v (digit v b ++ xs) = some b := by
  rw [next,List.take_left' (width v b)]
  cases b
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (separate v),ite_eq_left rfl]

theorem notEnd (v : Version) (b : Bool) (xs : List Tree) :
    (digit v b ++ xs).take finish.length ≠ finish := by
  intro e
  have t := congrArg (List.take (stride v)) e
  rw [List.take_take,Nat.min_eq_left (short v),List.take_left' (width v b)] at t
  exact distinct v b t

def blocks (v : Version) : Nat → List Tree → Option (Bits × List Tree)
  | 0, xs => some ([],xs)
  | k+1, xs => do
    let b ← next v xs
    let (w,t) ← blocks v k (xs.drop (stride v))
    return (b::w,t)

theorem rom (v : Version) (w : Bits) (xs : List Tree) :
    blocks v w.length (w.flatMap (digit v) ++ xs) = some (w,xs) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,blocks,List.flatMap_cons,List.append_assoc,bit,
      List.drop_left' (width v b),ih]
    rfl

def tape (v : Version) : Nat → List Tree → Option Bits
  | 0, _ => none
  | k+1, xs =>
    if xs.take finish.length = finish then some []
    else do
      let b ← next v xs
      let w ← tape v k (xs.drop (stride v))
      return b::w

theorem tapeOK (v : Version) (w : Bits) (xs : List Tree) (k : Nat) (h : w.length < k) :
    tape v k (w.flatMap (digit v) ++ (finish ++ xs)) = some w := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ k =>
      change tape v (k+1) (finish ++ xs) = some []
      rw [tape, List.take_left, ite_eq_left rfl]
  | cons b w ih =>
    rw [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k =>
      rw [tape,List.flatMap_cons,List.append_assoc,ite_eq_right (notEnd v b _),bit,
        List.drop_left' (width v b),ih k (by omega)]
      rfl

theorem sufficient (v : Version) (w : Bits) (xs : List Tree) :
    w.length ≤ (w.flatMap (digit v) ++ xs).length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    rw [List.flatMap_cons,List.append_assoc,List.length_append,width,List.length_cons]
    have h := positive v
    omega

#print axioms Relay.Parse.separate
#print axioms Relay.Parse.distinct
#print axioms Relay.Parse.bit
#print axioms Relay.Parse.notEnd
#print axioms Relay.Parse.rom
#print axioms Relay.Parse.tapeOK
#print axioms Relay.Parse.sufficient
end Relay.Parse
