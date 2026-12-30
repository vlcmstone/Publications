import F50Observable

/- The decoder of a complete tape discards an incomplete final cell.
   A streaming reader has already announced offset 3 upon seeing it.
   Equality is proved on every literal and is false on arbitrary tapes. -/
namespace Fixed50.Observable
open Bare Relay Physical Free
open Beacon (On detect)
open Growth (leaves)
open Relay.Parity (encoded)
open Relay.JointGraph (Both)
open LinearBridge (literal)
open Fixed50.Result (tree)
open Fixed50.Main (transduce)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {a t u v : Tree} {i j : Nat} {f : Word →. Word} {x y w p : Word}

def block (b : Bool) : Word := [false,true,true,b] ++ List.replicate 9 false
def header : Word := [true,true,false,true] ++ List.replicate 9 false ++ block true
def frame (x : Word) : Word := header ++ x.flatMap block

theorem blockEq (b : Bool) : block b=LinearBridge.block b := by cases b <;> rfl'
theorem frameEq (x : Word) : frame x=literal x := by
  have t : header=LinearBridge.introBits := by rfl'
  rw [frame,t,funext blockEq]; rfl

theorem complete (x : Word) :
    Standard.out (frame x)=x ∧ Stream.strip 0 ((frame x).map Schedule.digit ++ [3]) =
      Character.output x := by
  rw [frameEq]
  exact ⟨Standard.recoverWord _,Stream.exactWord _⟩

theorem roundTrip (x : Word) :
    Character.decode (Stream.strip 0 ((frame x).map Schedule.digit ++ [3])) =
      some (Standard.out (frame x)) := by
  rw [(complete x).1,Character.checked]
  exact (complete x).2

theorem truncated :
    let w : Word := List.replicate 30 true
    Standard.out w=[] ∧
    Character.decode (Stream.strip 0 (w.map Schedule.digit ++ [3]))=some [true] := by
  constructor
  · rfl'
  · apply (Character.checked _ _).mpr
    rfl'

theorem validOnly (h : Both a (encoded f x)) (e : Path a t) (u : On t) :
    ∃ y, y ∈ f x ∧ Interfaces.stream t=frame y ∧
      read t=some y ∧
      Character.decode (Stream.strip 0 ((Interfaces.stream t).map Schedule.digit ++ [3])) =
        some y := by
  obtain ⟨y,d,g⟩ := (h.2 (Interfaces.stream t)).2.2.1.mpr ⟨t,e,u,rfl⟩
  rw [← frameEq] at g
  refine ⟨y,d,g,(readAt _ _).mpr ⟨u,by rw [g,(complete y).1]⟩,?_⟩
  rw [g,roundTrip,(complete y).1]

end

#print axioms Fixed50.Observable.blockEq
#print axioms Fixed50.Observable.frameEq
#print axioms Fixed50.Observable.complete
#print axioms Fixed50.Observable.roundTrip
#print axioms Fixed50.Observable.truncated
#print axioms Fixed50.Observable.validOnly
end Fixed50.Observable
