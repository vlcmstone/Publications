import RelayColumnPhysical

/- A level contains a bounded motif and, except at level zero, a slice
   of fields at the preceding level. Temporary applications use the same
   join. No equality of arbitrary subtrees is tested. -/
namespace Relay.Column
open Bare Bare.Tree
open ShapeCode (clip)
open Markers (note)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {B d j : Nat} {t a f g x : Tree} {s : List Tree}

def Layer : Nat → Type
 | 0 => Tree
 | j+1 => Tree × Slice (Layer j)

def top : (j : Nat) → Layer j → Tree
 | 0,t => t
 | _+1,t => t.1

def event (j : Nat) (t : Layer j) := note (top j t)

def project (B : Nat) : (j : Nat) → Tree → Layer j
 | 0,x => clip ShapeCode.limit x
 | j+1,x => (clip ShapeCode.limit x,take (event j) (j+3) B ((args x []).map (project B j)))

theorem topOK (B j : Nat) (x : Tree) : top j (project B j x)=clip ShapeCode.limit x := by
  cases j <;> rfl

theorem eventOK (B j : Nat) (x : Tree) : event j (project B j x)=note x := by
  rw [event,topOK,ShapeCode.sameLetter]

def window (B j : Nat) (x : Tree) :=
  take (event j) (j+3) B ((args x []).map (project B j))

theorem windowOK (B j : Nat) (x : Tree) : (project B (j+1) x).2=window B j x := rfl

def map {α β : Type} (f : α → β) (x : Slice α) : Slice β :=
  ⟨x.front.map f,x.old⟩

theorem mapTake {α β : Type} {a : α → Option Nat} {b : β → Option Nat}
    (f : α → β) (g : ∀ t, b (f t)=a t) (l : List α) :
    map f (take a d B l) = take b d B (l.map f) :=
  (recode f g l).symm

def forget (B : Nat) : (j : Nat) → Layer (j+1) → Layer j
 | 0,x => x.1
 | j+1,x => (x.1,map (forget B j) (lower (event (j+1)) (j+3) B x.2))

theorem forgetEvent (B j : Nat) (x : Layer (j+1)) :
    event j (forget B j x)=event (j+1) x := by cases j <;> rfl

theorem forgetOK (B j : Nat) (x : Tree) : forget B j (project B (j+1) x)=project B j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    change (clip ShapeCode.limit x,map (forget B j) (lower (event (j+1)) (j+3) B (window B (j+1) x))) =
      (clip ShapeCode.limit x,window B j x)
    unfold window
    rw [restrict _ (by omega),mapTake _ (forgetEvent B j),List.map_map]
    have h : forget B j ∘ project B (j+1)=project B j := funext ih
    rw [h]

def join (B : Nat) : (j : Nat) → Layer j → Layer j → Layer j
 | 0,x,y => ShapeCode.join x y
 | j+1,x,y => (ShapeCode.join x.1 y.1,add (event j) (j+3) B x.2
      (take (event j) (j+3) B [forget B j y]))

theorem joinOK (B j : Nat) (x y : Tree) :
    join B j (project B j x) (project B j y)=project B j (app x y) := by
  cases j with
  | zero => exact ShapeCode.pair x y
  | succ j =>
    have h : args (app x y) []=args x [] ++ [y] := BinaryShell.argCat x [] [y]
    change (ShapeCode.join (clip ShapeCode.limit x) (clip ShapeCode.limit y),
       add (event j) (j+3) B (window B j x)
         (take (event j) (j+3) B [forget B j (project B (j+1) y)])) =
       (clip ShapeCode.limit (app x y),window B j (app x y))
    unfold window
    rw [ShapeCode.pair,forgetOK,append,h,List.map_append,List.map_singleton]

#print axioms Relay.Column.eventOK
#print axioms Relay.Column.windowOK
#print axioms Relay.Column.forgetOK
#print axioms Relay.Column.joinOK
end Relay.Column
