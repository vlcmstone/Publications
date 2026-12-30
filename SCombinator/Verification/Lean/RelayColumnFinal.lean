import RelayColumnSlide

/- At the last step only the three input tags and the omitted notes
   remain. No information about the column of the new head is assumed. -/
namespace Relay.Column
open Bare Bare.Tree
open ShapeCode (clip)
open Markers (note)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {B : Nat} {t : Tree}

structure EndView where
  head : Tree
  copied : Tree
  temporary : Tree
  older : List Nat

def finalStep (u : Slice (Layer 0)) : Option EndView :=
  match u.front with
  | f::g::x::_ => some ⟨f,x,ShapeCode.join g x,u.old⟩
  | _ => none

def actual (B : Nat) (t : Tree) : Option EndView :=
  match args t [] with
  | f::g::x::l => some ⟨clip ShapeCode.limit f,clip ShapeCode.limit x,
      clip ShapeCode.limit (app g x),(read note l).take B⟩
  | _ => none

theorem finalOK (B : Nat) (t : Tree) :
    finalStep (window B 0 t)=actual B t := by
  unfold window actual
  rw [← mapTake (project B 0) (eventOK B 0)]
  generalize args t []=l
  cases l with
  | nil => rfl
  | cons f l =>
    cases l with
    | nil => rfl
    | cons g l =>
      cases l with
      | nil => rfl
      | cons x l =>
        change some (EndView.mk _ _ (ShapeCode.join (clip ShapeCode.limit g)
          (clip ShapeCode.limit x)) _) = _
        rw [ShapeCode.pair];rfl

def endOfRun (B : Nat) (u : Slice (Layer 18)) :=
  (follow B 0 18 u).bind finalStep

theorem lastThree (B : Nat) (t : Tree) :
    endOfRun B (window B 18 t)=(orbit t 18).bind (actual B) := by
  rw [endOfRun,firstEighteen]
  cases orbit t 18 with
  | none => rfl
  | some a => exact finalOK B a

theorem succeeds (B : Nat) (t : Tree) :
    (actual B t).isSome=(H t).isSome := by
  unfold actual H
  generalize args t []=l
  cases l with
  | nil => rfl
  | cons f l =>
    cases l with
    | nil => rfl
    | cons g l => cases l <;> rfl

theorem nineteenOK (B : Nat) (t : Tree) :
    (endOfRun B (window B 18 t)).isSome=(orbit t 19).isSome := by
  rw [lastThree,show orbit t 19=(orbit t 18).bind H from rfl]
  cases orbit t 18 with
  | none => rfl
  | some a => exact succeeds B a

#print axioms Relay.Column.finalOK
#print axioms Relay.Column.lastThree
#print axioms Relay.Column.succeeds
#print axioms Relay.Column.nineteenOK
end Relay.Column
