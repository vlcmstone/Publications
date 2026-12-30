import RelayColumnLayer

/- A bounded left-column simulator. After a step, all retained fields
   are lowered by one level, including both copies of the third. -/
namespace Relay.Column
open Bare Bare.Tree
open Markers (note)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {B d j : Nat} {t a f g x : Tree} {s : List Tree}

def slide (B j : Nat) (u : Slice (Layer (j+1))) : Option (Slice (Layer j)) :=
  match u.front with
  | f::g::x::r =>
    let w := forget B j x
    some (splice (event j) (j+1) B f.2 w (join B j (forget B j g) w)
      (r.map (forget B j)) u.old)
  | _ => none

theorem nextWindow (B j : Nat) (h : args t []=f::g::x::s) (e : H t=some a) :
    slide B j (window B (j+1) t)=some (window B j a) := by
  have p := recode (k:=j+1) (B:=B) _ (eventOK B (j+1)) s
  have q := congrArg Slice.old p
  change (read (event (j+1)) ((s.map (project B (j+1))).drop (j+1))).take B =
      (read note (s.drop (j+1))).take B at q
  unfold window
  rw [h,following h e,List.map_cons,List.map_cons,List.map_cons,fields]
  simp only [slide,forgetOK,windowOK,joinOK,q]
  rw [← List.map_take,List.map_map]
  have z : forget B j ∘ project B (j+1)=project B j := funext (forgetOK B j)
  rw [z]
  exact congrArg some (recodeStep (j:=j+1) (B:=B) _ (eventOK B j)
    (args f []) x (app g x) s)

theorem advance (B j : Nat) (t : Tree) :
    slide B j (window B (j+1) t) = (H t).map (window B j) := by
  cases u : H t with
  | none =>
    unfold H at u
    unfold window
    generalize args t []=l at u ⊢
    cases l with
    | nil => rfl
    | cons f l =>
      cases l with
      | nil => rfl
      | cons g l => cases l <;> first | rfl | contradiction
  | some a =>
    have d : ∃ f g x s, args t []=f::g::x::s := by
      unfold H at u
      generalize args t []=l at u ⊢
      cases l with
      | nil => contradiction
      | cons f l =>
        cases l with
        | nil => contradiction
        | cons g l =>
          cases l with
          | nil => contradiction
          | cons x s => exact ⟨_,_,_,_,rfl⟩
    obtain ⟨_,_,_,_,p⟩ := d
    exact nextWindow B j p u

def follow (B d : Nat) : (j : Nat) → Slice (Layer (d+j)) → Option (Slice (Layer d))
 | 0,u => some u
 | j+1,u => (slide B (d+j) u).bind (follow B d j)

theorem iterated (B d j : Nat) (t : Tree) :
    follow B d j (window B (d+j) t) = (orbit t j).map (window B d) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [follow]
    change (slide B (d+j) (window B ((d+j)+1) t)).bind (follow B d j) = _
    rw [advance]
    cases e : H t with
    | none =>
      have f : ∀ i, orbit t (i+1)=none := by
        intro i
        induction i with
        | zero => exact e
        | succ i g => rw [orbit,g];rfl
      rw [f];rfl
    | some a =>
      rw [Free.shift e]
      exact ih a

theorem firstEighteen (B : Nat) (t : Tree) :
    follow B 0 18 (window B 18 t)=(orbit t 18).map (window B 0) :=
  iterated B 0 18 t

#print axioms Relay.Column.nextWindow
#print axioms Relay.Column.advance
#print axioms Relay.Column.iterated
#print axioms Relay.Column.firstEighteen
end Relay.Column
