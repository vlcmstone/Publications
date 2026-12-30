import RelayShapeCode
import RelayLayout

/- On a genuine bank the first 141 cells may be skipped even when their
   individual values exceed the depth chosen for the ROM dictionary. -/
namespace Relay.ShortHeader
open Bare Bare.Tree Input
open ShapeCode (clip)
open Radius (height)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {d D : Nat} {t a : Tree} {l r : List Tree}

def cells : Tree → List Tree
  | app (app S (app S (app S a))) (app (app S S) (app S t)) =>
    if t=S then [] else a::cells t
  | _ => []

theorem keepS (j : Nat) : clip j S=S := by cases j <;> rfl
theorem notS (h : t≠S) (d : Nat) : clip (d+1) t≠S := by
  cases t with
  | S => contradiction
  | app => intro e;cases e

theorem single (a t : Tree) (d : Nat) :
    clip (d+4) (cell a t) = cell (clip d a) (clip (d+1) t) := by
  change clip (d+4) (app (app S (app S (app S a))) (app (app S S) (app S t))) = _
  simp only [clip,keepS]
  rfl

theorem present (l : List Tree) (h : t≠S) : load l t≠S := by
  cases l
  · exact h
  · intro e;cases e

theorem cons (a : Tree) (l : List Tree) (h : t≠S) (d : Nat) :
    cells (clip (d+4) (load (a::l) t)) =
      clip d a::cells (clip (d+1) (load l t)) := by
  change cells (clip (d+4) (cell a (load l t)))=_
  rw [single]
  change cells (app (app S (app S (app S (clip d a))))
    (app (app S S) (app S (clip (d+1) (load l t)))))=_
  rw [cells,ite_eq_right (notS (present l h) d)]

theorem skip (l r : List Tree) (h : t≠S) (b : 3*l.length+1≤d) :
    (cells (clip d (load (l++r) t))).drop l.length =
      cells (clip (d-3*l.length) (load r t)) := by
  induction l generalizing d with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons] at b
    obtain ⟨j,rfl⟩ : ∃ j,d=j+4 := ⟨d-4,by omega⟩
    rw [List.cons_append,cons a _ h,List.length_cons,List.drop_succ_cons,ih (by omega)]
    rw [show j+1-3*l.length=j+4-3*(l.length+1) by omega]

theorem exactCells (l r : List Tree) (h : t≠S)
    (w : ∀ a∈l,height a≤D) (b : 3*l.length+D+1≤d) :
    ∃ xs, cells (clip d (load (l++r) t))=l++xs := by
  induction l generalizing d with
  | nil => exact ⟨_,rfl⟩
  | cons a l ih =>
    rw [List.length_cons] at b
    obtain ⟨j,rfl⟩ : ∃ j,d=j+4 := ⟨d-4,by omega⟩
    have e : height a≤j := Nat.le_trans (w a (by simp)) (by omega)
    obtain ⟨xs,k⟩ := ih (d:=j+1) (fun u m => w u (List.mem_cons_of_mem _ m)) (by omega)
    exact ⟨xs,by rw [List.cons_append,cons a _ h,k,(ShapeCode.identifies e a).mpr rfl];rfl⟩

#print axioms Relay.ShortHeader.single
#print axioms Relay.ShortHeader.cons
#print axioms Relay.ShortHeader.skip
#print axioms Relay.ShortHeader.exactCells
end Relay.ShortHeader
