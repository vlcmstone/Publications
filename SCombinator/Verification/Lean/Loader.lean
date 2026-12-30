import Contract
namespace Loader
open Tape
set_option maxHeartbeats 1500000
variable {n : Nat} (T : TM n) (p : Fin n) (x : List Bool)
abbrev count (n : Nat) (x : List Bool) := n+x.length+1
def old (j : Fin n) : Fin (count n x) := ⟨j.val,by unfold count; omega⟩
def extra (n : Nat) (i : Nat) (h : i ≤ x.length) : Fin (count n x) :=
 ⟨n+i,by unfold count; omega⟩
def extend : TM (count n x) := fun j a =>
 if h : j.val<n then (T ⟨j.val,h⟩ a).map fun (q,b,r) => (old x q,b,r)
 else if e : j.val=n then some (old x p,false,true)
 else
   let i := j.val-n-1
   have b : i<x.length := by have := j.isLt; unfold count at this; unfold i; omega
   some (extra x n i (by omega),x[i],false)
def lift (v : Cfg n) : Cfg (count n x) := ⟨old x v.q,v.a,v.left,v.right⟩
theorem oldstep (v : Cfg n) :
 next (extend T p x) (lift x v) = lift x (next T v) := by
 have b : extend T p x (old x v.q) v.a =
    (T v.q v.a).map (fun (q,b,r) => (old x q,b,r)) := by simp [extend,old]
 unfold next
 simp only [lift,b]
 cases T v.q v.a with
 | none => rfl
 | some a => rcases a with ⟨q,w,r⟩; cases r <;> rfl
theorem oldrun (v : Cfg n) (i : Nat) :
 trace (extend T p x) (lift x v) i = lift x (trace T v i) := by
 induction i generalizing v with
 | zero => rfl
 | succ i ih => rw [trace,oldstep,ih,trace]
theorem oldstops (v : Cfg n) :
 stops (extend T p x) (lift x v) ↔ stops T v := by
 apply exists_congr
 intro i
 rw [oldrun]
 simp [lift,extend,old]
theorem tick {m : Nat} (A : TM m) (v : Cfg m) (h : A v.q v.a ≠ none) :
 stops A v ↔ stops A (next A v) := by
 constructor
 · rintro ⟨i,g⟩
   cases i with
   | zero => exact (h g).elim
   | succ i => exact ⟨i,g⟩
 · rintro ⟨i,g⟩; exact ⟨i+1,g⟩
def frame (n i : Nat) (h : i ≤ x.length) : Cfg (count n x) :=
 ⟨extra x n i h,false,[],x.drop i⟩
def entered : Cfg n := ⟨p,top x,[false],x.tail⟩
theorem loadWord (i : Nat) (h : i ≤ x.length) :
 stops (extend T p x) (frame x n i h) ↔ stops T (entered p x) := by
 induction i with
 | zero =>
   have e : extend T p x (extra x n 0 h) false = some (old x p,false,true) := by
     simp [extend,extra]
   rw [tick _ _ (by simp only [frame,e]; simp),next]
   simp only [frame,e]
   exact oldstops T p x (entered p x)
 | succ i ih =>
   have g : i<x.length := h
   have e : extend T p x (extra x n (i+1) h) false =
       some (extra x n i (by omega),x[i],false) := by
     simp [extend,extra,show ¬ n+(i+1)<n by omega]
   rw [tick _ _ (by simp only [frame,e]; simp),next]
   simp only [frame,e]
   have b := ih (by omega)
   unfold frame at b
   rw [List.drop_eq_getElem_cons g] at b
   exact b
theorem blankEquiv : stops T (entered p x) ↔ stops T (Contract.input p x) := by
 have b : boundary (entered p x) = boundary (Contract.input p x) := by rfl
 constructor
 · intro h
   have e := fromTM _ h
   rw [b] at e
   exact toTM _ e
 · intro h
   have e := fromTM _ h
   rw [← b] at e
   exact toTM _ e
def blank (n : Nat) (x : List Bool) : Cfg (count n x) :=
 ⟨extra x n x.length (Nat.le_refl _),false,[],[]⟩
def E := Tape.encode (extend T p x) (blank n x)
theorem U4 : Tape.stops T (Contract.input p x) ↔
 ∃ k y, Bare.orbit (E T p x) k = some y ∧ Contract.hit y := by
 have b := loadWord T p x x.length (Nat.le_refl _)
 simp only [frame,List.drop_length] at b
 have z : stops (extend T p x) (blank n x) ↔ stops T (entered p x) := b
 rw [← blankEquiv,← z,Tape.U4]
 simp only [E,Contract.yes]
#print axioms U4
#check U4
end Loader
