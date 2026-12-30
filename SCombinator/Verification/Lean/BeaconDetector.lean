import BeaconCost
namespace Beacon
open Bare Bare.Tree OutputGuard LeftmostH
open Contract (chain build)
set_option maxHeartbeats 2000000
inductive State where
 | leaf | singleT | two | sf | key | mark | unary | many | yes
open State
def combine : State → State → State
 | yes,_ => yes
 | leaf,leaf => singleT
 | leaf,two => sf
 | leaf,key => mark
 | leaf,_ => unary
 | singleT,leaf => two
 | sf,leaf => key
 | two,mark | key,mark | many,mark => yes
 | _,_ => many
def detect : Tree → State
 | S => leaf
 | app x y => combine (detect x) (detect y)
def large : State → Prop
 | two | key | many | yes => True
 | _ => False
theorem leafEq (a : Tree) : detect a = leaf ↔ a=S := by
 cases a with
 | S => simp [detect]
 | app x y => rw [detect]; cases detect x <;> cases detect y <;> simp [combine]
theorem oneEq (a : Tree) : detect a = singleT ↔ a=T := by
 cases a with
 | S => simp [detect,T]
 | app x y =>
   simp only [T,app.injEq,← leafEq,detect]
   cases detect x <;> cases detect y <;> simp [combine]
theorem twoEq (a : Tree) : detect a = two ↔ a=F := by
 cases a with
 | S => simp [detect,F]
 | app x y =>
   simp only [F,app.injEq,← oneEq,← leafEq,detect]
   cases detect x <;> cases detect y <;> simp [combine]
theorem sfEq (a : Tree) : detect a = sf ↔ a=app S F := by
 cases a with
 | S => simp [detect]
 | app x y =>
   simp only [app.injEq,← twoEq,← leafEq,detect]
   cases detect x <;> cases detect y <;> simp [combine]
theorem keyEq (a : Tree) : detect a = key ↔ a=app (app S F) S := by
 cases a with
 | S => simp [detect]
 | app x y =>
   simp only [app.injEq,← sfEq,← leafEq,detect]
   cases detect x <;> cases detect y <;> simp [combine]
theorem markEq (a : Tree) : detect a = mark ↔ a=flag := by
 change _ ↔ a=app S (app (app S F) S)
 cases a with
 | S => simp [detect]
 | app x y =>
   simp only [app.injEq,← keyEq,← leafEq,detect]
   cases detect x <;> cases detect y <;> simp [combine]
theorem big (a : Tree) : large (detect a) ↔ 2 ≤ ar a := by
 cases a with
 | S => simp [detect,large,ar]
 | app x y =>
   have h : large (combine (detect x) (detect y)) ↔ detect x ≠ leaf := by
      cases detect x <;> cases detect y <;> simp [combine,large]
   rw [detect,h,ne_eq,leafEq]
   cases x <;> simp [ar]
theorem onApp (x y : Tree) : On (app x y) ↔ On x ∨ 2 ≤ ar x ∧ y = flag := by
 have b := width S (args x [])
 rw [show chain S (args x []) = x from build x [],ar] at b
 have aux (a : Tree) (r : List Tree) : args a (r++[y]) = args a r ++ [y] := by
   induction a generalizing r with
   | S => rfl
   | app a t ih _ => exact ih (t::r)
 rw [On,args,show args x [y] = _ from aux x [],On]
 generalize args x [] = l at *
 match l with
 | [] | [_] => simp at b; simp [b]
 | _::_::l => simp at b; simp [b,eq_comm]
theorem correct (x : Tree) : detect x = yes ↔ On x := by
 induction x with
 | S => simp [detect,On,args]
 | app x y ih _ =>
   rw [detect,onApp,← ih,← big,← markEq]
   cases detect x <;> cases detect y <;> simp [combine,large]
#print axioms correct
end Beacon
