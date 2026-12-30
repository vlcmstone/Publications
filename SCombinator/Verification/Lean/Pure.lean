import Machine
namespace Bare
inductive Tree where
 | S
 | app (l r : Tree)
open Tree
def args : Tree → List Tree → List Tree
 | S,r => r
 | app a b,r => args a (b::r)
def rebuild (x : Tree) (r : List Tree) := r.foldl app x
def H (x : Tree) : Option Tree :=
 match args x [] with
 | f::g::z::r => some (rebuild (app (app f z) (app g z)) r)
 | _ => none
def orbit (x : Tree) : Nat → Option Tree
 | 0 => some x
 | i+1 => (orbit x i).bind H
inductive Q where
 | s | one | two | yes | dead
def join : Q → Q → Q
 | .s,.s => .one
 | .one,.s => .two
 | .two,.s => .yes
 | .yes,_ => .yes
 | _,_ => .dead
def D : Tree → Q
 | S => .s
 | app a b => join (D a) (D b)
open Head45
def term : Tree → Term
 | S => .S
 | app a b => .ap (term a) (term b)
def strip : Term → Tree
 | .S | .atom _ => S
 | .ap a b => app (strip a) (strip b)
theorem inv (t : Term) (h : Return47.Closed t) : term (strip t) = t := by
 induction t with
 | S => rfl
 | atom => cases h
 | ap a b i j => rw [strip,term,i h.1,j h.2]
theorem spine_eq (x : Tree) (r : List Tree) :
 spine (term x) (r.map term) = (.S,(args x r).map term) := by
 induction x generalizing r with
 | S => rfl
 | app a b i _ => exact i (b::r)
theorem build (x : Tree) (l r : List Tree) :
 spine (term (rebuild x l)) (r.map term) = spine (term x) ((l++r).map term) := by
 induction l generalizing x with
 | nil => rfl
 | cons a l ih => exact ih (app x a)
def rep (x : Tree) := spine (term x) []
theorem one (x : Tree) : run 1 (rep x) = (H x).map rep := by
 rw [rep,← List.map_nil (f:=term),spine_eq,H]
 match args x [] with
 | [] | [_] | [_,_] => rfl
 | f::g::z::r =>
   have h := build (app (app f z) (app g z)) r []
   rw [List.append_nil] at h
   exact congrArg some h.symm
theorem steps (x : Tree) (i : Nat) :
 run i (rep x) = (orbit x i).map rep := by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [Return47.seq,ih,orbit]
   cases orbit x i with
   | none => rfl
   | some t => exact one t
def color : Q → Seal145.Q
 | .s => .leaf
 | .one => .one
 | .two => .two
 | .yes => .yes
 | .dead => .dead
theorem colors (x : Tree) : Seal145.evalT (term x) = color (D x) := by
 induction x with
 | S => rfl
 | app a b i j =>
   rw [term,Seal145.evalT,i,j,D]
   cases D a <;> cases D b <;> rfl
theorem same (x : Tree) :
 Seal145.detects (term x) ↔ ∃ i y, orbit x i = some y ∧ D y = .yes := by
 have key (y : Tree) : Seal145.read (rep y) = Seal145.Q.yes ↔ D y = .yes := by
   rw [rep,Seal145.tree,List.foldl_nil,colors]
   cases D y <;> simp [color]
 constructor
 · rintro ⟨i,v,e,h⟩
   change run i (rep x) = some v at e
   rw [steps] at e
   cases g : orbit x i with
   | none => simp [g] at e
   | some y =>
     simp [g] at e
     subst v
     exact ⟨i,y,g,(key y).mp h⟩
 · rintro ⟨i,y,e,h⟩
   exact ⟨i,rep y,(steps x i).trans (by rw [e]; rfl),(key y).mpr h⟩
open Stride.RM
def E {n k : Nat} (P : Program n k) (a : Conf n k) : Tree := strip (seed P a)
theorem U4 {n k : Nat} (P : Program n k) (a : Conf n k) :
 Halts P a ↔ ∃ i y, orbit (E P a) i = some y ∧ D y = .yes := by
 rw [← same,E,inv _ (universal P a).1]
 exact (universal P a).2.symm
#print axioms U4
#print U4
end Bare
