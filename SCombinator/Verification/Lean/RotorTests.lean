import Rotor
namespace RotorTests
open Rotor Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi
set_option maxHeartbeats 600000
set_option maxRecDepth 20000
def v : Bits := [true,false,true,false,true]
def a : Nat → Bits
 | 0 => v
 | 2 => [false,false,true,false,true,false,true,false,false]
 | _ => []
def startWord : Bits := [true,false,false,false]
def u := Rotor.seed 3 a 0 startWord v
def f := rate 3 a 0 v
theorem member : family 4 a v := by
  intro h hh
  have e : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact .inr (fun _ _ => ⟨rfl,rfl⟩)
  · exact .inl rfl
  · right
    intro j hj
    have d : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases d with rfl|rfl|rfl|rfl <;> decide
  · exact .inl rfl
theorem round4 {x : Term} {g : Nat → Nat} (h0 : g 0=3) (h1 : g 1=0) (h2 : g 2=3) (h3 : g 3=0)
    (n b : Nat) (h : ready x g 3 0 (n+1) b) : ready x g 3 0 (n+3) (b+12) := by
  have t1 := turn (n:=n) (by decide : 0≤3) h
  rw [h0] at t1
  have t2 := turn (n:=n+2) (i:=1) (by decide : 1≤3) t1
  rw [h1] at t2
  have t3 := turn (n:=n+1) (i:=2) (by decide : 2≤3) t2
  rw [h2] at t3
  have t4 := turn (n:=n+3) (i:=3) (by decide : 3≤3) t3
  rw [h3] at t4
  exact t4
theorem grow {x : Term} {g : Nat → Nat} (h0 : g 0=3) (h1 : g 1=0) (h2 : g 2=3) (h3 : g 3=0)
    (h : ready x g 3 0 1 0) (n : Nat) : ready x g 3 0 (1+2*n) (12*n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.add_comm 1] at ih
    rw [show 1+2*(n+1)=2*n+3 by omega,show 12*(n+1)=12*n+12 by omega]
    exact round4 h0 h1 h2 h3 (2*n) _ ih
theorem growing (n : Nat) : ready u f 3 0 (1+2*n) (12*n) :=
  grow (g:=f) (x:=u) rfl rfl rfl rfl (boot 3 a 0 startWord v) n
theorem live (r : W) : ¬ Hit Serial (target 1) (plug u r) := by
  rw [serialHit (rigid 1),← reflectHit (rigid 1)]
  apply exclude
  intro n
  obtain ⟨x,l,b,g,_,h⟩ := growing (n+1)
  rw [Nat.add_comm 1] at h
  obtain ⟨z,k,_⟩ := h
  obtain ⟨i,f1⟩ := k.rd x
  obtain ⟨tail,d1⟩ := Preserve.timed g f1 r
  rw [sp]
  exact ⟨l+i,_,by omega,d1,Rotor.escape z x tail⟩
theorem stops (r : W) :
    Hit Serial (target 1) (plug (Rotor.seed 3 a 0 [true,false,false] v) r) := by
  apply (Rotor.output member (i:=0) (by decide) _ r).mpr
  apply (Active.exactStop (i:=0) (p:=4) (by decide) a _).mp
  exact ⟨1,rfl⟩
#print axioms growing
#print axioms live
#print axioms stops
end RotorTests

namespace OrderRegression
open Routes60
def table (i : Nat) : Bits := if i=0 then [true] else if i=1 then [] else [false,true]
def left : Bits := [false,false,true,true]
def right : Bits := [true,false,true,false]
theorem same : Active.encode 3 table 0 left = (1,[2,0]) ∧
    Active.encode 3 table 0 right = (1,[0,2]) := ⟨rfl,rfl⟩
theorem different : ¬ Strict.stops Strict.A (0,left) ∧ Strict.stops Strict.A (0,right) := by
  refine ⟨?_,⟨8,rfl⟩⟩
  intro h
  apply Strict.liveA
  exact (Phase.stepStop table 3 _).mp ((Phase.stepStop table 3 _).mp
    ((Phase.stepStop table 3 (0,left)).mp h))
#print axioms different
end OrderRegression
