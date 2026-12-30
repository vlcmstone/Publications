import RouteLive
namespace RouteLive
open Routes60 Dir Indexed DoubleLog RestoreLog PowerWord BinaryPacket
open RouteEdges RouteWriter RouteHeader RouteLayout
open RouteCPU (State beginState)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
def modif (a : Edge) : Nat → Edit
 | 0 => a.x
 | 1 => a.y
 | 2 => a.r
 | 3 => a.l
 | 4 => a.q
 | 5 => a.z
 | _ => .hold
variable {s t : State} {a : Edge} {i : Nat}
theorem atIndex (e : Edge) (i : Nat) (g : i<7) :
    (batch e)[i]? = some (RouteEdges.payload 0 (modif e i)) := by
  have b : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases b with b|b|b|b|b|b|b <;> subst i <;> rfl
theorem changes (f : applyEdit s a = some t) :
    t.pc=a.dest ∧ ∀ i, i<7 → change (vec s i) (modif a i) = some (vec t i) := by
  unfold applyEdit at f
  cases hx : change s.x a.x <;> simp [hx] at f
  cases hy : change s.y a.y <;> simp [hy] at f
  cases hr : change s.r a.r <;> simp [hr] at f
  cases hl : change s.l a.l <;> simp [hl] at f
  cases hq : change s.q a.q <;> simp [hq] at f
  cases hz : change s.z a.z <;> simp [hz] at f
  subst t
  refine ⟨rfl,?_⟩
  intro i g
  have b : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases b with b|b|b|b|b|b|b <;> subst i
  · exact hx
  · exact hy
  · exact hr
  · exact hl
  · exact hq
  · exact hz
  · rfl

variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {v w h u r l d : Wd}
include sys
theorem keep (g : R A (BinaryPacket.payload 0 (give 1) ++ l) (a0::r)) :
    R A l (a0::r) :=
  (giveOut sys 1).left (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) g))
theorem modify (f : applyEdit s a = some t) (b : i<7)
    (u : R A (RouteHop.pay (RouteEdges.payload 0 (modif a i)) ++ l) (field s i)) :
    R A l (field t i) := by
  by_cases e : i=6
  · subst i; exact keep sys u
  rw [field,ite_eq_right e] at u ⊢
  have g := (changes f).2 i b
  generalize vec s i=x, vec t i=y,modif a i=j at g u ⊢
  cases j with
  | hold =>
    change some x = some y at g
    cases g; exact keep sys u
  | pop =>
    cases x with
    | nil => contradiction
    | cons h x =>
      change some x = some y at g
      cases g
      have p := RouteStack.pop sys (l:=l) (r:=[]) h y (by rw [List.append_nil]; exact u)
      rwa [List.append_nil] at p
  | push b =>
    change some (b::x) = some y at g
    cases g
    have p := RouteStack.push sys (l:=l) (r:=[]) b x (by rw [List.append_nil]; exact u)
    rwa [List.append_nil] at p

theorem prepend (g : Sound R s r) (f : applyEdit s a = some t)
   (x : Header a.dest rules 3 h) (y : Deck (batch a) w) : Sound R t ((h++w)++r) := by
  rw [List.append_assoc]
  refine ⟨h,_,rfl,by rw [(changes f).1]; exact x,?_⟩
  intro i b
  exact hop sys y rfl b (atIndex a i b) rfl (old sys g b) (fun _ z => modify sys f b z)

theorem load (x : RouteSerial.Bits) : Sound R (beginState x) (RouteCompile.memory x) := by
  induction x with
  | nil => exact bottom sys
  | cons b x ih =>
    have f : applyEdit (beginState x) (push b) = some (beginState (b::x)) := by rfl
    have z := prepend sys ih f RouteLayout.front (RouteLayout.input b)
    rw [RouteCompile.memory,List.flatMap_cons,List.append_assoc]
    exact z

theorem invariant (g : RouteLink.Bank s r) : Sound R s r := by
  induction g with
  | load => exact load sys _
  | @put s t r a _ _ f ih =>
    obtain ⟨h,w,k,x,y⟩ := writer a
    rw [k]
    exact prepend sys ih f x y
#print axioms changes
#print axioms modify
#print axioms load
#print axioms invariant
end RouteLive
