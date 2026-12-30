import RelayTaggedWindow
import RelayOriginal

/- Every fresh edge stays free of 8 along a positive first search.
   New fields on the left trace keep a strict old occurrence. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term
open Markers (note)
open Intact (Proper)
open Early (Kept Clear Opened)
open Look (scan arms)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {r a x y : Tree} {d f g t u : Term}
  {l s : List Tree} {m : List Term}

def Silent (l : List Tree) := ∀ a∈l,note a≠some 8

theorem noneAlong (e : (scan (chain x l)).2=none) :
    (scan x).2=none ∧ Silent l := by
  induction l generalizing x with
  | nil => exact ⟨e,by simp [Silent]⟩
  | cons a l ih =>
    obtain ⟨h,k⟩ := ih (x:=app x a) e
    obtain ⟨p,q⟩ := Early.missing h
    refine ⟨p,?_⟩
    intro b t
    rcases List.mem_cons.mp t with rfl|u
    · exact q
    · exact k _ u

theorem noTag (d : note a≠some 8) :
    scan (app x a) = ((note a).toList++(scan x).1,(scan x).2) := by
  rw [scan]
  cases e : note a with
  | none => rfl
  | some i =>
    have h : i≠8 := by intro j;apply d;rw [e,j]
    simp [h]

theorem along (h : Silent l) (x : Tree) :
    scan (chain x l)=(Markers.read l++(scan x).1,(scan x).2) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    have d : Silent l := fun _ p => h _ (List.mem_cons_of_mem _ p)
    have g : note a≠some 8 := h _ (by simp)
    change scan (chain (app x a) l)=_
    rw [ih d,noTag g]
    simp [Markers.read]
    cases note a <;> rfl

theorem baseKept (h : Kept v (chain x l)) : Kept v x := by
  induction l generalizing x with
  | nil => exact h
  | cons a l ih => exact (ih (x:=app x a) h).left

def Guard (r : Tree) : Term → Prop
 | old a => Proper r a
 | fresh a b => Guard r a ∧ Guard r b ∧ note (erase b)≠some 8

def Inside (r : Tree) (d : Term) := ∀ a∈stack d,Guard r a

theorem start (r : Tree) : Inside r (old r) := by
  intro u h
  obtain ⟨a,p,rfl⟩ := List.mem_map.mp h
  cases r with
  | S => contradiction
  | app f t =>
    exact Intact.below (b:=f) (m:=[t]) (.first rfl) (by
      intro u hu
      obtain rfl : u=t := List.mem_singleton.mp hu
      exact .second rfl) _ p

theorem Guard.inner (h : Guard r d) : Inside r d := by
  induction d with
  | old a =>
    intro u m
    obtain ⟨x,g,rfl⟩ := List.mem_map.mp m
    exact Intact.below (b:=a) (m:=[]) h (by simp) _ g
  | fresh a b i _ =>
    rw [Guard] at h
    intro x g
    rw [stack] at g
    rcases List.mem_append.mp g with k|k
    · exact i h.1 _ k
    · obtain rfl : x=b := List.mem_singleton.mp k
      exact h.2.1

theorem Guard.head (h : Guard r d) : Proper r (anchor d) := by
  induction d with
  | old => exact h
  | fresh a b i _ => rw [Guard] at h;exact i h.1

theorem Guard.off (h : Guard r d) : Silent ((outside d).map erase) := by
  induction d with
  | old => simp [outside,Silent]
  | fresh a b i _ =>
    rw [Guard] at h
    intro x g
    rw [outside,List.map_append,List.map_singleton] at g
    rcases List.mem_append.mp g with k|k
    · exact i h.1 _ k
    · obtain rfl : x=erase b := List.mem_singleton.mp k
      exact h.2.2

theorem Guard.chain (h : Guard r d) (k : ∀ a∈m,Guard r a) (e : Silent (m.map erase)) :
    Guard r (push d m) := by
  induction m generalizing d with
  | nil => exact h
  | cons a m ih =>
    apply ih (d:=fresh d a)
    · exact ⟨h,k a (by simp),e _ (by simp)⟩
    · exact fun _ u => k _ (List.mem_cons_of_mem _ u)
    · exact fun _ u => e _ (List.mem_cons_of_mem _ u)

#print axioms Relay.Tagged.noneAlong
#print axioms Relay.Tagged.along
#print axioms Relay.Tagged.start
#print axioms Relay.Tagged.Guard.inner
#print axioms Relay.Tagged.Guard.head
#print axioms Relay.Tagged.Guard.off
#print axioms Relay.Tagged.Guard.chain
end Relay.Tagged
