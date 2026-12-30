import RelayInvoice

/- Finite checks end before reaching either of two arbitrary continuations.
   Thus the very same certificate works in a different surrounding bank. -/
namespace Relay.Segment
open Bare Bare.Tree Input
open Invoice (Instr render parse)
open Machine (Eval)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Pos where
  head : Instr
  left : List Instr
  right : List Instr
def expose (a : Pos) := (render a.head,a.left.map render,a.right.map render)
def start (k : Tree) (l r : List Tree) : Pos := ⟨parse k,l.map parse,r.map parse⟩
def tick : Pos → Option Pos
  | ⟨.add k h,l,r⟩ => some ⟨k,h::l,h::r⟩
  | ⟨.left,h::l,r⟩ => some ⟨h,l,r⟩
  | ⟨.right,l,h::r⟩ => some ⟨h,l,r⟩
  | ⟨.peek,l,h::r⟩ => some ⟨h,l,h::r⟩
  | _ => none
def run : Nat → Pos → Option Pos
  | 0,u => some u
  | n+1,u => (tick u).bind (run n)

abbrev Triple := Tree × List Tree × List Tree
def Then (a b : Triple) :=
  ∀ (l r : List Tree) {bit out}, Eval b.1 (b.2.1++l) (b.2.2++r) bit out →
    Eval a.1 (a.2.1++l) (a.2.2++r) bit out
def Seg (f : Tree) (l r : List Tree) (g : Tree) (u w : List Tree) :=
  Then (f,l,r) (g,u,w)
theorem transition {x y} (e : tick x = some y) : Then (expose x) (expose y) := by
  intro l r b o g
  rcases x with ⟨k,L,R⟩
  cases k with
  | add f h =>
    change some (Pos.mk f (h::L) (h::R)) = some y at e
    cases e
    exact .put (Invoice.large h) (Invoice.large f) g
  | left =>
    cases L with
    | nil => contradiction
    | cons h L =>
      change some (Pos.mk h L R) = some y at e
      cases e
      exact .left g
  | right =>
    cases R with
    | nil => contradiction
    | cons h R =>
      change some (Pos.mk h L R) = some y at e
      cases e
      exact .right g
  | peek =>
    cases R with
    | nil => contradiction
    | cons h R =>
      change some (Pos.mk h L (h::R)) = some y at e
      cases e
      exact .peek g

theorem steps {n x y} (e : run n x = some y) : Then (expose x) (expose y) := by
  induction n generalizing x with
  | zero => cases e; intro _ _ _ _ h; exact h
  | succ n ih =>
    rw [run] at e
    cases h : tick x with
    | none => rw [h] at e; contradiction
    | some u =>
      rw [h] at e
      have g := ih (x:=u) e
      intro l r b o f
      exact transition h l r (g l r f)
def Certificate (n : Nat) (k : Tree) (l r : List Tree) (f : Tree) (u w : List Tree) :=
  expose (start k l r) = (k,l,r) ∧ (run n (start k l r)).map expose = some (f,u,w)
theorem via (n : Nat) {k l r f u w} (h : Certificate n k l r f u w) : Seg k l r f u w := by
  obtain ⟨a,b⟩ := h
  cases e : run n (start k l r) with
  | none => rw [e] at b; contradiction
  | some y =>
    rw [e] at b
    have d : expose y = (f,u,w) := Option.some.inj b
    have q := steps e
    rw [a,d] at q
    exact q

#print axioms Relay.Segment.transition
#print axioms Relay.Segment.steps
#print axioms Relay.Segment.via
end Relay.Segment
