import RelayBranching

/- A shape requests physical splits. Missing records stop their own arm
   regardless of deeper requests. All fields are witnesses in one term. -/
namespace Relay.Canopy
open Rows Service Bare Bare.Tree Compile
open Growth (LargePath)
open Blocks (Version)
open _root_.Relay.Cycle (scan config image)
open ROM (little rename)
open Search (Bits)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y : Tree}

inductive Shape where
  | leaf
  | fork (left right : Shape)

inductive Extends : Shape → Shape → Prop where
  | leaf (t) : Extends .leaf t
  | fork {l r l' r'} : Extends l l' → Extends r r' → Extends (.fork l r) (.fork l' r')

def Edge (v : Version) (p : Fin n) (M : ROM.Machine n)
    (P : Tape.Cfg n → List Nat → Tree → Prop) (c : Tape.Cfg n) (i : Bool) (x : Tree) :=
  match M i c.q c.a with
  | none => Done v (Cycle.result c) x
  | some (z,w,d) => P (Tape.move c z w d) (packet p z w d) x

def Real (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) :
    Shape → Tape.Cfg n → List Nat → Tree → Prop
  | .leaf => Node v p M u
  | .fork l r => fun c ids x => ∃ a b tail, x=duo a b tail ∧ Detach.Both tail (ids++[8]) [] ∧
      Edge v p M (Real v p M u l) c false a ∧ Edge v p M (Real v p M u r) c true b

def Lifts (P Q : Tape.Cfg n → List Nat → Tree → Prop) :=
  ∀ {c ids x}, P c ids x → ∃ y, Free.Path x y ∧ Q c ids y

theorem onEdge {P Q : Tape.Cfg n → List Nat → Tree → Prop} {i}
    (h : Lifts P Q) (g : Edge v p M P c i x) : ∃ y, Free.Path x y ∧ Edge v p M Q c i y := by
  unfold Edge at g ⊢
  cases e : M i c.q c.a with
  | none => rw [e] at g; exact ⟨_,.nil _,g⟩
  | some a => obtain ⟨z,w,d⟩ := a;rw [e] at g; exact h g

theorem joint {l r l' r' : Shape} (h : Lifts (Real v p M u l) (Real v p M u l'))
    (k : Lifts (Real v p M u r) (Real v p M u r')) :
    Lifts (Real v p M u (.fork l r)) (Real v p M u (.fork l' r')) := by
  intro c ids x g
  rw [Real] at g ⊢
  obtain ⟨a,b,tail,rfl,f,e,d⟩ := g
  obtain ⟨_,s,w⟩ := onEdge (P:=Real v p M u l) (Q:=Real v p M u l') h e
  obtain ⟨_,t,z⟩ := onEdge (P:=Real v p M u r) (Q:=Real v p M u r') k d
  exact ⟨_,Free.under (s.pair t) (Free.same tail),_,_,_,rfl,f,w,z⟩

theorem grow (law : Laws v) (q : Shape) : Lifts (Node v p M u) (Real v p M u q) := by
  induction q with
  | leaf => exact fun g => ⟨_,.nil _,g⟩
  | fork l r hl hr =>
    intro c ids x g
    obtain ⟨a,b,t,f,k,s,h⟩ := both law g
    have e : Real v p M u (.fork .leaf .leaf) c ids (duo a b t) := by
      exact ⟨_,_,_,rfl,k,s,h⟩
    obtain ⟨_,path,res⟩ := joint (l:=.leaf) (r:=.leaf) hl hr e
    exact ⟨_,f.trans path,res⟩

theorem extend (law : Laws v) {a b} (h : Extends a b) :
    Lifts (Real v p M u a) (Real v p M u b) := by
  induction h with
  | leaf t => exact grow law t
  | fork _ _ ih jh => exact joint ih jh

def Cut (v : Version) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (q : Shape) (t : Tree) :=
  ∃ x, t=Contract.chain x (extra v (image p M u) w) ∧ Real v p M u q (Contract.input p w) [] x

theorem materialize (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (q : Shape) :
    ∃ t, Free.Path (machine v (image p M u) w) t ∧ Cut v p M u w q t := by
  obtain ⟨_,f,g⟩ := Canopy.first law p M u w
  obtain ⟨_,path,res⟩ := grow law q g
  exact ⟨_,f.trans (Free.under path (Free.same _)),_,rfl,res⟩

theorem more (law : Laws v) {w a b} (e : Extends a b) (h : Cut v p M u w a x) :
    ∃ y, Free.Path x y ∧ Cut v p M u w b y := by
  obtain ⟨_,rfl,g⟩ := h
  obtain ⟨_,path,res⟩ := extend law e g
  exact ⟨_,Free.under path (Free.same _),_,rfl,res⟩

#print axioms Relay.Canopy.onEdge
#print axioms Relay.Canopy.joint
#print axioms Relay.Canopy.grow
#print axioms Relay.Canopy.extend
#print axioms Relay.Canopy.materialize
#print axioms Relay.Canopy.more
end Relay.Canopy
