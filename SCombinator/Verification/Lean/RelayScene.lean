import RelayHinge

/- Scene records the adjacency of the branch application to the first
   successful 8. This extra condition will allow a literal tree traversal. -/
namespace Relay.Look
open Bare Bare.Tree Service Canopy
open Contract (chain)
open Markers (note Detached)
open Blocks (Version)
open Search (Bits)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y a b : Tree} {r : List Tree}

def Placed (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) :
    Shape → Tape.Cfg n → List Nat → Tree → Prop
  | .leaf => Node v p M u
  | .fork l r => fun c ids x => ∃ a b tail, x=duo a b tail ∧ Hinge tail ids ∧ Detach.Both tail (ids++[8]) [] ∧
      Edge v p M (Placed v p M u l) c false a ∧ Edge v p M (Placed v p M u r) c true b


theorem glue {l r l' r' : Shape} (h : Lifts (Placed v p M u l) (Placed v p M u l'))
    (k : Lifts (Placed v p M u r) (Placed v p M u r')) :
    Lifts (Placed v p M u (.fork l r)) (Placed v p M u (.fork l' r')) := by
  intro c ids x g
  rw [Placed] at g ⊢
  obtain ⟨a,b,tail,rfl,pin,f,e,d⟩ := g
  obtain ⟨_,s,w⟩ := onEdge (P:=Placed v p M u l) (Q:=Placed v p M u l') h e
  obtain ⟨_,t,z⟩ := onEdge (P:=Placed v p M u r) (Q:=Placed v p M u r') k d
  exact ⟨_,Free.under (s.pair t) (Free.same tail),_,_,_,rfl,pin,f,w,z⟩

theorem expand (law : Laws v) (q : Shape) : Lifts (Node v p M u) (Placed v p M u q) := by
  induction q with
  | leaf => exact fun g => ⟨_,.nil _,g⟩
  | fork l r hl hr =>
    intro c ids x g
    obtain ⟨a,b,t,f,k,pin,s,h⟩ := present law g
    have e : Placed v p M u (.fork .leaf .leaf) c ids (duo a b t) := by
      exact ⟨_,_,_,rfl,pin,k,s,h⟩
    obtain ⟨_,path,res⟩ := glue (l:=.leaf) (r:=.leaf) hl hr e
    exact ⟨_,f.trans path,res⟩

theorem enlarge (law : Laws v) {a b} (h : Extends a b) :
    Lifts (Placed v p M u a) (Placed v p M u b) := by
  induction h with
  | leaf t => exact expand law t
  | fork _ _ ih jh => exact glue ih jh

def Scene (v : Version) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (q : Shape) (t : Tree) :=
  ∃ x, t=Contract.chain x (extra v (Cycle.image p M u) w) ∧ Placed v p M u q (Contract.input p w) [] x

theorem arrange (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (q : Shape) :
    ∃ t, Free.Path (Compile.machine v (Cycle.image p M u) w) t ∧ Scene v p M u w q t := by
  obtain ⟨_,f,g⟩ := Canopy.first law p M u w
  obtain ⟨_,path,res⟩ := expand law q g
  exact ⟨_,f.trans (Free.under path (Free.same _)),_,rfl,res⟩

theorem extendScene (law : Laws v) {w a b} (e : Extends a b) (h : Scene v p M u w a x) :
    ∃ y, Free.Path x y ∧ Scene v p M u w b y := by
  obtain ⟨_,rfl,g⟩ := h
  obtain ⟨_,path,res⟩ := enlarge law e g
  exact ⟨_,Free.under path (Free.same _),_,rfl,res⟩


theorem atEdge {P Q : Tape.Cfg n → List Nat → Tree → Prop} {i}
    (h : ∀ c ids x, P c ids x → Q c ids x)
    (g : Edge v p M P c i x) : Edge v p M Q c i x := by
  unfold Edge at g ⊢
  cases e : M i c.q c.a with
  | none => rw [e] at g; exact g
  | some a => obtain ⟨z,w,d⟩ := a;rw [e] at g; exact h _ _ _ g

theorem project {q : Shape} (g : Placed v p M u q c ids x) : Real v p M u q c ids x := by
  induction q generalizing c ids x with
  | leaf => exact g
  | fork l r hl hr =>
    rw [Placed] at g
    obtain ⟨a,b,t,rfl,_,f,z,w⟩ := g
    exact ⟨_,_,_,rfl,f,atEdge (P:=Placed v p M u l) (Q:=Real v p M u l) (fun _ _ _ => hl) z,
      atEdge (P:=Placed v p M u r) (Q:=Real v p M u r) (fun _ _ _ => hr) w⟩

#print axioms Relay.Look.glue
#print axioms Relay.Look.expand
#print axioms Relay.Look.enlarge
#print axioms Relay.Look.arrange
#print axioms Relay.Look.extendScene
#print axioms Relay.Look.project
end Relay.Look
