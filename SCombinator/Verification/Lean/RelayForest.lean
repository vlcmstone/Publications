import RelayWaitArm

/- Here Shape.leaf on an incoming edge means no visible child. A child
   at Shape.fork is requested. An absent action stops that child. -/
namespace Relay.Forest
open Bare Bare.Tree Service Canopy
open Contract (chain)
open Look (Hinge spot walk arms scan)
open Blocks (Version)
open Search (Bits)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y a b : Tree} {i : Bool} {l r : Shape}

def Side (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) : Shape → Family n
  | .leaf => Wait v p M u
  | .fork l r => Edge v p M (Pair (Side v p M u l) (Side v p M u r))

def Stage (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (l r : Shape) :=
  Pair (Side v p M u l) (Side v p M u r)

def Advances (P Q : Family n) :=
  ∀ c i x, P c i x → ∃ y, Free.Path x y ∧ Q c i y

theorem combine {A B C D : Family n} (f : Advances A C) (g : Advances B D) :
    Lifts (Pair A B) (Pair C D) := by
  intro c ids x h
  obtain ⟨a,b,t,rfl,k,d,p,q⟩ := h
  obtain ⟨_,s,j⟩ := f _ _ _ p
  obtain ⟨_,u,w⟩ := g _ _ _ q
  exact ⟨_,Free.under (s.pair u) (Free.same t),_,_,_,rfl,k,d,j,w⟩

theorem choose (law : Laws v) (q : Shape) : Advances (Wait v p M u) (Side v p M u q) := by
  induction q with
  | leaf => exact fun _ _ _ g => ⟨_,.nil _,g⟩
  | fork l r hl hr =>
    intro c i x g
    obtain ⟨_,_,_,y,h,k⟩ := g
    have d : Edge v p M (Node v p M u) c i y := k
    have w : Lifts (Node v p M u) (Stage v p M u l r) := by
      intro c ids x g
      obtain ⟨_,a,b⟩ := prepare law g
      obtain ⟨_,t,z⟩ := combine hl hr b
      exact ⟨_,a.trans t,z⟩
    obtain ⟨_,t,f⟩ := onEdge (P:=Node v p M u) (Q:=Stage v p M u l r) w d
    exact ⟨_,h.trans t,f⟩

theorem advance (law : Laws v) (h : Extends l r) :
    Advances (Side v p M u l) (Side v p M u r) := by
  induction h with
  | leaf t => exact choose law t
  | @fork a b s t _ _ ha hb =>
    intro c i x g
    exact onEdge (P:=Stage v p M u a b) (Q:=Stage v p M u s t) (combine ha hb) g

def Root (v : Version) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (l r : Shape) (t : Tree) :=
  ∃ x, t=chain x (extra v (Cycle.image p M u) w) ∧ Stage v p M u l r (Contract.input p w) [] x

theorem realize (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (l r : Shape) :
    ∃ t, Free.Path (Compile.machine v (Cycle.image p M u) w) t ∧ Root v p M u w l r t := by
  obtain ⟨_,f,g⟩ := Canopy.first law p M u w
  obtain ⟨_,a,b⟩ := prepare law g
  obtain ⟨_,d,k⟩ := combine (choose law l) (choose law r) b
  exact ⟨_,f.trans (Free.under (a.trans d) (Free.same _)),_,rfl,k⟩

theorem extend (law : Laws v) {w l' r'} (f : Extends l l') (g : Extends r r')
    (h : Root v p M u w l r x) : ∃ y, Free.Path x y ∧ Root v p M u w l' r' y := by
  obtain ⟨_,rfl,k⟩ := h
  obtain ⟨_,a,b⟩ := combine (advance law f) (advance law g) k
  exact ⟨_,Free.under a (Free.same _),_,rfl,b⟩

#print axioms Relay.Forest.combine
#print axioms Relay.Forest.choose
#print axioms Relay.Forest.advance
#print axioms Relay.Forest.realize
#print axioms Relay.Forest.extend
end Relay.Forest
