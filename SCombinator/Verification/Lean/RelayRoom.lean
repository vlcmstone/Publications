import RelayPhysicalView
import RelaySpare

/- The core is on a prepared cut. The startup residue has an independent
   reserve for strictly positive silent delays. This is a chosen family
   of representatives, not an extension claim about all reducts. -/
namespace Relay.Report
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}

open Canopy (Shape Extends)
open Forest (has Stage)
open Contract (chain)

def outer (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) :=
  Service.extra v (Cycle.image p M (Blocks.trailer p)) w

def Room (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (q : Shape) (x : Tree) :=
  ∃ l r, q=.fork l r ∧ ∃ t a b,
    Path (seed v p M w) (chain t (outer v p M w)) ∧
    Stage v p M (Blocks.trailer p) l r (Contract.input p w) [] t ∧
    Rel (outer v p M w) [a,b] ∧ Spare.Reserve a ∧ x=app (app t a) b
variable {q d : Shape}

theorem room (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (l r : Shape) :
    ∃ x, Room v p M w (.fork l r) x := by
  obtain ⟨_,f,t,rfl,k⟩ := Forest.realize (Canopy.certified v) p M (Blocks.trailer p) w l r
  exact ⟨_,l,r,rfl,t,_,_,f,k,Free.same _,Spare.slot v _,rfl⟩

theorem Room.path (h : Room v p M w q x) : Path (seed v p M w) x := by
  obtain ⟨_,_,_,t,_,_,f,_,k,_,rfl⟩ := h
  exact f.trans (Free.under (.nil t) k)

theorem Room.exactAt (h : Room v p M w q x) (s : Bits) :
    observe n x s=(bif has q s then Forest.source M s (Contract.input p w) else none) := by
  have g := Fibre.knows v p M w h.path s
  obtain ⟨l,r,rfl,t,a,b,f,h,k,_,rfl⟩ := h
  have form : Forest.Form v p M w (has (.fork l r)) (chain t (outer v p M w)) :=
    ⟨f,l,r,rfl,t,rfl,h⟩
  have safe := Markers.Guard.physical v _ _ f
  rw [g,← Forest.exactAt form s,Fibre.knows v p M w f]
  exact (SignalPath.suffix _ _ _ safe k t s).trans
    (SignalPath.suffix _ _ _ safe (Free.same _) t s).symm

theorem Room.delay (h : Room v p M w q x) :
    ∃ y, Step x y ∧ Room v p M w q y := by
  obtain ⟨l,r,rfl,t,a,b,f,g,k,z,rfl⟩ := h
  obtain ⟨y,e,d⟩ := z.more
  have j : Rel [a,b] [y,b] := .cons (.more e (.nil _)) (Free.same _)
  exact ⟨_,.left b (.right t e),l,r,rfl,t,y,b,f,g,Cone.compose k j,d,rfl⟩

theorem Room.extend (h : Room v p M w q x) (e : Extends q d) :
    ∃ y, Path x y ∧ Room v p M w d y := by
  obtain ⟨l,r,rfl,t,a,b,f,g,k,z,rfl⟩ := h
  cases e with
  | fork i j =>
    obtain ⟨u,s,m⟩ := Forest.combine (Forest.advance (Canopy.certified v) i)
      (Forest.advance (Canopy.certified v) j) g
    exact ⟨_,Free.under s (Free.same [a,b]),_,_,rfl,u,a,b,
      f.trans (Free.under s (Free.same _)),m,k,z,rfl⟩

#print axioms Relay.Report.room
#print axioms Relay.Report.Room.path
#print axioms Relay.Report.Room.exactAt
#print axioms Relay.Report.Room.delay
#print axioms Relay.Report.Room.extend
end Relay.Report
