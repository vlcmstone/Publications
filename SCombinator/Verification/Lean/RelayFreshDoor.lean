import RelayFreshErase
import RelayAwait

/- A pending cut and an exposed cut exhaust its descendants. When
   crossing a pending cut, both freshly created arms have no answer. -/
namespace Relay.Fresh
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms spot)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r : List Tree}
open Early (Clear Later Mount)

theorem Door.read (h : Door ids t br) (j : Develop t x) :
    scan x=(ids,(scan x).2) ∧ ¬ Clear x ∧ arms (scan x).2=none := by
  obtain ⟨f,g,a,e,_,_,o,k,n,_⟩ := h
  obtain ⟨b,r,rfl,m,u⟩ := j
  rw [e] at m
  obtain ⟨d,y,z,rfl,_,_,_⟩ := m.three
  have v := Fibre.held n k o u (app (app S d) y) z
  change scan (duo (app (app S d) y) z r)=_ ∧
    ¬ Clear (duo (app (app S d) y) z r) ∧ arms (scan (duo (app (app S d) y) z r)).2=none
  unfold Clear
  change scan (duo (app (app S d) y) z r)=(ids,(scan (duo (app (app S d) y) z r)).2) ∧ _
  rw [v]
  exact ⟨rfl,(fun j => by cases j.1),rfl⟩

theorem Door.full (h : Door ids t br) (f : Live (br false)) :
    Mount (duo (br false) (br true) t.2) (br false) (br true) t.2 := by
  obtain ⟨_,_,_,_,_,_,o,k,n,_⟩ := h
  refine ⟨rfl,f,fun r j x y => ?_⟩
  rw [Fibre.held n k o j,Fibre.held n k o (same _)]

theorem Door.step (h : Door ids t br) :
    H (atLevel t)=some (duo (br false) (br true) t.2) := by
  obtain ⟨f,g,a,e,i,j,_⟩ := h
  unfold atLevel
  rw [e,i,j]
  exact (Growth.delta (show H (app (app (app S f) g) a) =
      some (app (app f a) (app g a)) from rfl) t.2).1

theorem Door.shape (h : Door ids t br) (p : Path (atLevel t) x) :
    Develop t x ∨ Path (duo (br false) (br true) t.2) x := by
  rcases Cone.splitPath p with u|⟨_,e,q⟩
  · obtain ⟨b,r,rfl,d,m⟩ := SignalPath.split (x:=t.1) (l:=t.2) u
    refine .inl ⟨b,r,rfl,?_,m⟩
    obtain ⟨f,g,a,e,_⟩ := h
    rw [e] at d ⊢
    have eq : chain S (args b [])=b := Contract.build b []
    generalize args b []=l at eq d
    change Rel [f,g,a] l at d
    cases d with
    | cons i j =>
      cases j with
      | cons j k =>
        cases k with
        | cons m n =>
          cases n
          subst b
          exact .keep (((Path.nil _).pair i).pair j) m
  · rw [h.step] at e;cases e;exact .inr q

theorem Door.expose (h : Door ids t br) (j : Develop t x) (q : Live (br false)) :
    ∃ a b r, H x=some (duo a b r) ∧ Mount (duo a b r) a b r ∧
      Rim (br false) a ∧ Rim (br true) b ∧ SignalPath.Hidden [] a ∧ SignalPath.Hidden [] b := by
  obtain ⟨f,g,a,e,i,j',o,k,n,c⟩ := h
  obtain ⟨b,r,rfl,m,u⟩ := j
  rw [e] at m
  obtain ⟨d,y,v,p,s⟩ := crossing m
  rw [← i] at p
  rw [← j'] at s
  refine ⟨d,y,r,(Growth.delta v r).1,⟨rfl,q.down p.path,?_⟩,p,s,c _ _ p,c _ _ s⟩
  intro l t x z
  rw [Fibre.held n k o (Cone.compose u t),Fibre.held n k o u]

#print axioms Relay.Fresh.Door.read
#print axioms Relay.Fresh.Door.full
#print axioms Relay.Fresh.Door.step
#print axioms Relay.Fresh.Door.shape
#print axioms Relay.Fresh.Door.expose
end Relay.Fresh
