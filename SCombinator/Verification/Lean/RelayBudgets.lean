import RelayTiming

/- Build an exact finite presentation equipped with a uniform
   parallel bound. Waiting cursors retain their own head itinerary. -/
namespace Relay.Schedule
open Fibre (Live)
open Beacon (rounds outer outerPath)
open Bare Bare.Tree Free LeftmostH
open Contract (chain)
open Growth (LargePath)
open Blocks (Version)
open Search (Bits)
open Canopy (Shape Node Done Outcome)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d x y z t : Tree} {k m : Nat} {s r : List Tree}
  {n : Nat} {p : Fin n} {v : Version} {M : ROM.Machine n} {u w : Bits} {c : Tape.Cfg n}
  {ids : List Nat} {i : Bool} {l q : Shape}
open Forest (Wait Pair Stage Root Side Family quiet)
open Service (Laws duo extra forkJunction)
open Canopy (Edge scanStep)

def Fresh (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) : Family n :=
  fun c i x => 3≤ar x ∧ Look.scan x=([],none) ∧ ¬Beacon.On x ∧
    ∃ y, Plan x y ∧ Outcome v p M u c i y

theorem wait (g : Fresh v p M u c i x) : Wait v p M u c i x := by
  obtain ⟨a,b,d,_,f,z⟩ := g
  exact ⟨a,b,d,_,f.path,z⟩

theorem startPair (law : Laws v) (g : Node v p M u c ids x) :
    ∃ y, Plan x y ∧ Pair (Fresh v p M u) (Fresh v p M u) c ids y := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,q,d⟩ := scanStep p s r l (Cycle.image p M u)
  obtain ⟨_,_,_,f,w⟩ := Service.one law k h
  have eq : Service.add ids j=ids := ite_eq_right q
  rw [eq] at w
  obtain ⟨_,_,_,b,br,tail,rfl,both,pin,t⟩ := forkJunction law w d rfl
  have each (i : Bool) : ∃ y, Plan (br i) y ∧ Fresh v p M u (Cycle.config s r l) i y := by
    obtain ⟨_,_,_,path,g⟩ := t i
    obtain ⟨a,e,z⟩ := quiet g
    exact ⟨_,⟨_,fast path⟩,a,e,z,routeArm law s r l i g⟩
  obtain ⟨_,a,z⟩ := each false
  obtain ⟨_,d,t⟩ := each true
  have live := (Fibre.waitArm law (wait z)).up a.path
  have move := a.pair d live
  have root : Plan x _ := ⟨_,fast (Drive.comp f b)⟩
  exact ⟨_,root.trans (move.extra (live.ap _) tail),
    _,_,_,rfl,pin,both,z,t⟩


def ReadyFor (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (l : Shape) :=
  ∀ {c i x}, Fresh v p M u c i x → ∃ y, Plan x y ∧ Side v p M u l c i y

theorem two (law : Laws v) (a : ReadyFor v p M u l) (b : ReadyFor v p M u q)
    (g : Node v p M u c ids x) :
    ∃ y, Plan x y ∧ Stage v p M u l q c ids y := by
  obtain ⟨_,h,_,_,t,rfl,k,d,p₀,p₁⟩ := startPair law g
  obtain ⟨_,j,f⟩ := a p₀
  obtain ⟨_,k',w⟩ := b p₁
  have e := Fibre.waitArm law (wait p₀)
  exact ⟨_,h.trans ((j.pair k' e).extra (e.ap _) t),_,_,_,rfl,k,d,f,w⟩

theorem readyFor (law : Laws v) (l : Shape) : ReadyFor v p M u l := by
  induction l with
  | leaf => exact fun g => ⟨_,⟨_,unit _⟩,wait g⟩
  | fork l q a b =>
    intro c i x g
    obtain ⟨_,_,_,t,f,d⟩ := g
    unfold Outcome at d
    simp only [Side,Edge]
    cases z : M i c.q c.a with
    | none => rw [z] at d; exact ⟨_,f,d⟩
    | some m =>
      obtain ⟨j,w,b'⟩ := m
      rw [z] at d
      obtain ⟨_,h,k⟩ := two law a b d
      exact ⟨_,f.trans h,k⟩

theorem tree (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (l q : Shape) :
    ∃ t, Plan (Compile.machine v (Cycle.image p M u) w) t ∧ Root v p M u w l q t := by
  obtain ⟨_,h,g⟩ := routeInit law (Cycle.image p M u) w
  have z : Node v p M u (Contract.input p w) [] _ := ⟨_,Cycle.init p M u w,g⟩
  obtain ⟨_,a,b⟩ := two law (readyFor law l) (readyFor law q) z
  exact ⟨_,h.trans (a.extra (Fibre.node law z) _),_,rfl,b⟩

#print axioms Relay.Schedule.wait
#print axioms Relay.Schedule.startPair
#print axioms Relay.Schedule.two
#print axioms Relay.Schedule.readyFor
#print axioms Relay.Schedule.tree
end Relay.Schedule
