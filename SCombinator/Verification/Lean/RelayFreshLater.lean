import RelayFreshDoor

/- Independently reduced operands cannot force the lookahead to
   materialize an extra branch immediately after the physical split. -/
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
open Early (Clear Later Mount Promise Patch)

theorem Arm.later (law : Laws v) (g : Arm v p M u c i (x,[])) (h : Rim x y) :
    Later y := by
  have j : Develop (x,[]) y := ⟨y,[],rfl,h,.nil⟩
  unfold Arm at g
  split at g
  · obtain ⟨_,f,k⟩ := g
    obtain ⟨z,e,q⟩ := f.copy _ j
    have d := Fibre.finish k q.path
    exact ⟨z,e,fun a => a.2 d.2.1,by rw [d.1];rfl⟩
  · obtain ⟨_,f,k⟩ := g
    obtain ⟨_,_,m,t,_⟩ := focus law k
    obtain ⟨z,e,q⟩ := (f.join m).copy _ j
    exact ⟨z,e,(t.read q).2⟩

theorem Arm.still {P : Tree → Prop} (law : Laws v) (g : Arm v p M u c i (x,[]))
    (h : Rim x y) (f : Promise P y) : Patch y y :=
  (g.later law h).still f

def Children (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits)
    (c : Tape.Cfg n) (br : Bool → Tree) := ∀ j, Arm v p M u c j (br j,[])

theorem Door.patch (law : Laws v) (e : Door ids t br) (h : Children v p M u c br)
    (q : Develop t x) (g : Promise (Early.Child v p M u) x) :
    ∃ a b r, H x=some (duo a b r) ∧ Mount (duo a b r) a b r ∧
      Path (br false) a ∧ Path (br true) b ∧ spot p c a=none ∧ spot p c b=none ∧
      Patch (duo a b r) (duo a b r) := by
  obtain ⟨a,b,r,d,m,f,k,i,j⟩ := e.expose q ((h false).live law)
  have w : Path x (duo a b r) := .more (headStep d) (.nil _)
  obtain ⟨_,_,a',b'⟩ := g.2 _ w a b m.read
  refine ⟨a,b,r,d,m,f.path,k.path,SignalPath.noneYet i,SignalPath.noneYet j,?_⟩
  exact .split (g.1.down w) (.stop (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩)))) m
    ((h false).still law f (Early.next law a')) ((h true).still law k (Early.next law b'))

#print axioms Relay.Fresh.Arm.later
#print axioms Relay.Fresh.Arm.still
#print axioms Relay.Fresh.Door.patch
end Relay.Fresh
