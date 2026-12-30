import RelayFreshGuide

/- The two fields from boot remain external even after arbitrary
   reductions in them. Neither the signal nor the first 8 changes. -/
namespace Relay.Fresh
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms spot)
open Contract
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r : List Tree}
open Early (Clear Later Mount Promise Patch Seek Child)
open Service (extra)
variable {j : Tree} {o : Bits}

theorem mountExtra (m : Mount x a b r) (g : Markers.safe (chain j (extra v o w)))
    (f : Rel (extra v o w) l) : Mount (chain x l) a b (r++l) := by
  refine ⟨?_,m.2.1,?_⟩
  · rw [m.1,duo,duo,Growth.cat]
  intro s d y z
  obtain ⟨_,_,rfl,i,k⟩ := SignalPath.strip d
  unfold duo
  rw [← Growth.cat,Fibre.skipBoot _ _ _ g (Cone.compose f k),Fibre.skipBoot _ _ _ g f]
  exact m.2.2 _ i _ _

theorem Panel.extra (h : Panel v p M u c x) (g : Markers.safe (chain j (Service.extra v o w)))
    (f : Rel (Service.extra v o w) l) : Panel v p M u c (chain x l) := by
  rcases h with ⟨_,_,_,m,k⟩|⟨d,y,_,_,_,e,m,k⟩
  · exact .inl ⟨_,_,_,mountExtra m g f,k⟩
  · exact .inr ⟨by rw [Fibre.skipBoot _ _ _ g f];exact d,
      _,_,_,_,(Growth.delta e l).1,mountExtra m g f,k⟩

theorem dropFlag (r l : List Tree) (e : Beacon.flag ∉ l) (d : Beacon.flag ∈ (r++l).drop 2) :
    Beacon.flag ∈ r.drop 2 := by
  cases r with
  | nil => exact (e (List.mem_of_mem_drop (show Beacon.flag ∈ l.drop 2 from d))).elim
  | cons a r =>
    cases r with
    | nil => exact (e (List.mem_of_mem_drop (show Beacon.flag ∈ l.drop 1 from d))).elim
    | cons b r => exact (List.mem_append.mp (show Beacon.flag ∈ r++l from d)).resolve_right e

theorem offExtra (f : Rel (extra v o w) l) (k : Beacon.On (chain x l)) : Beacon.On x := by
  have g : Rel (args (chain x (extra v o w)) []) (args (chain x l) []) := by
    rw [argsChain,argsChain,List.append_nil,List.append_nil]
    exact Free.preArgs x f
  have d := (Beacon.transport g 2).mpr k
  rw [argsChain,List.append_nil] at d
  have z : Beacon.flag ∉ extra v o w := by
    intro t
    rcases List.mem_cons.mp t with t|t
    · cases t
    · rcases List.mem_cons.mp t with t|t
      · cases t
      · cases t
  exact dropFlag (args x []) _ z (by rw [← BinaryShell.argCat,List.nil_append];exact d)

theorem Guide.extra (h : Guide v p M u c x) (e : Live x)
    (g : Markers.safe (chain j (Service.extra v o w))) :
    Guide v p M u c (chain x (Service.extra v o w)) := by
  intro z f k
  obtain ⟨y,r,rfl,t,l⟩ := Fibre.separate e f
  have q : ¬ Clear y := fun d =>
    k ⟨by rw [Fibre.skipBoot _ _ _ g l];exact d.1,fun j => d.2 (offExtra l j)⟩
  exact (h _ t q).extra g l

#print axioms Relay.Fresh.mountExtra
#print axioms Relay.Fresh.Panel.extra
#print axioms Relay.Fresh.offExtra
#print axioms Relay.Fresh.Guide.extra
end Relay.Fresh
