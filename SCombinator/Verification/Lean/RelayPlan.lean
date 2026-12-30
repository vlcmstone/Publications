import RelayShelter
import BeaconOuter

/- A bound that works after any preliminary free development. The
   critical path adds consecutive costs and takes a maximum at forks. -/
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

theorem steps (x : Tree) {i j : Nat} (e : i≤j) : Path (rounds x i) (rounds x j) :=
  Beacon.span (f:=rounds x) (fun _ => outerPath _) e

theorem add (x : Tree) (i j : Nat) : rounds x (i+j)=rounds (rounds x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,rounds,ih];rfl

theorem appOuter (h : Live x) (y : Tree) : outer (app x y)=app (outer x) (outer y) := by
  have b := h.wide
  rw [outer]
  cases x with
  | S => contradiction
  | app f g =>
    cases f with
    | S => simp [ar] at b
    | app t u =>
      cases t with
      | S => simp [ar] at b
      | app => rfl

theorem together (h : Live x) (y : Tree) (k : Nat) :
    rounds (app x y) k=app (rounds x k) (rounds y k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rounds,ih,appOuter (h.down (steps x (Nat.zero_le k)))]
    rfl

def Cost (k : Nat) (x y : Tree) :=
  Path x y ∧ ∀ t, Path x t → Path y (rounds t k)

theorem Cost.wait (g : Cost k x y) (l : k≤m) : Cost m x y :=
  ⟨g.1,fun t f => (g.2 t f).trans (steps t l)⟩

theorem Cost.follow (g : Cost k x y) (h : Cost m y z) : Cost (k+m) x z := by
  refine ⟨g.1.trans h.1,?_⟩
  intro t p
  rw [add]
  exact h.2 _ (g.2 t p)

theorem Cost.fork (g : Cost k x y) (h : Cost m a b) (l : Live x) :
    Cost (max k m) (app x a) (app y b) := by
  refine ⟨g.1.pair h.1,?_⟩
  intro t p
  obtain ⟨_,_,rfl,i,j⟩ := Fibre.apart l p
  rw [together (l.down i)]
  exact ((g.wait (Nat.le_max_left _ _)).2 _ i).pair ((h.wait (Nat.le_max_right _ _)).2 _ j)

theorem unit (x : Tree) : Cost 0 x x := ⟨.nil _,fun _ p => p⟩
theorem head (h : H x=some y) : Cost 1 x y := by
  refine ⟨.more (Free.headStep h) (.nil _),?_⟩
  intro t f
  rcases Cone.splitPath f with g | ⟨_,k,p⟩
  · obtain ⟨_,a,b⟩ := Beacon.pushH g h
    have q : 3≤ar t := Nat.le_of_not_gt (fun e => by rw [(inactive _ e).1] at a;contradiction)
    obtain ⟨_,c,d⟩ := Beacon.outerProgress t q
    rw [c] at a
    cases a
    exact b.trans d
  · rw [k] at h; cases h
    exact p.trans (outerPath t)

theorem fast (g : LargePath 2 k x y) : Cost k x y := by
  induction g with
  | nil => exact unit _
  | go e _ _ ih => rw [Nat.add_comm]; exact (head e).follow ih

def Plan (x y : Tree) := ∃ k, Cost k x y
theorem Plan.path (g : Plan x y) : Path x y := g.choose_spec.1
theorem Plan.trans (g : Plan x y) (h : Plan y z) : Plan x z :=
  ⟨_,g.choose_spec.follow h.choose_spec⟩
theorem Plan.pair (g : Plan x y) (h : Plan a b) (l : Live x) : Plan (app x a) (app y b) :=
  ⟨_,g.choose_spec.fork h.choose_spec l⟩
theorem Plan.extra (g : Plan x y) (l : Live x) (s : List Tree) :
    Plan (chain x s) (chain y s) := by
  induction s generalizing x y with
  | nil => exact g
  | cons a r ih => exact ih (g.pair ⟨_,unit a⟩ l) (l.ap a)

#print axioms Relay.Schedule.together
#print axioms Relay.Schedule.Cost.follow
#print axioms Relay.Schedule.Cost.fork
#print axioms Relay.Schedule.head
#print axioms Relay.Schedule.fast
#print axioms Relay.Schedule.Plan.extra
end Relay.Schedule
