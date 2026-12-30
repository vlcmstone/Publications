import F50Location
import F50Queries

/- Only the implication about restarts in a currently invisible site
   remains for the numerical radius. Productivity of an exposed site
   follows from its mounted left arm. -/
namespace Fixed50.Window
open Bare Bare.Tree Relay Physical Free
open Sites (At Local)
open Backwards (Kept)
open Relay.Early (Seek Mount)
open Relay.Fibre (Live)
open Contract (chain)
open Relay.Look (arms scan)
open Relay.Question (DFA found)
open Relay.Occurrence (Surprise Region)
open Relay.Tagged (Restart)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n m : Nat} {B x y a b : Tree} {q : Fin n} {M : ROM.Machine n}
  {w z : Word} {r : List Tree}

def Bound (B : Tree) :=
  ∀ {x}, At B x → ∀ u l, Path x (chain u l) → Live u → Surprise (chain u l) → Restart u

theorem protectedSite (law : Local (seed w)) (h : At (seed w) x) : Kept x := by
  induction h with
  | start p => exact Backwards.start w p
  | arm e s j bit ih =>
    obtain ⟨_,m⟩ := law.pair e s j
    have d := Sites.inside m (ih.down s.path)
    cases bit
    · exact d.1
    · exact d.2

theorem region (bound : Bound B) (h : At B x) (s : Seek x y) (m : Mount y a b r) :
    Region (fun _ => True) x := by
  have g : Live y := by
    rw [m.1]
    exact (m.2.1.ap b).extra r
  exact ⟨g.up s.path,bound h,fun _ _ _ _ _ => ⟨trivial,trivial⟩⟩

theorem resolve (law : Local (seed w)) (bound : Bound (seed w)) :
    Queries.Locations (seed w) := by
  intro x y a b h s j
  obtain ⟨r,m⟩ := law.pair h s j
  exact (Location.exactSearch (region bound h s m) (protectedSite law h) (law.search h) m).mp s

theorem budget (law : Local (seed w)) (bound : Bound (seed w)) (h : At (seed w) x)
    (s : Seek x y) (j : arms (Relay.Look.scan y).2=some (a,b)) :
    Early.search (19*Physical.height x) x=some y :=
  Budget.local_head_budget (resolve law bound h s j)

theorem query (Q : DFA n m) (g : 0<n)
    (law : Local (atInput q M z)) (bound : Bound (atInput q M z))
    (h : Path (atInput q M z) x) :
    Column.Recognized (Queries.accepts Q g) ∧
    (Queries.accepts Q g x=true ↔ found Q Q.start (View.W n x)) ∧
    (∀ s, View.W n x s=Radius.reader (ROM.zero q) s (Contract.input (ROM.zero q) z)
      (Radius.inspect x)) :=
  ⟨Queries.recognized Q g,Queries.exactW Q g law
    (resolve (w:=channel (file q M) z) law bound) h⟩

#print axioms Fixed50.Window.protectedSite
#print axioms Fixed50.Window.region
#print axioms Fixed50.Window.resolve
#print axioms Fixed50.Window.budget
#print axioms Fixed50.Window.query
end Fixed50.Window
