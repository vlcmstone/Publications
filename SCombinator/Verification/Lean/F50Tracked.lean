import F50TrackBoot
import F50VisitsTree
import F50Window

/- A child is an independent descendant of the corresponding physical
   writer from a cut of this table. It needs no sibling at a common time. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Level atLevel)
open Relay.Occurrence (Region Stage Door)
open Relay.Question (DFA found)
open Relay.Early (Seek)
open Relay.Look (arms scan)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n m : Nat} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u : Tree} {i : Bool} {t : Level}

def Side (p : Fin n) (M : ROM.Machine n) (x : Tree) :=
  ∃ c i k, Next p M c i (Gate.arm i k,[]) ∧ Path (Gate.arm i k) x

theorem atDoor (e : Door ids t (fun i => Gate.arm i u))
    (j : ∀ i, Next p M c i (Gate.arm i u,[])) : Stage (Side p M) t := by
  have h : Fresh.Door ids t (fun i => Gate.arm i u) := e
  have a := Journal.productive false u
  have b := e.active a
  refine ⟨b,(fun _ f => ⟨_,.nil _,e.closed f⟩),b.extra _,?_,?_⟩
  · intro y s f _ k
    rcases h.shape f with d|d
    · exact ((e.closed d).1 k.1).elim
    · obtain ⟨_,_,u⟩ := (h.full a).stays _ d
      rw [k.1] at u
      contradiction
  · intro y f left right k
    rcases h.shape f with d|d
    · rw [(e.closed d).2] at k;contradiction
    · obtain ⟨_,_,_,m,i,l,_⟩ := (h.full a).down d
      rw [m.read] at k
      cases k
      exact ⟨⟨_,_,u,j false,i⟩,⟨_,_,u,j true,l⟩⟩

theorem point (h : Point p M c ids t) : Stage (Side p M) t := by
  obtain ⟨_,_,trip,d,_,k⟩ := focus Result.verified h
  exact (atDoor d k).before trip.trip

theorem along (g : Next p M c i (Gate.arm i u,[])) : Region (Side p M) (Gate.arm i u) := by
  unfold Next at g
  split at g
  · obtain ⟨_,e,t⟩ := g
    refine ⟨Journal.productive i u,?_,?_⟩
    · intro a s f _ k
      obtain ⟨_,r,j⟩ := k.2.2
      exact (Occurrence.noPair e.trip (Journal.done t) (f.trans r) j).elim
    · intro y f a b d
      exact (Occurrence.noPair e.trip (Journal.done t) f ⟨a,b,d⟩).elim
  · obtain ⟨_,e,t⟩ := g
    exact ((point t).before e.trip).region

theorem fromSide (h : Side p M x) : Region (Side p M) x := by
  obtain ⟨_,_,_,g,q⟩ := h
  exact (along g).down q

theorem initialRegion (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Region (Side p M) (atInput p M z) := by
  obtain ⟨_,_,cut,ten,g⟩ := beginAt (file p M) z
  have clear : 8∉[]++keep (preamble (file p M)) := by rw [filtered]; simp
  obtain ⟨x,h,r⟩ := logPath Result.verified (preambleSteps (launch p M z)) g clear
  rw [filtered] at h r
  have d : Point p M (Contract.input p z) [50] x := ⟨_,Cycle.init p M [] z,r⟩
  exact paidBoot ((point d).before h.trip) cut ten

theorem siteRegion (h : Sites.At (atInput p M z) x) : Region (Side p M) x := by
  induction h with
  | start f => exact (initialRegion _ _ _).down f
  | arm e s j bit ih =>
    obtain ⟨d,k⟩ := ih.branches _ s.path _ _ j
    cases bit
    · exact fromSide d
    · exact fromSide k

theorem bound (p : Fin n) (M : ROM.Machine n) (z : Word) : Window.Bound (atInput p M z) := by
  intro x h
  exact (siteRegion h).descent

theorem local_head_budget (h : Sites.At (atInput p M z) x)
    (s : Seek x y) (j : arms (Relay.Look.scan y).2=some (a,b)) :
    Early.search (19*Physical.height x) x=some y :=
  Window.budget (w:=channel (file p M) z) (localLaw p M z) (bound p M z) h s j

theorem regular (Q : DFA n m) (g : 0<n) (h : Path (atInput p M z) x) :
    Column.Recognized (Queries.accepts Q g) ∧
    (Queries.accepts Q g x=true ↔ found Q Q.start (View.W n x)) ∧
    (∀ s, View.W n x s=Radius.reader (ROM.zero p) s (Contract.input (ROM.zero p) z)
      (Radius.inspect x)) :=
  Window.query Q g (localLaw p M z) (bound p M z) h

#print axioms Fixed50.Screen.atDoor
#print axioms Fixed50.Screen.point
#print axioms Fixed50.Screen.along
#print axioms Fixed50.Screen.fromSide
#print axioms Fixed50.Screen.initialRegion
#print axioms Fixed50.Screen.siteRegion
#print axioms Fixed50.Screen.bound
#print axioms Fixed50.Screen.local_head_budget
#print axioms Fixed50.Screen.regular
end Fixed50.Screen
