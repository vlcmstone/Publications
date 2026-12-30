import RelayLaunch
import RelayController

/- Count only the real rows that issue long notes. The search executes
   an arbitrary finite number of borrows, skips and restorations. -/
namespace Relay.Events
open Rows Service
open Search (Bits pack)
open Decision (St atRow)
open Compile (marks)
open ROM (little rename)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {s t u : Rows.State} {a b c : St} {i : Nat} {ids js : List Nat}

def Trace (s : Rows.State) (w : List Nat) (u : Rows.State) :=
  ∃ l, Service.Log s l u ∧ Service.keep l=w
theorem Trace.nil (s : Rows.State) : Trace s [] s := ⟨_,.nil _,rfl⟩
theorem Trace.step (h : Rows.step s = some (i,t)) (g : Trace t ids u) :
    Trace s (if i ∈ marks then i::ids else ids) u := by
  obtain ⟨l,e,rfl⟩ := g
  exact ⟨_,.cons i h e,by by_cases f : i∈marks <;> simp [keep,f]⟩
theorem Trace.join (g : Trace s ids t) (h : Trace t js u) : Trace s (ids++js) u := by
  obtain ⟨l,e,rfl⟩ := g
  obtain ⟨m,f,rfl⟩ := h
  have k : Service.Log s (l++m) u := by
    induction e with
    | nil => exact f
    | cons i d _ ih => exact .cons i d (ih f)
  exact ⟨_,k,by simp [keep]⟩

theorem absentTag {x y : Search.State} (h : Search.next x = some (i,y)) : i ∉ marks := by
  unfold Search.next at h
  split at h <;> cases h <;> decide

theorem locate (r l : Bits) {x y : Search.State} (h : Search.Walk x y) :
    Trace (lookup r l x) [] (lookup r l y) := by
  induction h with
  | nil => exact .nil _
  | @step a b _ i e _ ih =>
    have v := Rows.search r l a
    rw [e] at v
    have d : Rows.step (lookup r l a) = some (i,lookup r l b) := v
    simpa only [ite_eq_right (absentTag e)] using Trace.step d ih

def TraceD (a : St) (w : List Nat) (b : St) := Trace (embed a) w (embed b)
theorem TraceD.nil (a : St) : TraceD a [] a := Trace.nil _
theorem TraceD.emit (i : Nat) (e : Decision.next a = some (i,b))
    (p : i∈marks) (f : TraceD b ids c) : TraceD a (i::ids) c := by
  have g := Rows.decision a
  rw [e] at g
  have d : Rows.step (embed a) = some (i,embed b) := g
  simpa only [TraceD,ite_eq_left p] using Trace.step d f
theorem TraceD.quiet (i : Nat) (e : Decision.next a = some (i,b))
    (p : i∉marks) (f : TraceD b ids c) : TraceD a ids c := by
  have g := Rows.decision a
  rw [e] at g
  have d : Rows.step (embed a) = some (i,embed b) := g
  simpa only [TraceD,ite_eq_right p] using Trace.step d f
theorem TraceD.join (g : TraceD a ids b) (h : TraceD b js c) : TraceD a (ids++js) c :=
  Trace.join g h

def digit (b : Bool) : Nat := bif b then 48 else 47
def edit (w d : Bool) : Nat := bif d then (bif w then 40 else 38) else (bif w then 39 else 37)
def code (w d : Bool) (u : Bits) := edit w d :: ((u.map digit) ++ [50])

theorem restore (y r l q x o : Bits) :
    TraceD (atRow .restore y r l q x o) [50] (atRow .scan [] r l q (y.reverse ++ x) o) := by
  induction y generalizing x with
  | nil => exact .emit 50 rfl (by decide) (.nil _)
  | cons b y ih =>
    refine .quiet (b:=atRow .restore y r l q (b::x) o)
      (bif b then 52 else 51) rfl (by cases b <;> decide) ?_
    simpa using ih (b::x)

theorem destination (u y r l q x o : Bits) :
    TraceD (atRow .pairs y r l q (pack u ++ x) o) (u.map digit)
      (atRow .restore ((pack u).reverse ++ y) r l (u.reverse ++ q) x o) := by
  induction u generalizing y q with
  | nil => exact .quiet 46 rfl (by decide) (.nil _)
  | cons b u ih =>
    refine .quiet (b:=atRow .bit (false::y) r l q (b::(pack u ++ x)) o) 45 rfl (by decide) ?_
    refine .emit (b:=atRow .pairs (b::false::y) r l (b::q) (pack u ++ x) o)
      (digit b) rfl (by cases b <;> decide) ?_
    simpa [pack,List.append_assoc] using ih (b::false::y) (b::q)

#print axioms Relay.Events.Trace.step
#print axioms Relay.Events.Trace.join
#print axioms Relay.Events.absentTag
#print axioms Relay.Events.locate
#print axioms Relay.Events.TraceD.emit
#print axioms Relay.Events.TraceD.quiet
#print axioms Relay.Events.restore
#print axioms Relay.Events.destination
end Relay.Events
