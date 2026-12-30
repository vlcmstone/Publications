import F50Load
import RelayBranching

/- A finite list of ordinary row successes leads to a true fork
   or to the stop label. At a fork both successors have a new list.
   No physical convergence or fairness premise is involved. -/
namespace Fixed50.Between
open Relay
open Relay.Canopy (before)
open Relay.ROM (little rename)
open Relay.Service (child)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {s t : Config} {js : List Nat}

def port (p : Fin n) (M : ROM.Machine n) (q : Fin n) (r l : Word) :=
  before (Cycle.scan p q r l (file p M))

inductive Zone (p : Fin n) (M : ROM.Machine n) : Config → Prop
  | endAt {a : Rows.State} (h : a.pc = .stop) : Zone p M (.run a)
  | forkAt (q : Fin n) (r l : Word) : Zone p M (.run (port p M q r l))
  | next {s t : Config} {j : Nat} (h : step s = some (j,t)) (d : j ≠ 8) (v : Zone p M t) :
      Zone p M s

theorem quiet (g : Quiet s js t) (b : Zone p M t) : Zone p M s := by
  induction g with
  | nil => exact b
  | cons _ _ _ a u _ ih => exact .next u a (ih b)

theorem ordinary {a b : Rows.State} (g : Service.Log a js b)
    (e : 8 ∉ Service.keep js) (u : Zone p M (.run b)) : Zone p M (.run a) := by
  have v : 8 ∉ js := fun h => e (List.mem_filter.mpr ⟨h,by decide⟩)
  clear e
  revert u
  revert v
  induction g with
  | nil => exact fun _ u => u
  | @cons a b z l j d _ ih =>
    intro v u
    refine .next (t:=.run b) (j:=j) ?_ ?_ (ih (fun h => v (List.mem_cons_of_mem _ h)) u)
    · rw [continuation,d];rfl
    · exact fun h => v (List.mem_cons.mpr (Or.inl h.symm))

theorem events {a b : Rows.State} (g : Events.Trace a js b) (e : 8 ∉ js)
    (u : Zone p M (.run b)) : Zone p M (.run a) := by
  obtain ⟨_,h,rfl⟩ := g
  exact ordinary h e u

theorem plain (w d : Bool) (x : Word) : 8 ∉ Events.code w d x := by
  have a : 8 ≠ Events.edit w d := by cases w <;> cases d <;> decide
  have b : 8 ∉ x.map Events.digit := by
    intro h
    obtain ⟨v,_,e⟩ := List.mem_map.mp h
    cases v <;> contradiction
  intro e
  have t := (List.mem_cons.mp e).resolve_left a
  exact (by decide : 8 ∉ ([50] : List Nat)) ((List.mem_append.mp t).resolve_left b)

theorem restart (p q : Fin n) (M : ROM.Machine n) (r l : Word) :
    Zone p M (.run (Rows.embed (Cycle.scan p q r l (file p M)))) := by
  obtain ⟨j,h,v,_⟩ := Canopy.scanStep p q r l (file p M)
  exact .next (j:=j) (by rw [continuation,h];rfl)
    (fun e => v (e.symm ▸ (show 8 ∈ Compile.marks by decide))) (.forkAt q r l)

theorem initial (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Zone p M (start (file p M) z) := by
  have h := restart p p M z []
  rw [Cycle.initial] at h
  exact quiet (loading (file p M) z).1 h

theorem arms (p q : Fin n) (M : ROM.Machine n) (r l : Word) (i : Bool) :
    Zone p M (.run (child (port p M q r l) i)) := by
  unfold port file
  rw [Canopy.opened]
  obtain ⟨y,z,h,g⟩ := ROM.locate p q M (Tape.top r) i []
  cases d : M i q (Tape.top r) with
  | none =>
    rw [d,ROM.record] at g
    obtain ⟨t,a⟩ := Events.absent r y l z
    have j := Events.Trace.join (Events.locate r l g) a
    exact events j (by simp) (.endAt rfl)
  | some a =>
    obtain ⟨t,b,m⟩ := a
    rw [d,ROM.record] at g h
    have u := Events.advance b m (little (rename p t).val).reverse y r l z
    rw [List.reverse_reverse,List.append_assoc,← h] at u
    have j := Events.Trace.join (Events.locate r l g) u
    exact events j (plain _ _ _) (restart p t M (Decision.newR b m r l) (Decision.newL b m l))

#print axioms Fixed50.Between.quiet
#print axioms Fixed50.Between.ordinary
#print axioms Fixed50.Between.events
#print axioms Fixed50.Between.plain
#print axioms Fixed50.Between.restart
#print axioms Fixed50.Between.initial
#print axioms Fixed50.Between.arms
end Fixed50.Between
