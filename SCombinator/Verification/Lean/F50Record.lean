import F50Visits
import F50Journal

/- A single induction handles the preamble and every later packet.
   The 50 emitted on restoration must not become a child's edit. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical
open Relay.Compile (marks)
open Relay.Early (Tour)
open Relay.Fresh (Level atLevel)
open Relay.Service (add)
open Fixed50.Journal (Done)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

inductive Record : Config → List Nat → Config → Prop where
  | nil (s : Config) : Record s [] s
  | cons {s t u : Config} {w : List Nat} (i : Nat) :
      step s=some (i,t) → Record t w u → Record s (i::w) u

variable {s u : Config} {x : Level} {ids : List Nat}

theorem preambleSteps (h : Quiet s ids u) : Record s ids u := by
  induction h with
  | nil => exact .nil _
  | cons i _ _ _ a _ ih => exact .cons i a ih

theorem ongoing {a b : Rows.State} (h : Service.Log a ids b) :
    Record (.run a) ids (.run b) := by
  induction h with
  | nil => exact .nil _
  | cons i e _ ih => exact .cons i (by rw [continuation,e]; rfl) ih

theorem logPath (law : Simulation.Laws) {w} (p : Record s w u) (g : At rows s ids x)
    (clear : 8∉ids++keep w) :
    ∃ y, Track ids (ids++keep w) x y ∧ At rows u (ids++keep w) y := by
  induction p generalizing x ids with
  | nil => simp only [keep,List.filter_nil,List.append_nil]; exact ⟨_,.refl _ _,g⟩
  | @cons s t u w i h _ ih =>
    have e : add ids i ++ keep w = ids ++ keep (i::w) := by
      by_cases fr : i ∈ marks <;> simp [add,fr,keep]
    rw [← e] at clear ⊢
    obtain ⟨_,q,b⟩ := one law g h (fun u => clear (List.mem_append_left _ u))
    obtain ⟨_,k,f⟩ := ih b clear
    exact ⟨_,q.join k,f⟩


theorem atStart (law : Simulation.Laws) {n : Nat} (p : Fin n) (M : ROM.Machine n) (z : Word) :
    ∃ x, Tour [] [50] (Safety.core (channel (file p M) z)) (atLevel x) ∧
      At rows (.run (Rows.embed (Cycle.launch p M [] z))) [50] x := by
  obtain ⟨_,f,_,_,g⟩ := beginAt (file p M) z
  have clear : 8∉[]++keep (preamble (file p M)) := by rw [filtered]; simp
  obtain ⟨_,k,m⟩ := logPath law (preambleSteps (launch p M z)) g clear
  rw [filtered] at k m
  exact ⟨_,f.join k.tour,m⟩

theorem routeLog {a b : Rows.State} (law : Simulation.Laws) (g : At rows (.run a) [] x)
    (e : Events.Trace a ids b) (h : 8∉ids) :
    ∃ y, Track [] ids x y ∧ At rows (.run b) ids y := by
  obtain ⟨_,f,rfl⟩ := e
  exact logPath law (ongoing f) g h

theorem endAt {a : Rows.State} (law : Simulation.Laws) (g : At rows (.run a) [] x)
    (q : a.pc = .stop) : ∃ y, Track [] [] x y ∧ Done a.out (atLevel y) := by
  have d : rows = ([] ++ rows) ++ [] := by simp
  have h : At (rows++[]) (.run a) [] x := by simpa using g
  obtain ⟨_,f,z,l,_,r,rfl⟩ := bypass law d (Simulation.disabled q) h
  have j := r.2.2.2.1
  exact ⟨_,f,⟨_,_,rfl,j⟩,(Service.finish (s:=a) (z:=z) (v:=.balanced) j).2⟩

#print axioms Fixed50.Screen.preambleSteps
#print axioms Fixed50.Screen.ongoing
#print axioms Fixed50.Screen.logPath
#print axioms Fixed50.Screen.atStart
#print axioms Fixed50.Screen.routeLog
#print axioms Fixed50.Screen.endAt
end Fixed50.Screen
