import F50Truncated

/- Validity is recovered before the bank is consulted.  Correct future
   replies and a nonempty stack alone also hold on the truncated word.
   The proper initialization rules it out even if edge legality is never
   checked by the path relation. -/
namespace Fixed50.GuardedRun
open Bare Relay Physical Boundaries
open Fixed50.Future (Choice Ready Extends)
open Fixed50.Legal (Route)
open Fixed50.FrontRow (front)
open Fixed50.Between (Zone)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {s t : Config} {i : Line} {e : Action} {r w : List Tree}

theorem extend (k : History s r) (g : Extends s r t w) : History t w := by
  induction g with
  | here => exact k
  | more _ h ih =>
    obtain ⟨a,b,d,_⟩ := h.reached
    exact .write ih (by rw [d];simp) h.guard h.edge h.legal

theorem answers (h : Reads) (k : History s r) : Ready s r := by
  intro u l g
  exact Future.ordinary (h (extend k g))

theorem safe (k : History s r) : s.safe := by
  cases k with
  | init _ h => exact h
  | write _ _ _ _ v => exact safeUpdate v

def Recorded (p : Fin n) (M : ROM.Machine n) (z : Word) (t : Config) (w : List Tree) :=
  Route (start (file p M) z) (data (channel (file p M) z)) t w

theorem provenance {z : Word} (h : Recorded p M z t w) :
    Zone p M t ∧ History t w ∧ t.safe ∧ Truncated.Separated t ∧
    (step t=none ↔ t.phase=Phase.run .stop) ∧
    Priority.firstOf Priority.narrowed t rows=front t ∧
    ∀ i e, Choice t i e ↔ front t=some i ∧ e ∈ i.edges := by
  obtain ⟨a,b⟩ := Legal.logic (Between.initial p M z) h
  have v := extend (.init _ (positive (file p M) z)) b
  exact ⟨a,v,safe v,Truncated.zone a,Legal.blocked a,Priority.priority _,
    fun _ _ => FrontRow.choices a⟩

theorem service (law : Simulation.Laws) {z : Word} (h : Recorded p M z t w) :
    Correct t w ∧ Ready t w ∧
    ∀ i, front t=some i →
      ∃ a b, rows=a++i::b ∧ Future.Silent t a ∧ i.probe=0 ∧
        (∃ o, Machine.Eval (question i (address b)) [] w true o) ∧ i.edges≠[] ∧
        ∀ e ∈ i.edges, allowed e t=true ∧
          Machine.Eval (writer i.phase e) [] [] false (addition i.phase e) ∧
          Recorded p M z (update i e t) (addition i.phase e ++ w) := by
  obtain ⟨u,v,_⟩ := provenance h
  refine ⟨law.reads v,answers law.reads v,?_⟩
  intro i d
  obtain ⟨⟨a,b,c,x⟩,g⟩ := FrontRow.seen d
  have j : i.probe=0 := by
    by_contra f
    rw [Trial.probeOff f] at g
    contradiction
  have m : i ∈ rows := by rw [c];simp
  have k := law.reads v c j
  rw [g] at k
  have ok := FrontRow.usable u d
  exact ⟨a,b,c,x,j,k,ok.2.1,fun e y =>
    ⟨(ok.2.2 _ y).1,law.writes i m e y,Route.more h d y⟩⟩

theorem impossible (p : Fin n) (M : ROM.Machine n) (z : Word) (w : List Tree) :
    ¬Recorded p M z Truncated.bad w := by
  intro h
  exact (Truncated.excluded (n:=n)).1 (provenance h).2.2.2.1

#print axioms Fixed50.GuardedRun.extend
#print axioms Fixed50.GuardedRun.answers
#print axioms Fixed50.GuardedRun.safe
#print axioms Fixed50.GuardedRun.provenance
#print axioms Fixed50.GuardedRun.service
#print axioms Fixed50.GuardedRun.impossible
end Fixed50.GuardedRun
