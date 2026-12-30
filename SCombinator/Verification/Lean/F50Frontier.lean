import F50Billing

/- D = T ++ d, with d empty or a single digit. The interval is measured
   from the first entry into the interpreter. It includes the preamble. -/
namespace Fixed50.Frontier
open Bare Relay Temporal Boundaries Pace
open Relay.Schedule (digit)
open Relay.Rows (embed)
open Relay.Cycle (Turn Turns Report)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s u : Config} {x : Tree} {i j : Nat} {a b : Decision.St} {w : Word}
def Run (x : Tree) (s : Config) (i : Nat) :=
  ∃ y c p, Mem s y ∧ c<3 ∧ Span 7 7 x (body rows y) 0 c p i ∧
    p ++ due c = s.out.map digit
def beginAt (r w : Word) := body rows (Safety.firstArg (channel r w))

theorem initial (r w : Word) : Run (beginAt r w) (start r w) 0 :=
  ⟨_,0,[],Temporal.init r w,by decide,quiet (.refl _ _) (by decide),rfl⟩
theorem lag (h : Run x s i) :
    ∃ y c p, Span 7 7 x (body rows y) 0 c p i ∧ c < 3 ∧
      s.out.map digit = p ++ due c ∧ (due c).length ≤ 1 := by
  obtain ⟨y,c,p,_,m,g,k⟩ := h
  exact ⟨y,c,p,g,m,k.symm,by unfold due; split <;> simp⟩
theorem Run.weaken (h : Run x s i) (e : j ≤ i) : Run x s j := by
  obtain ⟨y,c,p,m,f,g,k⟩ := h
  exact ⟨y,c,p,m,f,g.weaken e,k⟩

variable (q : Simulation.Laws)
include q
theorem advance (h : Run x s i) (e : Fixed50.step s = some (j,u)) :
    Run x u (i+1) := by
  obtain ⟨y,c,p,m,f,g,k⟩ := h
  obtain ⟨a,b,r,d,j,t⟩ := Billing.step q.reads q.writes m f e
  exact ⟨a,b,_,r,d,g.trans j,by rw [k,t]⟩
theorem loadPrefix {ids} (h : Run x s i) (g : Quiet s ids u) :
    Run x u (i+ids.length) := by
  induction g generalizing i with
  | nil => exact h
  | cons _ _ _ _ e _ ih =>
    rw [List.length_cons]
    exact (ih (advance q h e)).weaken (by omega)
theorem entry {n} (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Run (beginAt (file p M) z) (.run (embed (Cycle.launch p M [] z))) 0 :=
  (loadPrefix q (initial _ _) (launch p M z)).weaken (Nat.zero_le _)
theorem oldStep {a b : Rows.State} (h : Run x (.run a) i) (e : Rows.step a = some (j,b)) :
    Run x (.run b) (i+1) := by
  apply advance q (j:=j) h
  rw [continuation,e]
  rfl
theorem walk {a b : Rows.State} (h : Run x (.run a) i) (e : Rows.Path a b) :
    Run x (.run b) i := by
  induction e with
  | nil => exact h
  | cons _ e _ ih => exact ih ((oldStep q h e).weaken (by omega))
theorem turn (h : Run x (.run (embed a)) i) (e : Turn false a b) :
    Run x (.run (embed b)) (i+1) := by
  obtain ⟨_,_,_,j,k,f⟩ := Rows.turn e
  exact (walk q (oldStep q (oldStep q h j) k) f).weaken (by omega)
theorem live (h : Run x (.run (embed a)) i) (e : Turns j a b) :
    Run x (.run (embed b)) (i+j) := by
  induction e generalizing i with
  | nil => exact h
  | step t _ ih => exact (ih (turn q h t)).weaken (by omega)
theorem finish (h : Run x (.run (embed a)) i) (e : Report a w) :
    ∃ y, Span 7 7 x (body [] y) 0 3 (w.map digit ++ [3]) 1 := by
  induction e generalizing i with
  | @halt a b t d =>
    obtain ⟨y,c,p,m,f,g,k⟩ := turn q h t
    have r : (embed b).pc = .stop := by change Rows.label b.p = _; rw [d]; rfl
    obtain ⟨y',u⟩ := Billing.stop q.reads q.writes m f r
    have j := g.trans u
    rw [← List.append_assoc,k] at j
    exact ⟨y',j.weaken (by omega)⟩
  | cont t _ _ ih => exact ih (turn q h t)

#print axioms Fixed50.Frontier.initial
#print axioms Fixed50.Frontier.lag
#print axioms Fixed50.Frontier.advance
#print axioms Fixed50.Frontier.loadPrefix
#print axioms Fixed50.Frontier.entry
#print axioms Fixed50.Frontier.oldStep
#print axioms Fixed50.Frontier.walk
#print axioms Fixed50.Frontier.turn
#print axioms Fixed50.Frontier.live
#print axioms Fixed50.Frontier.finish
end Fixed50.Frontier
