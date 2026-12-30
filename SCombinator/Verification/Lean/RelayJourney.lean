import RelaySchedule

namespace Relay.Journey
open Bare Compile Ordinary Pace Schedule
open Rows (State embed)
open Blocks (Version)
open Decision (St)
open Bank (Reads Writes)
open _root_.Relay.Cycle (Turn Turns Report)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {v : Version} {s u : State} {x : Tree} {i j : Nat} {a b : St} {w : List Bool}
def Run (v : Version) (x : Tree) (s : State) (i : Nat) :=
  ∃ y c p, Mem v s y ∧ c<3 ∧ Span 7 7 x (body v Rows.rows y) 0 c p i ∧
    p ++ due c = s.out.map digit

def start (v : Version) (r w : List Bool) :=
  body v Rows.rows (Engine.plain (controller v) (Input.load (data v r w) (Orientation.bottom (controller v))))

theorem initial (v : Version) (r w : List Bool) :
    Run v (start v r w) (Local.initial r w) 0 :=
  ⟨_,0,[],Ordinary.init v r w,by decide,quiet (.refl _ _) (by decide),rfl⟩
theorem Run.weaken (h : Run v x s i) (e : j ≤ i) : Run v x s j := by
  obtain ⟨y,c,p,m,f,g,k⟩ := h
  exact ⟨y,c,p,m,f,g.weaken e,k⟩

variable (q : Reads v) (z : Writes v)
include q z
theorem step (h : Run v x s i) (e : Rows.step s = some (j,u)) :
    Run v x u (i+1) := by
  obtain ⟨y,c,p,m,f,g,k⟩ := h
  obtain ⟨a,b,r,d,j,t⟩ := Schedule.step q z m f e
  exact ⟨a,b,_,r,d,g.trans j,by rw [k,t]⟩
theorem walk (h : Run v x s i) (e : Rows.Path s u) : Run v x u i := by
  induction e with
  | nil => exact h
  | cons _ e _ ih => exact ih ((step q z h e).weaken (by omega))
theorem turn (h : Run v x (embed a) i) (e : Turn false a b) :
    Run v x (embed b) (i+1) := by
  obtain ⟨_,_,_,j,k,f⟩ := Rows.turn e
  exact (walk q z (step q z (step q z h j) k) f).weaken (by omega)
theorem live (h : Run v x (embed a) i) (e : Turns j a b) :
    Run v x (embed b) (i+j) := by
  induction e generalizing i with
  | nil => exact h
  | step t _ ih =>
    exact (ih (turn q z h t)).weaken (by omega)
theorem finish (h : Run v x (embed a) i) (e : Report a w) :
    ∃ y, Span 7 7 x (body v [] y) 0 3 (w.map digit ++ [3]) 1 := by
  induction e generalizing i with
  | @halt a b t d =>
    obtain ⟨y,c,p,m,f,g,k⟩ := turn q z h t
    have r : (embed b).pc = .stop := by change Rows.label b.p = _; rw [d]; rfl
    obtain ⟨y',u⟩ := Schedule.stop q z m f r
    have j := g.trans u
    rw [← List.append_assoc,k] at j
    exact ⟨y',j.weaken (by omega)⟩
  | cont t _ _ ih => exact ih (turn q z h t)

#print axioms Relay.Journey.initial
#print axioms Relay.Journey.step
#print axioms Relay.Journey.walk
#print axioms Relay.Journey.turn
#print axioms Relay.Journey.live
#print axioms Relay.Journey.finish
end Relay.Journey
