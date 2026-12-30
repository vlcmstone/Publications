import BeaconDetector

/- Minimality on ALL binary application trees. Tests need no reachability
   assumption on the unknown deterministic recognizer's own state set. -/
namespace Fixed50.Detector
open Bare Bare.Tree
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

inductive Context where
  | hole
  | left (k : Context) (b : Tree)
  | right (a : Tree) (k : Context)
def plug : Context → Tree → Tree
  | .hole,t => t
  | .left k b,t => app (plug k t) b
  | .right a k,t => app a (plug k t)

def exampleTree : Nat → Tree
  | 0 => S
  | 1 => (app S S)
  | 2 => (app (app S S) S)
  | 3 => (app S (app (app S S) S))
  | 4 => (app (app S (app (app S S) S)) S)
  | 5 => (app S (app (app S (app (app S S) S)) S))
  | 6 => (app S (app S S))
  | 7 => (app (app S S) (app S S))
  | 8 => (app (app (app S S) S) (app S (app (app S (app (app S S) S)) S)))
  | _ => S

def tests : List Context :=
  [.hole,
   (.right (exampleTree 2) .hole),
   (.left .hole (exampleTree 5)),
   (.right (exampleTree 2) (.right (exampleTree 0) .hole)),
   (.right (exampleTree 2) (.left .hole (exampleTree 4))),
   (.right (exampleTree 2) (.right (exampleTree 0) (.left .hole (exampleTree 0)))),
   (.right (exampleTree 2) (.right (exampleTree 0) (.left (.right (exampleTree 0) .hole) (exampleTree 0)))),
   (.right (exampleTree 2) (.right (exampleTree 0) (.left (.right (exampleTree 0) (.left .hole (exampleTree 0))) (exampleTree 0))))]

def finalState : Beacon.State → Bool
  | .yes => true
  | _ => false
def accepts (t : Tree) := finalState (Beacon.detect t)

theorem exactDetection (t : Tree) : accepts t = true ↔ Beacon.On t := by
  rw [← Beacon.correct,accepts]
  cases Beacon.detect t <;> simp [finalState]

def signature (t : Tree) := tests.map (fun k => accepts (plug k t))
theorem separates : ∀ i j : Fin 9,
    signature (exampleTree i.val) = signature (exampleTree j.val) → i=j := by
  decide

variable {α : Type} (leaf : α) (join : α → α → α)
def run : Tree → α
  | S => leaf
  | app a b => join (run a) (run b)
theorem replace {x y : Tree} (h : run leaf join x = run leaf join y) (k : Context) :
    run leaf join (plug k x) = run leaf join (plug k y) := by
  induction k with
  | hole => exact h
  | left k t ih => simp only [plug,run,ih]
  | right t k ih => simp only [plug,run,ih]

theorem lower (acc : α → Bool)
    (correct : ∀ t, acc (run leaf join t) = true ↔ Beacon.On t) :
    ∃ f : Fin 9 → α, ∀ i j, f i = f j → i=j := by
  refine ⟨fun i => run leaf join (exampleTree i.val),?_⟩
  intro i j h
  apply separates
  have b (k : Context) :
      accepts (plug k (exampleTree i.val)) = accepts (plug k (exampleTree j.val)) := by
    have d := replace leaf join (x:=exampleTree i.val) (y:=exampleTree j.val) h k
    have p : accepts (plug k (exampleTree i.val)) = true ↔
        accepts (plug k (exampleTree j.val)) = true := by
      rw [exactDetection,exactDetection,← correct,← correct,d]
    exact Bool.eq_iff_iff.mpr p
  exact List.map_congr_left (fun k _ => b k)

theorem upper (t : Tree) :
    finalState (run Beacon.State.leaf Beacon.combine t) = true ↔ Beacon.On t := by
  have e : run Beacon.State.leaf Beacon.combine t = Beacon.detect t := by
    induction t with
    | S => rfl
    | app a b i j => simp only [run,Beacon.detect,i,j]
  rw [e]
  exact exactDetection t

#print axioms Fixed50.Detector.exactDetection
#print axioms Fixed50.Detector.separates
#print axioms Fixed50.Detector.replace
#print axioms Fixed50.Detector.lower
#print axioms Fixed50.Detector.upper
end Fixed50.Detector
