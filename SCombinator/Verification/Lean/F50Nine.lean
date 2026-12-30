import F50Detector

/- The exact state numbering used in Fixed50.wl. The statement concerns
   all finite trees, with no restriction to a simulated program. -/
namespace Fixed50.Nine
open Bare Bare.Tree Fixed50.Detector
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def number : Beacon.State → Fin 9
  | .leaf => 0
  | .singleT => 1
  | .two => 2
  | .sf => 3
  | .key => 4
  | .mark => 5
  | .unary => 6
  | .many => 7
  | .yes => 8

def delta (a b : Fin 9) : Fin 9 :=
  if a.val = 0 then
    if b.val = 0 then 1 else if b.val = 2 then 3 else if b.val = 4 then 5 else 6
  else if a.val = 8 then 8
  else if a.val = 1 ∧ b.val = 0 then 2
  else if a.val = 3 ∧ b.val = 0 then 4
  else if b.val = 5 ∧ (a.val = 2 ∨ a.val = 4 ∨ a.val = 7) then 8 else 7

theorem table (a b : Beacon.State) :
    delta (number a) (number b) = number (Beacon.combine a b) := by
  cases a <;> cases b <;> rfl

theorem state (t : Tree) : run 0 delta t = number (Beacon.detect t) := by
  induction t with
  | S => rfl
  | app a b i j => rw [run,Beacon.detect,i,j,table]

theorem accept (t : Tree) : run 0 delta t = 8 ↔ Beacon.On t := by
  rw [state,← Beacon.correct]
  cases Beacon.detect t <;> simp [number]

theorem reachable (i : Fin 9) : run 0 delta (exampleTree i.val) = i := by
  revert i
  decide +kernel

theorem minimal :
    (∀ t, run 0 delta t = 8 ↔ Beacon.On t) ∧
    ∀ (α : Type) (leaf : α) (join : α → α → α) (acc : α → Bool),
      (∀ t, acc (run leaf join t) = true ↔ Beacon.On t) →
      ∃ f : Fin 9 → α, ∀ i j, f i = f j → i=j :=
  ⟨accept,fun _ leaf join acc h => lower leaf join acc h⟩

#print axioms Fixed50.Nine.table
#print axioms Fixed50.Nine.state
#print axioms Fixed50.Nine.accept
#print axioms Fixed50.Nine.reachable
#print axioms Fixed50.Nine.minimal
end Fixed50.Nine
