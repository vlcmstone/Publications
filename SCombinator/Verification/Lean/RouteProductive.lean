import RouteExact

namespace WordMachine
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
open Beacon

/-- Only existence of finite runs, with no fairness or determinism premise. -/
def Productive (s : Program) (l : Wd) :=
  (∃ w, Graph s l w) ∨ ∀ j, ∃ r w, Run s l j r w

variable {s : Program} {l : Wd}
theorem progressOrStop (total : Total s l) : Productive s l := by
  by_cases g : ∃ w, Graph s l w
  · exact .inl g
  right
  intro j
  induction j with
  | zero => exact ⟨_,_,.zero⟩
  | succ j ih =>
    obtain ⟨r,w,a⟩ := ih
    obtain ⟨b,h⟩ := total _ _ _ a
    cases b with
    | none => exact (g ⟨w,j,r,a,h⟩).elim
    | some b => exact ⟨_,_,.step a h⟩

theorem sufficient (v : Valid s) (c : clean l) (prod : Productive s l) :
    BinaryLift.Source (machine s l) (Graph s l) := by
  refine ⟨fun _ h => success v c h,?_⟩
  intro bad i
  obtain ⟨_,_,a⟩ := prod.resolve_left bad (i+1)
  obtain ⟨x,k,d,g,_⟩ := progress a v
  obtain ⟨r,q,o,y⟩ := g (well v) (init (bootOK v c) [] (by simp [Beacon.tail])) .nil
  refine ⟨k,_,d,y,?_⟩
  have aux (a : Tree) (rs : List Tree) : LeftmostH.ar a ≤ LeftmostH.ar (chain a rs) := by
    induction rs generalizing a with
    | nil => exact Nat.le_refl _
    | cons b rs ih => exact Nat.le_trans (Nat.le_succ _) (ih (.app a b))
  apply Nat.le_trans _ (aux _ r)
  cases s
  · exact (by decide : 3 ≤ 7)
  · exact (by decide : 3 ≤ 4)
end WordMachine

namespace RouteLines
open Bare Bare.Tree OutputGuard Free Contract Beacon Interfaces BareEvent
open WordMachine RouteCompile PersistentCone
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

theorem enough (w : List Bool) (p : Productive program (memory w)) :
    RouteTransfer.Sim ctrl w (result w) := by
  have a := sufficient (valid listing) (safe w).1 p
  rw [RouteCompile.init] at a
  exact a

theorem full (w y : List Bool) (p : Productive program (memory w)) :
 let u := seed w
 SizeH.nodes u = 3197733 + 15168*w.length ∧
 (result w y ↔ Answer orbit u y) ∧ (result w y ↔ Answer LeftmostH.iter u y) ∧
 (result w y ↔ ∃ t, Path u t ∧ On t ∧ stream t = y) ∧
 (∀ t z, Path u t → On t → Path t z → On z ∧ stream z = stream t ∧ result w (stream t)) ∧
 (∀ f : Nat → Tree, f 0 = u → (Fair f ∨
    ((∀ i, Path (f i) (f (i+1))) ∧ Cofinal Path u f)) →
    (result w y ↔ ∃ j, ∀ k, j ≤ k → On (f k) ∧ stream (f k) = y)) ∧
 (result w y ↔ ∃ j, ∀ k, j ≤ k → On (rounds u k) ∧ stream (rounds u k) = y) ∧
 (∀ a, Path u a → (flat a ↔ fast a = true) ∧ (flat a → On a)) ∧
 (∀ a b c, Path u a → flat a → H a = some b → Path b c → ¬ flat c) ∧
 (result w y ↔ ∃ i t, orbit u i = some t ∧ LeftmostH.iter u i = some t ∧
   flat t ∧ On t ∧ stream t = y ∧
   (∀ j, j<i → ∀ v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → ¬ On v) ∧
   (∀ j v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → flat v → i=j ∧ t=v)) :=
  RouteTransfer.full ctrl w (result w) y RouteExact.controlSize (enough w p)

/-- No totality assumption at all is needed for an exhibited finite word run. -/
theorem finite {w y : List Bool} (h : result w y) :
    (Answer orbit (seed w) y ∧ Answer LeftmostH.iter (seed w) y) ∧
    (∀ t z, Path (seed w) t → On t → Path t z →
      On z ∧ stream z = stream t ∧ result w (stream t)) ∧
    ∃ i u v, SharedDAG.start (seed w) = some u ∧
      SharedDAG.run u i = some v ∧ SharedDAG.accept v = true ∧ SharedDAG.output v = y := by
  have p : Productive program (memory w) := .inl ⟨y,h⟩
  obtain ⟨_,a,b,_,c,_⟩ := full w y p
  exact ⟨⟨a.mp h,b.mp h⟩,c,(RouteTransfer.machine _ _ _ _ (enough w p)).mp h⟩
#print axioms WordMachine.progressOrStop
#print axioms WordMachine.sufficient
#print axioms enough
#print axioms full
#print axioms finite
end RouteLines
