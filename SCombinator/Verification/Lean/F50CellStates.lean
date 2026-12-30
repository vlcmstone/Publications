import F50CellStream
import F50FilterLower

/- Separate the integer presentation used by the native transition
   from the abstract machine. No lower bound is used in the simulation. -/
namespace Fixed50.CellStream
open Bare Relay
open Fixed50.CellReader (Mode fire number)
open Fixed50.CellReader.Mode
open Relay.Schedule (digit)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def code (q : State) : Nat := (q.1.val-1)*48+number q.2

theorem modeCode {q r : Mode} (h : number q=number r) : q=r := by
  cases q with
  | seek i =>
    cases r with
    | seek j => exact congrArg seek (Fin.ext h)
    | hold j b => cases b <;> simp only [number] at h <;> omega
  | hold i b =>
    cases r with
    | seek j => cases b <;> simp only [number] at h <;> omega
    | hold j d =>
      have e : i.val < 9 := i.isLt
      have f : j.val < 9 := j.isLt
      cases b <;> cases d <;> simp only [number] at h
      · exact congrArg (fun z => hold z false) (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg (fun z => hold z true) (Fin.ext (by omega))

theorem inject (q r : State) (h : code q=code r) : q=r := by
  have a := q.1.property
  have b := r.1.property
  have c := CellReader.index q.2
  have d := CellReader.index r.2
  unfold code at h
  exact Prod.ext (Subtype.ext (by omega)) (modeCode (by omega))

theorem bound (q : State) : code q<5088 := by
  have a := q.1.property
  have b := CellReader.index q.2
  unfold code
  omega

def shift48 (r : Nat) (b : Bool) : Nat × Word :=
  if r=0 then ((bif b then 47 else 38),[])
  else if r=30 then (3,[false])
  else if r=39 then (3,[true])
  else (r-1,[])

theorem shiftEq (p : Mode) (b : Bool) :
    shift48 (number p) b=(number (fire p b).1,(fire p b).2) := by
  have ordinary (r : Nat) (e : r≠0) (f : r≠30) (g : r≠39) :
      shift48 r b=(r-1,[]) := by rw [shift48,ite_eq_right e,ite_eq_right f,ite_eq_right g]
  match p with
  | seek ⟨0,_⟩ => cases b <;> rfl
  | hold ⟨0,_⟩ a => cases a <;> rfl
  | seek ⟨i+1,h⟩ =>
    change shift48 (i+1) b=(i,[])
    exact ordinary (i+1) (by omega) (by omega) (by omega)
  | hold ⟨i+1,h⟩ a =>
    cases a with
    | false =>
      change shift48 (30+(i+1)) b=(30+i,[])
      exact ordinary (30+(i+1)) (by omega) (by omega) (by omega)
    | true =>
      change shift48 (39+(i+1)) b=(39+i,[])
      exact ordinary (39+(i+1)) (by omega) (by omega) (by omega)

def timed48 (r c : Nat) : Nat × List Nat :=
  if c=0 then (r,[]) else if c=3 then (r,[3])
  else let t := shift48 r (decide (c=2))
       (t.1,t.2.map digit)

theorem timedEq (p : Mode) (c : Nat) :
    timed48 (number p) c=(number (adapt p c).1,(adapt p c).2) := by
  by_cases e : c=0
  · subst c; rfl
  by_cases h : c=3
  · subst c; rfl
  rw [timed48,ite_eq_right e,ite_eq_right h,shiftEq,adapt,ite_eq_right e,ite_eq_right h]

def coords (q : State) : Nat × Nat := (q.1.val,number q.2)
def paired (v : Nat × Nat) (b : Bool) : (Nat × Nat) × List Nat :=
  let u := Product.unit Product.small v.1 b
  let t := timed48 v.2 (u%4)
  ((u/4,t.1),t.2)

theorem startPair : coords initial=(1,29) := by rfl

theorem stepPair (q : State) (b : Bool) :
    paired (coords q) b=(coords (step q b).1,(step q b).2) := by
  simp only [paired,coords,timedEq,step]

def walk : (Nat × Nat) → Word → List Nat
  | _, [] => []
  | v, b::w => (paired v b).2 ++ walk (paired v b).1 w

theorem walkEq (q : State) (w : Word) : walk (coords q) w=run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w h => simp only [walk,stepPair,run,h]

theorem numeric (w : Word) : walk (1,29) w=run initial w := by
  rw [← startPair,walkEq]

end

#print axioms Fixed50.CellStream.modeCode
#print axioms Fixed50.CellStream.inject
#print axioms Fixed50.CellStream.bound
#print axioms Fixed50.CellStream.shiftEq
#print axioms Fixed50.CellStream.timedEq
#print axioms Fixed50.CellStream.startPair
#print axioms Fixed50.CellStream.stepPair
#print axioms Fixed50.CellStream.walkEq
#print axioms Fixed50.CellStream.numeric
end Fixed50.CellStream
