import Erase
namespace Timing
open Tape Stride Stride.RM
set_option maxHeartbeats 3000000
variable {n : Nat} (T : TM n) (q : Fin n) (r w : Bool) (x y z : Nat)
def phase (a : R n) := ((labels n).get a.1).2.2.2.val
inductive Silent (T : TM n) : R n → R n → Nat → Prop where
 | done (a : R n) : Silent T a a 0
 | more {a b c : R n} {i} : step (prog T) a = b → phase a ≠ 0 → Silent T b c i → Silent T a c (i+1)
variable {T} {a b c : R n}
theorem Silent.trans {i j} (f : Silent T a b i) (g : Silent T b c j) : Silent T a c (j+i) := by
 induction f with
 | done => exact g
 | more e s _ ih => exact .more e s (ih g)
variable (T)
-- Tape.lean's four register loops with proof that no output site is crossed.
theorem mul :
 Silent T (state q r false 1 x y z) (state q r false 4 0 y (z+2*x)) (1+3*x) := by
 induction x generalizing z with
 | zero =>
   refine .more (b:=state q r false 4 0 y z) ?_ ?_ (by simp; exact .done _)
   all_goals first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction]
 | succ x ih =>
   refine .more (b:=state q r false 2 x y z) ?_ ?_ (.more (b:=state q r false 3 x y (z+1)) ?_ ?_
     (.more (b:=state q r false 1 x y (z+2)) ?_ ?_ ?_))
   all_goals try (solve | first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction])
   rw [show z+2*(x+1) = z+2+2*x by omega]
   exact ih _
theorem shiftX : Silent T (state q r false 4 x y z) (state q r false 6 (x+z) y 0) (1+2*z) := by
 induction z generalizing x with
 | zero =>
   refine .more (b:=state q r false 6 x y 0) ?_ ?_ (.done _)
   all_goals first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction]
 | succ z ih =>
   refine .more (b:=state q r false 5 x y z) ?_ ?_ (.more (b:=state q r false 4 (x+1) y z) ?_ ?_ ?_)
   all_goals try (solve | first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction])
   rw [show x+(z+1) = x+1+z by omega]
   exact ih _
theorem div2 :
 Silent T (state q r false 6 x (2*y+w.toNat) z) (state q r w 9 x 0 (z+y)) (w.toNat+1+3*y) := by
 induction y generalizing z with
 | zero =>
   cases w
   · refine .more (b:=state q r false 9 x 0 z) ?_ ?_ (.done _)
     all_goals first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction]
   · refine .more (b:=state q r false 7 x 0 z) ?_ ?_ (.more (b:=state q r true 9 x 0 z) ?_ ?_ (.done _))
     all_goals first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction]
 | succ y ih =>
   let m := 2*y+w.toNat
   rw [show 2*(y+1)+w.toNat=m+1+1 by unfold m; omega]
   refine .more (b:=state q r false 7 x (m+1) z) ?_ ?_ (.more (b:=state q r false 8 x m z) ?_ ?_
     (.more (b:=state q r false 6 x m (z+1)) ?_ ?_ ?_))
   all_goals try (solve | first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction])
   rw [show z+(y+1)=z+1+y by omega]
   exact ih _
theorem shiftY : Silent T (state q r w 9 x y z) (entry q w,reg r x (y+z) 0) (1+2*z) := by
 induction z generalizing y with
 | zero =>
   refine .more (b:=(entry q w,reg r x y 0)) ?_ ?_ (.done _)
   all_goals first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction]
 | succ z ih =>
   refine .more (b:=state q r w 10 x y z) ?_ ?_ (.more (b:=state q r w 9 x (y+1) z) ?_ ?_ ?_)
   all_goals try (solve | first | (simp only [phase,state,decode]; decide) | simp [step,state,Tape.get,instruction])
   rw [show y+(z+1) = y+1+z by omega]
   exact ih _
theorem rest (a b : List Bool) :
 Silent T (state q r false 1 (number a) (number b) w.toNat)
 (entry q (top b),reg r (number (w::a)) (number b.tail) 0) (4+7*number a+2*w.toNat+5*number b.tail+(top b).toNat) := by
 have h := mul T q r (number a) (number b) w.toNat
 rw [Nat.add_comm w.toNat] at h
 have j := h.trans (shiftX T q r 0 _ _)
 rw [Nat.zero_add] at j
 have e : number b = 2*number b.tail + (top b).toNat := by cases b <;> rfl
 rw [e] at j
 have f := j.trans (div2 T q r (top b) _ _ _)
 rw [Nat.zero_add] at f
 have k := f.trans (shiftY T q r (top b) _ 0 _)
 rw [Nat.zero_add] at k
 rw [← e] at k
 rw [show 4+7*number a+2*w.toNat+5*number b.tail+(top b).toNat =
     (1+2*number b.tail)+((top b).toNat+1+3*number b.tail+(1+2*(2*number a+w.toNat)+(1+3*number a))) by omega]
 exact k
def cost (v : Cfg n) (r w : Bool) :=
 let a := if r then v.left else v.right
 let b := if r then v.right else v.left
 4+7*number a+2*w.toNat+5*number b.tail+(top b).toNat
theorem macroStep (v : Cfg n) (h : T v.q v.a = some (q,w,r)) :
 Silent T (step (prog T) (boundary v)) (boundary (next T v)) (cost v r w) := by
 have s : step (prog T) (boundary v) =
    state q r false 1 (number (if r then v.left else v.right))
      (number (if r then v.right else v.left)) w.toNat := by
   cases w <;> cases r <;> simp [step,boundary,entry,Tape.get,instruction,h,state,swap]
 rw [s,next,h]
 cases r with
 | true => exact rest T q true w v.left v.right
 | false =>
   have t := rest T q false w v.right v.left
   rw [swap] at t
   exact t

theorem runSilent {j} (h : Silent T a b j) : RM.run (prog T) a j = b := by
 induction h with
 | done => rfl
 | more e _ _ ih => rw [LogProof.tickRM,e]; exact ih
theorem transition (v : Cfg n) (h : T v.q v.a = some (q,w,r)) :
 RM.run (prog T) (boundary v) (cost v r w+1) = boundary (next T v) := by
 rw [LogProof.tickRM]; exact runSilent T (macroStep T q r w v h)
#print axioms transition
end Timing
