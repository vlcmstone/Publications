import Pure
namespace Tape
open Stride Stride.RM
set_option maxHeartbeats 1500000
variable {n : Nat}
/-- A transition returns next state, written bit, move-right flag. False is blank. -/
abbrev TM (n : Nat) := Fin n → Bool → Option (Fin n × Bool × Bool)
structure Cfg (n : Nat) where
 q : Fin n
 a : Bool
 left : List Bool
 right : List Bool
def top (l : List Bool) := l.headD false
def move (c : Cfg n) (q : Fin n) (w r : Bool) : Cfg n :=
 if r then ⟨q,top c.right,w::c.left,c.right.tail⟩
 else ⟨q,top c.left,c.left.tail,w::c.right⟩
def next (T : TM n) (c : Cfg n) :=
 match T c.q c.a with
 | none => c
 | some (q,w,r) => move c q w r
def trace (T : TM n) (c : Cfg n) : Nat → Cfg n
 | 0 => c
 | t+1 => trace T (next T c) t
def stops (T : TM n) (c : Cfg n) :=
 ∃ t, T (trace T c t).q (trace T c t).a = none
def number : List Bool → Nat
 | [] => 0
 | x::l => 2 * number l + x.toNat
abbrev Lab (n : Nat) := Fin n × Bool × Bool × Fin 11
def labels (n : Nat) : List (Lab n) :=
 (List.finRange n).flatMap fun q => [false,true].flatMap fun r =>
 [false,true].flatMap fun w => (List.finRange 11).map fun i => (q,r,w,i)
abbrev size (n : Nat) := (labels n).length
def idx (l : Lab n) : Fin (size n) :=
 ⟨(labels n).idxOf l, List.idxOf_lt_length_iff.mpr (by
   rcases l with ⟨q,r,w,i⟩
   cases r <;> cases w <;> simp [labels])⟩
theorem decode (l : Lab n) : (labels n).get (idx l) = l := by
 rw [List.get_eq_getElem]
 exact List.getElem_idxOf (idx l).isLt
def push (r : Bool) : Fin 3 := if r then 0 else 1
def pop (r : Bool) : Fin 3 := if r then 1 else 0
def entry (q : Fin n) (a : Bool) := idx (q,false,a,0)
def instruction (T : TM n) (l : Lab n) : Instr (size n) 3 :=
 let (q,r,w,i) := l
 let go := fun j => idx (q,r,w,j)
 match i.val with
 | 0 => match T q w with
   | none => .halt
   | some (p,b,s) =>
     let dest := idx (p,s,false,1)
     if b then .inc 2 dest else .test 2 dest dest
 | 1 => .test (push r) (go 4) (go 2)
 | 2 => .inc 2 (go 3)
 | 3 => .inc 2 (go 1)
 | 4 => .test 2 (go 6) (go 5)
 | 5 => .inc (push r) (go 4)
 | 6 => .test (pop r) (idx (q,r,false,9)) (go 7)
 | 7 => .test (pop r) (idx (q,r,true,9)) (go 8)
 | 8 => .inc 2 (go 6)
 | 9 => .test 2 (entry q w) (go 10)
 | _ => .inc (pop r) (go 9)
def prog (T : TM n) : Program (size n) 3 := fun j => instruction T ((labels n).get j)
def reg (r : Bool) (x y z : Nat) : Store 3 :=
 fun i => if i=2 then z else if i=push r then x else y
def state (q : Fin n) (r w : Bool) (i : Fin 11) (x y z : Nat) : Conf (size n) 3 :=
 (idx (q,r,w,i),reg r x y z)
def boundary (c : Cfg n) : Conf (size n) 3 :=
 (entry c.q c.a,reg true (number c.left) (number c.right) 0)
variable (T : TM n) (q : Fin n) (r w : Bool) (x y z : Nat)
theorem get (l : Lab n) : prog T (idx l) = instruction T l := by rw [prog,decode]
@[simp] theorem pp : reg r x y z (push r) = x := by cases r <;> rfl
@[simp] theorem rr : reg r x y z (pop r) = y := by cases r <;> rfl
@[simp] theorem zz : reg r x y z 2 = z := by rfl
@[simp] theorem incZ : add (reg r x y z) 2 = reg r x y (z+1) := by
 funext i; by_cases e : i=2 <;> simp [add,reg,e]
@[simp] theorem decZ : sub (reg r x y (z+1)) 2 = reg r x y z := by
 funext i; by_cases e : i=2 <;> simp [sub,reg,e]
theorem cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
@[simp] theorem incX : add (reg r x y z) (push r) = reg r (x+1) y z := by
 funext i; rcases cases3 i with h|h|h <;> subst i <;> cases r <;> rfl
@[simp] theorem decX : sub (reg r (x+1) y z) (push r) = reg r x y z := by
 funext i; rcases cases3 i with h|h|h <;> subst i <;> cases r <;> rfl
@[simp] theorem decY : sub (reg r x (y+1) z) (pop r) = reg r x y z := by
 funext i; rcases cases3 i with h|h|h <;> subst i <;> cases r <;> rfl
@[simp] theorem incY : add (reg r x y z) (pop r) = reg r x (y+1) z := by
 funext i; rcases cases3 i with h|h|h <;> subst i <;> cases r <;> rfl
abbrev R (n : Nat) := Conf (size n) 3
inductive Path (T : TM n) : R n → R n → Prop where
 | done (a : R n) : Path T a a
 | more {a b c : R n} : step (prog T) a = b → Path T b c → Path T a c
variable {T} {a b c : R n}
theorem Path.trans (f : Path T a b) (g : Path T b c) : Path T a c := by
 induction f with
 | done => exact g
 | more e _ ih => exact .more e (ih g)
variable (T)
@[simp] theorem v2 : (2 : Fin 11).val = 2 := rfl
@[simp] theorem v3 : (3 : Fin 11).val = 3 := rfl
@[simp] theorem v4 : (4 : Fin 11).val = 4 := rfl
@[simp] theorem v5 : (5 : Fin 11).val = 5 := rfl
@[simp] theorem v6 : (6 : Fin 11).val = 6 := rfl
@[simp] theorem v7 : (7 : Fin 11).val = 7 := rfl
@[simp] theorem v8 : (8 : Fin 11).val = 8 := rfl
@[simp] theorem v9 : (9 : Fin 11).val = 9 := rfl
@[simp] theorem v10 : (10 : Fin 11).val = 10 := rfl
theorem mul :
 Path T (state q r false 1 x y z) (state q r false 4 0 y (z+2*x)) := by
 induction x generalizing z with
 | zero =>
   refine .more (b:=state q r false 4 0 y z) ?_ (by simp; exact .done _)
   simp [step,state,get,instruction]
 | succ x ih =>
   refine .more (b:=state q r false 2 x y z) ?_ (.more (b:=state q r false 3 x y (z+1)) ?_
     (.more (b:=state q r false 1 x y (z+2)) ?_ ?_))
   all_goals try (solve | simp [step,state,get,instruction])
   rw [show z+2*(x+1) = z+2+2*x by omega]
   exact ih _
theorem shiftX : Path T (state q r false 4 x y z) (state q r false 6 (x+z) y 0) := by
 induction z generalizing x with
 | zero =>
   refine .more (b:=state q r false 6 x y 0) ?_ (.done _)
   simp [step,state,get,instruction]
 | succ z ih =>
   refine .more (b:=state q r false 5 x y z) ?_ (.more (b:=state q r false 4 (x+1) y z) ?_ ?_)
   all_goals try (solve | simp [step,state,get,instruction])
   rw [show x+(z+1) = x+1+z by omega]
   exact ih _
theorem div2 :
 Path T (state q r false 6 x (2*y+w.toNat) z) (state q r w 9 x 0 (z+y)) := by
 induction y generalizing z with
 | zero =>
   cases w
   · refine .more (b:=state q r false 9 x 0 z) ?_ (.done _)
     simp [step,state,get,instruction]
   · refine .more (b:=state q r false 7 x 0 z) ?_ (.more (b:=state q r true 9 x 0 z) ?_ (.done _))
     all_goals simp [step,state,get,instruction]
 | succ y ih =>
   let m := 2*y+w.toNat
   rw [show 2*(y+1)+w.toNat=m+1+1 by unfold m; omega]
   refine .more (b:=state q r false 7 x (m+1) z) ?_ (.more (b:=state q r false 8 x m z) ?_
     (.more (b:=state q r false 6 x m (z+1)) ?_ ?_))
   all_goals try (solve | simp [step,state,get,instruction])
   rw [show z+(y+1)=z+1+y by omega]
   exact ih _
theorem shiftY : Path T (state q r w 9 x y z) (entry q w,reg r x (y+z) 0) := by
 induction z generalizing y with
 | zero =>
   refine .more (b:=(entry q w,reg r x y 0)) ?_ (.done _)
   simp [step,state,get,instruction]
 | succ z ih =>
   refine .more (b:=state q r w 10 x y z) ?_ (.more (b:=state q r w 9 x (y+1) z) ?_ ?_)
   all_goals try (solve | simp [step,state,get,instruction])
   rw [show y+(z+1) = y+1+z by omega]
   exact ih _
theorem rest (a b : List Bool) :
 Path T (state q r false 1 (number a) (number b) w.toNat)
 (entry q (top b),reg r (number (w::a)) (number b.tail) 0) := by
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
 exact k
theorem swap : reg false y x z = reg true x y z := by
 funext i; rcases cases3 i with h|h|h <;> subst i <;> rfl
theorem macroStep (v : Cfg n) (h : T v.q v.a = some (q,w,r)) :
 Path T (step (prog T) (boundary v)) (boundary (next T v)) := by
 have s : step (prog T) (boundary v) =
    state q r false 1 (number (if r then v.left else v.right))
      (number (if r then v.right else v.left)) w.toNat := by
   cases w <;> cases r <;> simp [step,boundary,entry,get,instruction,h,state,swap]
 rw [s,next,h]
 cases r with
 | true => exact rest T q true w v.left v.right
 | false =>
   have t := rest T q false w v.right v.left
   rw [swap] at t
   exact t
theorem atHalt (v : Cfg n) :
 prog T (boundary v).1 = .halt ↔ T v.q v.a = none := by
 simp [boundary,entry,get,instruction]
 cases T v.q v.a with
 | none => simp
 | some a => rcases a with ⟨_,b,_⟩; cases b <;> simp
theorem run1 (a : R n) (j : Nat) :
 run (prog T) a (j+1) = run (prog T) (step (prog T) a) j := by
 induction j with
 | zero => rfl
 | succ j ih => exact congrArg (step (prog T)) ih
variable {T}
theorem earlier (h : Path T a b) (g : Halts (prog T) b) : Halts (prog T) a := by
 induction h with
 | done => exact g
 | more e _ ih =>
   obtain ⟨i,f⟩ := ih g
   exact ⟨i+1,by rw [run1,e,f]⟩
theorem later (h : Path T a b) (j : Nat) (g : prog T (run (prog T) a j).1 = .halt) :
 ∃ i, i ≤ j ∧ prog T (run (prog T) b i).1 = .halt := by
 induction h generalizing j with
 | done => exact ⟨j,Nat.le_refl _,g⟩
 | @more a b c e _ ih =>
   cases j with
   | zero =>
     change prog T a.1 = .halt at g
     have eq : a=b := by simpa [step,g] using e
     apply ih 0
     rw [← eq]; exact g
   | succ j =>
     rw [run1,e] at g
     obtain ⟨i,hi,f⟩ := ih j g
     exact ⟨i,by omega,f⟩
theorem fromTM (v : Cfg n) (h : stops T v) : Halts (prog T) (boundary v) := by
 obtain ⟨i,g⟩ := h
 induction i generalizing v with
 | zero => exact ⟨0,(atHalt T v).mpr g⟩
 | succ i ih =>
   cases e : T v.q v.a with
   | none => exact ⟨0,(atHalt T v).mpr e⟩
   | some a =>
     rcases a with ⟨q,w,r⟩
     exact earlier (.more rfl (macroStep T q r w v e)) (ih (next T v) g)
theorem toTM (v : Cfg n) (h : Halts (prog T) (boundary v)) : stops T v := by
 obtain ⟨i,g⟩ := h
 induction i using Nat.strongRecOn generalizing v with
 | ind i ih =>
   cases i with
   | zero => exact ⟨0,(atHalt T v).mp g⟩
   | succ i =>
     cases e : T v.q v.a with
     | none => exact ⟨0,e⟩
     | some a =>
       rcases a with ⟨q,w,r⟩
       rw [run1] at g
       obtain ⟨j,hj,b⟩ := later (macroStep T q r w v e) i g
       obtain ⟨t,f⟩ := ih j (by omega) (next T v) b
       exact ⟨t+1,f⟩
def encode (T : TM n) (v : Cfg n) := Bare.E (prog T) (boundary v)
theorem U4 (T : TM n) (v : Cfg n) :
 stops T v ↔ ∃ i y, Bare.orbit (encode T v) i = some y ∧ Bare.D y = .yes :=
 Iff.trans ⟨fromTM v,toTM v⟩ (Bare.U4 (prog T) (boundary v))
#print axioms U4
#print U4
end Tape
