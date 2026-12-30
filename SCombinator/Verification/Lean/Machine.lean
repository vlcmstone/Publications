import Controller
namespace Stride.RM
open Stride Head45
set_option maxHeartbeats 1500000
variable {n k d : Nat}
inductive Instr (n k : Nat) where
 | halt
 | inc (i : Fin k) (t : Fin n)
 | test (i : Fin k) (z t : Fin n)
abbrev Program (n k : Nat) := Fin n → Instr n k
abbrev Conf (n k : Nat) := Fin n × Store k
variable (P : Program n k)
def add (s : Store k) (i : Fin k) : Store k := fun j => if j=i then s j+1 else s j
def sub (s : Store k) (i : Fin k) : Store k := fun j => if j=i then s j-1 else s j
def step (a : Conf n k) : Conf n k :=
 match P a.1 with
 | .halt => a
 | .inc i t => (t,add a.2 i)
 | .test i z t => if a.2 i=0 then (z,a.2) else (t,sub a.2 i)
def run (a : Conf n k) : Nat → Conf n k
 | 0 => a
 | j+1 => step P (run a j)
def Halts (a : Conf n k) := ∃ j, P (run P a j).1 = .halt
def flag (j t : Fin n) : Nat := if j=t then 0 else 1
def F (j : Fin n) : Fin (n+n) := ⟨j.val,by omega⟩
def Z (j : Fin n) : Fin (n+n) := ⟨n+j.val,by omega⟩
def label (i : Fin (n+n)) : Fin n := if h : i.val<n then ⟨i.val,h⟩ else ⟨i.val-n,by omega⟩
def watch (i : Fin (n+n)) : Option (Fin k) :=
 if i.val<n then none else match P (label i) with
 | .test j _ _ => some j
 | _ => none
def view (a : Conf n k) : Store (n+n) := fun i =>
 flag (label i) a.1 + ((watch P i).map a.2).getD 0
theorem fval (a : Conf n k) (j : Fin n) : view P a (F j) = flag j a.1 := by
 simp [view,watch,label,F]
theorem zval (a : Conf n k) (j : Fin n) (i : Fin k) (z t : Fin n) (h : P j = .test i z t) :
 view P a (Z j) = flag j a.1 + a.2 i := by
 have h1 : ¬ n+j.val<n := by omega
 have b : label (Z j) = j := by apply Fin.ext; simp [label,Z,h1]
 simp only [view,watch,b,h]
 simp [Z,h1]
def jump (s t : Fin n) : Update (n+n) := fun i =>
 ⟨flag (label i) t + 1 - flag (label i) s,by unfold flag; split <;> split <;> omega⟩
def edit (j : Fin k) (v : Digit) : Update (n+n) :=
 fun i => if watch P i = some j then v else 1
theorem movePC (s t : Fin n) (x : Store k) :
 Moves (view P (s,x)) (jump s t) (view P (t,x)) := by
 intro i
 simp only [view,jump,flag]
 split <;> split <;> omega
theorem incr (s : Fin n) (x : Store k) (j : Fin k) :
 Moves (view P (s,x)) (edit P j 2) (view P (s,add x j)) := by
 intro i
 cases h : watch P i with
 | none => simp [view,edit,h]
 | some r =>
   by_cases e : r=j <;> simp [view,edit,h,add,e] <;> omega
theorem decr (s : Fin n) (x : Store k) (j : Fin k) (h0 : x j ≠ 0) :
 Moves (view P (s,x)) (edit P j 0) (view P (s,sub x j)) := by
 intro i
 cases h : watch P i with
 | none => simp [view,edit,h]
 | some r =>
   by_cases e : r=j <;> simp [view,edit,h,sub,e] <;> omega
def row (j : Fin n) : Table (n+n) :=
 match P j with
 | .halt => []
 | .inc i t => [(F j,[jump j t,edit P i 2])]
 | .test i z t => [(Z j,[jump j z]),(F j,[jump j t,edit P i 0])]
def program := (List.finRange n).flatMap (row P)
theorem other (a : Conf n k) (j : Fin n) (h : j ≠ a.1) (r : Table (n+n)) :
 choose (view P a) (row P j ++ r) = choose (view P a) r := by
 unfold row
 cases e : P j with
 | halt => rfl
 | inc => simp [choose,fval,flag,h]
 | test i z t => simp [choose,fval,zval P a j i z t e,flag,h]
theorem haltAll (a : Conf n k) (g : P a.1 = .halt) (l : List (Fin n)) :
 choose (view P a) (l.flatMap (row P)) = none := by
 induction l with
 | nil => rfl
 | cons j l ih =>
   rw [List.flatMap_cons]
   by_cases e : j=a.1
   · subst j
     simpa only [row,g,List.nil_append] using ih
   · rw [other P a j e,ih]
theorem active (a : Conf n k) (g : P a.1 ≠ .halt) (l : List (Fin n)) (b : a.1 ∈ l) :
 ∃ w, choose (view P a) (l.flatMap (row P)) = some w ∧
 Changes (view P a) w (view P (step P a)) := by
 induction l with
 | nil => simp at b
 | cons j l ih =>
   rw [List.flatMap_cons]
   by_cases e : j=a.1
   · subst j
     unfold row step
     cases h : P a.1 with
     | halt => contradiction
     | inc i t =>
       exact ⟨_,by simp [choose,fval,flag],.cons (.cons (.nil _) (incr P a.1 a.2 i)) (movePC P _ t _)⟩
     | test i z t =>
       by_cases e : a.2 i=0
       · simp only [ite_eq_left e]
         exact ⟨_,by simp [choose,zval P a _ _ _ _ h,flag,e],.cons (.nil _) (movePC P a.1 z a.2)⟩
       · simp only [ite_eq_right e]
         exact ⟨_,by simp [choose,zval P a _ _ _ _ h,fval,flag,e],
           .cons (.cons (.nil _) (decr P a.1 a.2 i e)) (movePC P _ t _)⟩
   · rw [other P a j e]
     exact ih ((List.mem_cons.mp b).resolve_left (Ne.symm e))
theorem legal (a : Conf n k) : Legal (program P) (fun i => view P (run P a i)) := by
 intro i w e
 by_cases h : P (run P a i).1 = .halt
 · rw [program,haltAll P _ h] at e; contradiction
 obtain ⟨v,f,g⟩ := active P (run P a i) h (List.finRange n) (by simp)
 rw [program,f] at e
 cases e
 exact g
theorem terminal (a : Conf n k) :
 choose (view P a) (program P) = none ↔ P a.1 = .halt := by
 constructor
 · intro e
   apply Classical.byContradiction; intro h
   obtain ⟨_,f,_⟩ := active P a h (List.finRange n) (by simp)
   rw [program,f] at e; contradiction
 · intro h
   exact haltAll P a h _
def bound (c : Store d) := (List.ofFn c).foldr Nat.max 0
theorem enough (c : Store d) (i : Fin d) : c i ≤ bound c := by
 have aux (l : List Nat) (a : Nat) (h : a ∈ l) : a ≤ l.foldr Nat.max 0 := by
   induction l with
   | nil => simp at h
   | cons b l ih =>
     rw [List.foldr_cons]
     rcases List.mem_cons.mp h with e|e
     · subst a; exact Nat.le_max_left _ _
     · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)
 exact aux _ _ (by simp)
def clearing (d : Nat) : Nat → List (Update d)
 | 0 => []
 | t+1 => (fun i => if t < initial d i then 0 else 1) :: clearing d t
def loading (c : Store d) : Nat → List (Update d)
 | 0 => []
 | t+1 => (fun i => if t < c i then 2 else 1) :: loading c t
theorem cleared (d t : Nat) : Models (fun i => initial d i - t) (clearing d t) := by
 induction t with
 | zero => exact init d
 | succ t ih =>
   apply update ih
   intro i
   by_cases e : t < initial d i <;> simp [e] <;> omega
def startLog (c : Store d) := loading c (bound c) ++ clearing d (M d)
theorem ready (c : Store d) : Models c (startLog c) := by
 have a (t : Nat) : Models (fun i => min t (c i)) (loading c t ++ clearing d (M d)) := by
   induction t with
   | zero =>
     have eq : (fun i => min 0 (c i)) = (fun i => initial d i - M d) := by
       funext i; unfold initial; omega
     rw [eq]; exact cleared d _
   | succ t ih =>
     apply update ih
     intro i
     by_cases e : t < c i <;> simp [e] <;> omega
 have b : (fun i => min (bound c) (c i)) = c := by
   funext i; have := enough c i; omega
 have f := a (bound c)
 rw [b] at f
 exact f
def seed (a : Conf n k) := encode (program P) (startLog (view P a))
theorem universal (a : Conf n k) :
 Return47.Closed (seed P a) ∧ (Seal145.detects (seed P a) ↔ Halts P a) := by
 refine ⟨Seal145.pure _,?_⟩
 apply (exactOrbit (s:=fun i => view P (run P a i)) (ready _) (legal P a)).trans
 exact exists_congr fun j => terminal P _
#print axioms universal
#print universal
end Stride.RM
