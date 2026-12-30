import UniqueSignal
namespace Matrix
open Stride Head45
set_option maxHeartbeats 1500000
variable {n k d : Nat}
inductive Instr (n k : Nat) where
 | halt
 | inc (i : Fin k → Bool) (t : Fin n)
 | test (i : Fin k) (z t : Fin n)
abbrev Program (n k : Nat) := Fin n → Instr n k
abbrev Conf (n k : Nat) := Fin n × Store k
variable (P : Program n k)
def add (s : Store k) (i : Fin k → Bool) : Store k := fun j => if i j then s j+1 else s j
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
def mask (j : Fin k → Bool) : Update (n+n) := fun i => if ((watch P i).map j).getD false then 2 else 1
theorem incr (s : Fin n) (x : Store k) (j : Fin k → Bool) :
 Moves (view P (s,x)) (mask P j) (view P (s,add x j)) := by
 intro i
 cases h : watch P i with
 | none => simp [view,mask,h]
 | some r =>
   cases e : j r <;> simp [view,mask,h,add,e] <;> omega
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
 | .inc i t => [(F j,[jump j t,mask P i])]
 | .test i z t => [(Z j,[jump j z]),(F j,[jump j t,edit P i 0])]
def program := (List.finRange n).flatMap (row P)
theorem other (a : Conf n k) (j : Fin n) (h : j ≠ a.1) (r : Table (n+n)) :
 choose (view P a) (row P j ++ r) = choose (view P a) r := by
 unfold Matrix.row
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
     unfold Matrix.row step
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

def seed (a : Conf n k) :=
 let r := program P
 let p := Pack.keys r
 Pack.seed (Pack.packRows p r) (view P a ∘ p) (Pack.distance (view P a ∘ p))
theorem exact (a : Conf n k) :
 Halts P a ↔ ∃ i y, Bare.orbit (seed P a) i = some y ∧ Bare.D y = .yes := by
 have z := Pack.compact (Pack.packed (program P)) (legal P a) _ (Pack.enough (view P a ∘ Pack.keys (program P)))
 exact (exists_congr (fun i => (terminal P (run P a i)).symm)).trans z
theorem size (q : Fin n) :
 SizeH.nodes (seed P (q,fun _ => 0)) ≤ 2196*((program P).length+2)^3 := by
 have h : Pack.short (program P) := by
   intro a g
   obtain ⟨j,_,e⟩ := List.mem_flatMap.mp g
   unfold Matrix.row at e
   cases h1 : P j <;> simp [h1] at e <;> grind
 apply Pack.bound _ (Pack.shrink _ _ h)
 · simp [Pack.packRows]
 · intro i
   simp only [Function.comp_apply,view,flag]
   cases watch P _ <;> simp <;> split <;> omega
#print axioms exact
#print axioms size
end Matrix
