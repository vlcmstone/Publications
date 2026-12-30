import Assembler
namespace Grid
open Asm
set_option maxHeartbeats 3000000
abbrev I (n : Nat) := Fin (n+1)
def zero (n : Nat) : I n := ⟨0,by omega⟩
def nxt {n} (i : I n) : I n := ⟨min n (i.val+1),by omega⟩
inductive Reg (r c : Nat) where
 | base (j : Fin 3)
 | bit (j : I c)
 | flag (j : I r)
 deriving DecidableEq
inductive PC (n r c : Nat) where
 | old (j : Fin n)
 | row (j : I r)
 | ret (j : I r)
 | col (j : I c) (phase : Fin 7)
 deriving DecidableEq
variable {n r c : Nat}
open Reg PC
def regs (r c : Nat) : Enum (Reg r c) where
 xs := (List.finRange 3).map base ++ (List.finRange (c+1)).map bit ++ (List.finRange (r+1)).map flag
 all := by intro a; cases a <;> simp
theorem nod {α β : Type} {l : List α} (h : l.Nodup) (f : α → β)
 (g : ∀ i j, f i = f j → i=j) : (l.map f).Nodup := by
 rw [List.Nodup,List.pairwise_map]
 exact List.Pairwise.imp (fun {a b} h e => h (g a b e)) h
theorem valid (r c) : Valid (regs r c) := by
 unfold Valid regs
 simp only [List.nodup_append]
 refine ⟨⟨nod (List.nodup_finRange _) _ (by simp),nod (List.nodup_finRange _) _ (by simp),?_⟩,nod (List.nodup_finRange _) _ (by simp),?_⟩
 all_goals simp <;> grind
def pcs (n r c : Nat) : Enum (PC n r c) where
 xs := (List.finRange n).map old ++ (List.finRange (r+1)).map row ++
   (List.finRange (r+1)).map ret ++ (List.finRange (c+1)).flatMap fun j =>
     (List.finRange 7).map (col j)
 all := by intro a; cases a <;> simp
theorem count (n r c) : (pcs n r c).xs.length = n+2*(r+1)+7*(c+1) := by
 have b (l : List (I c)) :
   (l.flatMap fun j => (List.finRange 7).map (PC.col (n:=n) (r:=r) j)).length = 7*l.length := by
   induction l with
   | nil => simp
   | cons j l ih => rw [List.flatMap_cons,List.length_append,ih]; simp; omega
 unfold pcs
 simp only [List.length_append,List.length_map,b,List.length_finRange]
 omega
structure Plan (n r c : Nat) where
 Q : Stride.RM.Program n 3
 start : Fin n
 bits : I r → I c → Bool
def mask (i : Fin 3) : Reg r c → Bool
 | base k => decide (k=i)
 | _ => false
def load (B : I c → Bool) (i : I r) : Reg r c → Bool
 | base _ => false
 | bit j => B j
 | flag k => decide (k=i)
def lower (A : Plan n r c) : PC n r c → Op (PC n r c) (Reg r c)
 | old i => match A.Q i with
   | .halt => .halt
   | .inc k j => .add (mask k) (old j)
   | .test k z t => .sub (base k) (old z) (old t)
 | row i => if i.val<r then .add (load (A.bits i) i) (col (zero c) 0)
     else .add (fun _ => false) (old A.start)
 | ret i => .sub (flag i) (ret (nxt i)) (row (nxt i))
 | col j a =>
   match a.val with
   | 0 => if j.val<c then .sub (bit j) (col j 2) (col j 1)
          else .add (fun _ => false) (ret (zero r))
   | 1 => .add (mask 2) (col j 2)
   | 2 => .sub (base 1) (col j 5) (col j 3)
   | 3 => .add (mask 2) (col j 4)
   | 4 => .add (mask 2) (col j 2)
   | 5 => .sub (base 2) (col (nxt j) 0) (col j 6)
   | _ => .add (mask 1) (col j 5)
def machine (A : Plan n r c) : Code (PC n r c) (Reg r c) :=
 ⟨pcs n r c,regs r c,lower A⟩
end Grid
