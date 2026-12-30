import BinaryStack
namespace BinaryWriter
open Head45 Head45.Term Routes60 Dir Indexed DoubleLog RestoreLog PowerWord
open BinaryPacket
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
structure Item where
  delay : Nat
  cost : Nat
  code : Term
  packet : Wd
def Valid (R : Dir → Wd → Wd → Prop) (i : Item) :=
  Packet R i.packet i.cost ∧ Emits R i.code i.packet ∧ i.cost ≤ 5
def safe (i : Item) := ∀ {R}, Rules R → Valid R i
def fixed (j : Stride.Digit) : Item := ⟨0,j.val,give j.val,Indexed.os j.val⟩
def update (d : Nat) (z : Bool) : Item := ⟨d,1+z.toNat,give (1+z.toNat),Indexed.os (1+z.toNat)⟩
def push (f z : Bool) (j : Stride.Digit) : Item :=
  ⟨f.toNat,1+z.toNat+3,nested (1+z.toNat) j,Indexed.os (1+z.toNat) ++ inner j⟩
theorem fixedSafe (j : Stride.Digit) : safe (fixed j) :=
  fun sys => ⟨BinaryPacket.plain sys _,giveOut sys _,by change j.val ≤ 5; omega⟩
theorem updateSafe (d : Nat) (z : Bool) : safe (update d z) :=
  fun sys => ⟨BinaryPacket.plain sys _,giveOut sys _,by change 1+z.toNat ≤ 5; cases z <;> decide⟩
theorem pushSafe (f z : Bool) (j : Stride.Digit) : safe (push f z j) :=
  fun sys => ⟨pushCost sys _ _,nestedOut sys _ _,by change 1+z.toNat+3 ≤ 5; cases z <;> decide⟩

def row (h : Nat) (i : Item) (last : Bool) :=
  BinaryPacket.tile (mass B (h+i.cost+1))
    (if last then Indexed.os (h+1) else [op A (mass A h)]) i.delay i.cost 5 i.code
def rows (h : Nat) : List Item → Wd
 | [] => []
 | i::l => row h i l.isEmpty ++ rows h l
def pad : List Item → Wd
 | [] => []
 | i::l => Indexed.os (i.delay+1) ++ (if l.isEmpty then [] else a0 :: pad l)
def charge : List Item → Nat
 | [] => 0
 | i::l => i.delay+2+charge l
theorem padEq (a : List Item) : pad a = Indexed.os (charge a - 1) := by
  induction a with
  | nil => rfl
  | cons i l ih =>
    rw [pad,charge]
    cases l with
    | nil => simp [charge]
    | cons j l =>
      have e : 0 < charge (j::l) := by rw [charge]; omega
      rw [show i.delay+2+charge (j::l)-1=i.delay+1+(charge (j::l)-1+1) by omega,
          Stride.osAdd (i.delay+1),ih]
      rfl

variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {s l r : Wd} {h b : Nat}
include sys
theorem writeAll (a : List Item) (non : a ≠ []) (ok : ∀ i ∈ a, Valid R i)
    (f : Hom A s (h+1) b)
    (e : R A (rows h a ++ l) (s ++ (pad a ++ r))) : R A l r := by
  induction a generalizing s b with
  | nil => contradiction
  | cons i t ih =>
    obtain ⟨p,g,_⟩ := ok i (by simp)
    rw [rows,List.append_assoc,pad,List.append_assoc] at e
    cases t with
    | nil =>
      obtain ⟨_,_,u,y⟩ := BinaryPacket.write sys i.delay 5 p g (h:=h)
        (numeric _ _) (plainA _) f e
      rw [u.zero] at y
      exact y
    | cons j a =>
      obtain ⟨t,c,u,y⟩ := BinaryPacket.write sys i.delay 5 p g (h:=h)
        (numeric _ _) (rightUnit (numeric _ _)) f e
      apply ih (by simp) (fun d q => ok d (by simp [q])) (u.join (plainA 1))
      rw [List.append_assoc]; exact y

def body (h : Nat) (a : List Item) :=
  if a.isEmpty then [] else mass A (h+1) ++ (pad a ++ rows h a)
def pen (h : Nat) (a : List Item) := op A (body h a)
theorem writer (h : Nat) (a : List Item) (ok : ∀ i ∈ a, Valid R i)
    (e : R A (body h a ++ l) (body h a ++ r)) :
    R A l (rows h a ++ r) := by
  by_cases n : a=[]
  · subst a; exact e
  rw [body,ite_eq_right (by simp [n])] at e
  simp only [List.append_assoc] at e
  obtain ⟨_,_,g,u⟩ := installA sys (numeric A (h+1)) e
  rw [padEq] at u
  have t := stripA sys (charge a-1) u
  rw [← padEq] at t
  exact writeAll sys a n ok g t

omit sys in
theorem makeAppend (u v : Wd) (x : Term) :
    make (u++v) x = make v (make u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

open BinaryRoute
omit sys in
theorem uniform (h : Nat) (a : List Item) (ok : ∀ i ∈ a, safe i) :
    ∃ b c, ∀ x : Term, State (pen h a ⬝ x) x x b c A [] (rows h a) := by
  let z := body h a
  let R := Reach A z z
  have e : R A (z++[]) (z++[]) := by simp only [List.append_nil]; exact ⟨_,_,.nil⟩
  have sys := reachRules A z z
  have o : ∀ i ∈ a, Valid R i := fun i m => ok i m sys
  have d := writer sys h a o (l:=[]) (r:=[]) e
  rw [List.append_nil] at d
  obtain ⟨k,f,v⟩ := d
  refine ⟨0+18*k,(0+6*z.length+25)+f+k*(0+18*k),fun x => ?_⟩
  have t : Within 0 (pen h a ⬝ x) (op A z) x :=
    ⟨0,by decide,fun _ => ⟨_,rfl⟩⟩
  have s := BinaryRoute.act t (l:=[]) (r:=[]) (p:=x) (q:=x) (n:=0)
    (Pass.id _ _ _) (Pass.id _ _ _)
  rw [List.append_nil] at s
  exact v.run s
#print axioms padEq
#print axioms writeAll
#print axioms writer
#print axioms uniform
end BinaryWriter
