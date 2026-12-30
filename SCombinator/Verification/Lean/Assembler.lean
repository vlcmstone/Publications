import Block
namespace Asm
set_option maxHeartbeats 2500000
structure Enum (α : Type) where
 xs : List α
 all : ∀ a, a ∈ xs
variable {α β : Type}
def idx [DecidableEq α] (l : Enum α) (a : α) : Fin l.xs.length :=
 ⟨l.xs.idxOf a, List.idxOf_lt_length_iff.mpr (l.all a)⟩
@[simp] theorem get [DecidableEq α] (l : Enum α) (a : α) :
 l.xs.get (idx l a) = a := by rw [List.get_eq_getElem]; exact List.getElem_idxOf (idx l a).isLt

inductive Op (α β : Type) where
 | halt
 | add (mask : β → Bool) (t : α)
 | sub (j : β) (z t : α)
structure Code (α β : Type) where
 pc : Enum α
 reg : Enum β
 op : α → Op α β
variable [DecidableEq α] [DecidableEq β] (P : Code α β)
def lower (o : Op α β) : Matrix.Instr P.pc.xs.length P.reg.xs.length :=
 match o with
 | .halt => .halt
 | .add m t => .inc (fun j => m (P.reg.xs.get j)) (idx P.pc t)
 | .sub j z t => .test (idx P.reg j) (idx P.pc z) (idx P.pc t)
def code : Matrix.Program P.pc.xs.length P.reg.xs.length :=
 fun i => lower P (P.op (P.pc.xs.get i))
def fill (s : β → Nat) := fun j => s (P.reg.xs.get j)
def H (a : α) (s : β → Nat) := Matrix.Halts (code P) (idx P.pc a, fill P s)
def inc (s : β → Nat) (m : β → Bool) := fun j => if m j then s j+1 else s j
def dec (s : β → Nat) (k : β) := fun j => if j=k then s j-1 else s j
theorem tick {n k} (Q : Matrix.Program n k) (v : Matrix.Conf n k) :
 Matrix.Halts Q v ↔ Matrix.Halts Q (Matrix.step Q v) := by
 have b (i) : Matrix.run Q v (i+1) = Matrix.run Q (Matrix.step Q v) i := by
   induction i with
   | zero => rfl
   | succ _ ih => exact congrArg (Matrix.step Q) ih
 constructor
 · rintro ⟨_|i,h⟩
   · change Q v.1 = .halt at h
     exact ⟨0,by simp [Matrix.run,Matrix.step,h]⟩
   · rw [b] at h; exact ⟨i,h⟩
 · rintro ⟨i,h⟩; exact ⟨i+1,by rw [b]; exact h⟩
variable {P} {a t z : α} {m : β → Bool} {j : β}
theorem add (e : P.op a = .add m t) (s : β → Nat) :
 H P a s ↔ H P t (inc s m) := by
 unfold H
 rw [tick]
 simp only [Matrix.step,code,get,e,lower]; rfl
def Valid (l : Enum β) := l.xs.Nodup
theorem sub (b : Valid P.reg) (e : P.op a = .sub j z t) (s : β → Nat) :
 H P a s ↔ if s j=0 then H P z s else H P t (dec s j) := by
 have eq : Matrix.sub (fill P s) (idx P.reg j) = fill P (dec s j) := by
   funext i
   have x : P.reg.xs.get i = j ↔ i = idx P.reg j := by
     constructor
     · intro h
       exact Fin.ext (List.Nodup.eq_of_getElem_eq b i.isLt (idx P.reg j).isLt (h.trans (get P.reg j).symm))
     · intro h; rw [h,get]
   simp only [Matrix.sub,fill,dec,x]
 unfold H
 rw [tick]
 simp only [Matrix.step,code,get,e,lower,eq]
 have g : fill P s (idx P.reg j) = s j := by simp only [fill,get]
 rw [g]
 split <;> rfl
theorem rows (P : Code α β) : (Matrix.program (code P)).length ≤ 2*P.pc.xs.length := by
 have b (l : List (Fin P.pc.xs.length)) :
    (l.flatMap (Matrix.row (code P))).length ≤ 2*l.length := by
   induction l with
   | nil => simp
   | cons i l ih =>
     rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
     have h : (Matrix.row (code P) i).length ≤ 2 := by
       unfold Matrix.row; cases code P i <;> simp
     omega
 unfold Matrix.program
 simpa only [List.length_finRange] using b (List.finRange P.pc.xs.length)
end Asm
