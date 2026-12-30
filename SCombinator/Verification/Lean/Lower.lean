import Square
namespace Limits
open Stride Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove SizeH
set_option maxHeartbeats 3000000
variable {m n k : Nat}
theorem storage (w : Wd) (u : Term) : w.length ≤ wt (cells w u) := by
 induction w with
 | nil => simp
 | cons x w ih => simp only [cells,cell,wt,t,delta,List.length_cons]; omega
theorem width (m : Nat) (v : List Digit) : m*v.length ≤ (stream m v).length := by
 have l (i : Nat) : (ls i).length = i := by
   induction i with
   | zero => rfl
   | succ i ih => exact congrArg Nat.succ ih
 have o (i : Nat) : (Indexed.os i).length = i := by
   induction i with
   | zero => rfl
   | succ i ih => exact congrArg Nat.succ ih
 induction v with
 | nil => simp
 | cons x v ih =>
   unfold stream at *
   rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
   simp only [tile,List.length_cons,List.length_append,l,o]
   omega
theorem cube (r : Table m) (v : Store m) (h : ∀ i, v i ≤ 1) :
 m^3 ≤ nodes (Pack.seed r v (Pack.distance v)) := by
 have e : m ≤ Pack.distance v := by
   cases m with
   | zero => omega
   | succ q =>
     have a := (Pack.enough v ⟨0,by omega⟩).1
     have b := h ⟨0,by omega⟩
     simp only [initial,M] at a
     omega
 let u := Pack.direct v (Pack.distance v)
 have z := width (M m) (docs u)
 rw [docsLen,show u.length = Pack.distance v from Pack.directLength _ _] at z
 have g : m^3 ≤ M m*((m+1)*Pack.distance v) := by
   rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]
   exact Nat.mul_le_mul (by unfold M; omega) (Nat.mul_le_mul (by omega) e)
 have y := storage (mem u) (cap (ctrl r) S)
 rw [mem,List.length_append,tapeV] at y
 have a := total (Stride.raw r u)
 change m^3 ≤ nodes (Bare.strip (Seal145.close (Stride.raw r u)))
 have b : m^3 ≤ wt (Stride.raw r u) := by
   simp only [Stride.raw,Routes60.seed,plain,cells,cap,wt,o,f0,t,s,Head45.d,w,mem,tapeV] at y ⊢
   omega
 omega
theorem dense (P : Matrix.Program n k) (q : Fin n) :
 (Matrix.program P).length^3 ≤ nodes (Matrix.seed P (q,fun _ => 0)) := by
 apply cube
 intro i
 simp only [Function.comp_apply,Matrix.view,Matrix.flag]
 cases Matrix.watch P _ <;> simp <;> split <;> omega
theorem speed (P : Matrix.Program n k) (q : Fin n) (i : Fin k) (t : Nat) :
 (Matrix.run P (q,fun _ => 0) t).2 i ≤ t := by
 induction t with
 | zero => exact Nat.le_refl _
 | succ t ih =>
   rw [Matrix.run,Matrix.step]
   split
   · omega
   · simp only [Matrix.add]; split <;> omega
   · split <;> simp only [Matrix.sub] <;> try split
     all_goals omega
theorem exponential (P : Matrix.Program n k) (q : Fin n) (i : Fin k) (t b : Nat)
 (h : (Matrix.run P (q,fun _ => 0) t).2 i = Tape.number (List.replicate b true)) :
 2^b ≤ t+1 := by
 have g : Tape.number (List.replicate b true)+1 = 2^b := by
   clear h
   induction b with
   | zero => rfl
   | succ b ih =>
     rw [List.replicate_succ,Tape.number,Nat.pow_succ]
     simp only [Bool.toNat_true]; omega
 have := speed P q i t
 omega
#print axioms dense
#print axioms exponential
open Grid Asm
theorem gridCost {r c : Nat} (A : Plan n r c) :
 (2*(r+1))^3 ≤ nodes (tree A) := by
 let P := machine A
 let cost := fun x => match P.op x with
   | .halt => 0
   | .add _ _ => 1
   | .sub _ _ _ => 2
 have b (l : List (Fin P.pc.xs.length)) :
    (l.flatMap (Matrix.row (Asm.code P))).length =
    ((l.map P.pc.xs.get).map cost).sum := by
   induction l with
   | nil => rfl
   | cons i l ih =>
     simp only [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
     unfold Matrix.row Asm.code cost
     cases P.op (P.pc.xs.get i) <;> rfl
 have u : (List.finRange P.pc.xs.length).map P.pc.xs.get = P.pc.xs := by
   apply List.ext_getElem
   · simp
   · intro i a b; simp
 have a (l : List (I r)) : ((l.map PC.ret).map cost).sum = 2*l.length := by
   induction l with
   | nil => rfl
   | cons j l ih =>
     rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ]
     exact Nat.add_comm _ _
 apply Nat.le_trans _ (dense (Asm.code P) _)
 apply Nat.pow_le_pow_left
 rw [Matrix.program,b,u]
 change _ ≤ ((pcs n r c).xs.map cost).sum
 simp only [pcs,List.map_append,List.sum_append,a,List.length_finRange]
 omega
theorem floor (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 (2*(Nat.sqrt x.tail.length+2))^3 ≤ nodes (encode T p x) :=
 gridCost (plan T p x)
#print axioms floor
end Limits
