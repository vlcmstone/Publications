import LogTape
namespace LogProof
open Tape Loader
set_option maxHeartbeats 3000000
variable {n : Nat} {T : TM n} {out : Print n} {w : List Bool} (p : Fin n) (x : List Bool)
def extendPrint (out : Print n) : Print (count n x) := fun j b =>
 if h : j.val<n then out ⟨j.val,h⟩ b else none

theorem oldPrint {v : Cfg n} (g : Produces T out v w) :
 Produces (Loader.extend T p x) (extendPrint x out) (lift x v) w := by
 induction g with
 | halt h => exact .halt (by simp [lift,Loader.extend,old,h])
 | @more c w h _ ih =>
   have b := Produces.more (T:=Loader.extend T p x) (out:=extendPrint x out) (c:=lift x c) (w:=w)
     (by simp [lift,Loader.extend,old,h])
   rw [oldstep] at b
   simpa [extendPrint,lift,old] using b ih

theorem loader (g : Produces T out (entered p x) w) (i : Nat) (h : i ≤ x.length) :
 Produces (Loader.extend T p x) (extendPrint x out) (frame x n i h) w := by
 have b : extendPrint x out (frame x n i h).q false = none := by
   simp [extendPrint,frame,extra,show ¬n+i<n by omega]
 induction i with
 | zero =>
   have e : Loader.extend T p x (extra x n 0 h) false = some (old x p,false,true) := by
     simp [Loader.extend,extra]
   have a := Produces.more (T:=Loader.extend T p x) (out:=extendPrint x out) (c:=frame x n 0 h) (w:=w)
     (by simp only [frame,e]; simp)
   simp only [frame] at b
   simp only [next,frame,e,b] at a
   exact a (oldPrint p x g)
 | succ i ih =>
   have l : i<x.length := h
   have e : Loader.extend T p x (extra x n (i+1) h) false =
       some (extra x n i (by omega),x[i],false) := by
     simp [Loader.extend,extra,show ¬ n+(i+1)<n by omega]
   have a := Produces.more (T:=Loader.extend T p x) (out:=extendPrint x out) (c:=frame x n (i+1) h) (w:=w)
     (by simp only [frame,e]; simp)
   simp only [frame] at b
   simp only [next,frame,e,b] at a
   have y := ih (by omega) (by simp [extendPrint,frame,extra,show ¬n+i<n by omega])
   unfold frame at y
   rw [List.drop_eq_getElem_cons l] at y
   exact a y

theorem finite {v : Cfg n} (g : Produces T out v w) : stops T v := by
 induction g with
 | halt h => exact ⟨0,h⟩
 | more h _ ih => exact (tick _ _ h).mpr ih

theorem loaded :
 Produces (Loader.extend T p x) (extendPrint x out) (blank n x) w ↔ Produces T out (Contract.input p x) w := by
 have same : Produces T out (entered p x) w ↔ Produces T out (Contract.input p x) w := by
   rw [← tape,← tape]; rfl
 rw [← same]
 have f {y} (h : Produces T out (entered p x) y) :
    Produces (Loader.extend T p x) (extendPrint x out) (blank n x) y := by
   have a := loader p x h x.length (Nat.le_refl _)
   simp only [frame,List.drop_length] at a
   exact a
 refine ⟨fun g => ?_,f⟩
 have b := loadWord T p x x.length (Nat.le_refl _)
 simp only [frame,List.drop_length] at b
 obtain ⟨y,d⟩ := existsWord out (b.mp (finite g))
 rw [unique (forward g) (forward (f d))]
 exact d

def seedTM (T : TM n) (out : Print n) :=
 seedRM (prog (Loader.extend T p x)) (marks (extendPrint x out)) (boundary (blank n x))

theorem transducer :
 Produces T out (Contract.input p x) w ↔ Answer LeftmostH.iter (seedTM p x T out) w := by
 rw [seedTM,register,tape,loaded]
#print axioms transducer
end LogProof
