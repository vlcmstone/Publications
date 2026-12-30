import Emulation
namespace LocalBlocks
open Head45 Head45.Term Routes60 Dir Indexed Grove Stride
theorem cat (x y : Wd) (a : Term) :
 make (x++y) a = make y (make x a) := by
 induction x generalizing a with
 | nil => rfl
 | cons b x ih => exact ih (install a (row b))
def patch (v : Digit) (base : Term) : Wd :=
 make (ls v.val ++ [g0,b0,give v.val]) base :: (ls v.val ++ Indexed.os (2-v.val))
theorem localTile (m : Nat) (v : Digit) :
 tile m v = patch v (op B (ls (m+1))) ++ Indexed.os (m+2) := by
 have a : ls (v.val+1) ++ ls m = ls (m+1) ++ ls v.val := by
   rw [← lsAdd,← lsAdd,show v.val+1+m=m+1+v.val by omega]
 have b : Indexed.os (m+4-v.val) = Indexed.os (2-v.val) ++ Indexed.os (m+2) := by
   rw [← osAdd,show m+4-v.val=2-v.val+(m+2) by omega]
 simp only [tile,Pn,wire,mid,X,U,patch,List.cons_append]
 rw [← List.append_assoc,a,List.append_assoc,b,List.append_assoc]
 exact congrArg (fun z => z :: (ls v.val ++ (Indexed.os (2-v.val) ++ Indexed.os (m+2)))) (cat _ _ _)
open Matrix
variable {n k m : Nat} {P : Program n k} {s t : Fin n} {B : Fin k → Bool}
theorem safe (h : P s = .inc B t) (u : Fin (n+n)) :
 1 ≤ (jump s t u).val + (mask P B u).val ∧
 (jump s t u).val + (mask P B u).val ≤ 3 := by
 by_cases e : label u = s
 · have g : watch P u = none := by unfold watch; split <;> simp [e,h]
   simp [jump,mask,g,flag,e]; split <;> omega
 · simp [jump,mask,flag,e]; split <;> split <;> simp <;> omega
theorem alwaysOne (h : P s = .inc B t) (p : Fin m → Fin (n+n)) :
 (Pack.fuse p [jump s t,mask P B]).length = 1 := by
 unfold Pack.fuse
 simp only [dite_eq_left (fun i => safe h (p i)),List.length_cons,List.length_nil]
#print axioms alwaysOne
#print axioms localTile
end LocalBlocks
