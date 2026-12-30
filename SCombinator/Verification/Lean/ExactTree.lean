import ExactDigit
namespace ExactTree
open SizeH Head45 Head45.Term Routes60 Dir Indexed Grove Stride Return47
variable {d n k : Nat}
def mass (ws : List (Update d)) := ((docs ws).map Fin.val).sum
def controller : Table d → Nat
 | [] => 4
 | (j,ws)::r => 159 + 72*j.val + (222+60*M d)*((d+1)*ws.length) +
   48*mass ws + controller r
theorem control (r : Table d) : wt (ctrl r) = controller r := by
 induction r with
 | nil => rfl
 | cons e r ih =>
   obtain ⟨j,ws⟩ := e
   have g : cost [g0,b0,b0] = 72 := rfl
   rw [ctrl,lineCost,query,b,pad,SizeH.cat,SizeH.lb,g,ink,ExactDigit.exactPen,docsLen,ih,controller,mass]
   omega
theorem memo (v : Wd) (x : Term) :
 wt (cells v x) + 6*v.length = wt x + cost v := by
 induction v with
 | nil => simp [cells,cost]
 | cons a r ih => simp only [cells,cell,wt,t,delta,cost,List.length_cons]; omega
theorem len (m : Nat) (v : List Digit) : (stream m v).length=(m+5)*v.length := by
 induction v with
 | nil => simp [stream]
 | cons a r ih =>
   unfold stream at *
   rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
   simp only [tile,List.length_cons,List.length_append,ls,Indexed.os,List.length_replicate]
   omega
def journal (v : List (Update d)) :=
 (156+36*M d)*((d+1)*v.length) + 48*mass v + 12*(M d+2)
theorem memory (v : List (Update d)) (x : Term) :
 wt (cells (mem v) x) = wt x + journal v := by
 have b := memo (mem v) x
 rw [mem,tapeV,SizeH.cat,ExactDigit.exactStream,oa,List.length_append,len,
   docsLen,Indexed.os,List.length_replicate] at b
 unfold journal mass mem tapeV Indexed.os
 simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at b ⊢
 omega
theorem rawCount (r : Table d) (v : List (Update d)) :
 wt (Stride.raw r v) = 27 + 2*controller r + journal v := by
 rw [Stride.raw,Routes60.seed,plain]
 simp only [cells,wt,t,memory,Bank49.cap,s,Head45.d,w,o,f0,control]
 omega
def value (lab : Vault.Labels d) (r : Table d) (v : List (Update d)) :=
 2*(27+2*controller r+journal v+VaultCost.extra lab r)-1
theorem exact (lab : Vault.Labels d) (r : Table d) (v : List (Update d)) :
 nodes (Vault.compiled lab r v) = value lab r v := by
 rw [VaultCost.total,Stride.encode,value]
 have e := SizeH.total (Stride.raw r v)
 rw [rawCount] at e
 omega
#print axioms exact
open Grid GridMarks LogProof Pack
def countPlan (A : Plan n k k) (lab : Vault.Labels (N A + N A)) :=
 let r := Matrix.program (P A)
 let p := keys r
 let c := Matrix.view (P A) (VaultSquare.initial A) ∘ p
 value (lab ∘ p) (packRows p r) (direct c (distance c))
def count (T : Tape.TM n) (p : Fin n) (x : List Bool) :=
 let A := plan (finish T) (src p) (ReadoutH.frame x)
 countPlan A (labels A (marks (printer n)))
theorem square (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 nodes (VaultSquare.seed T p x) = count T p x := by
 unfold VaultSquare.seed Matrix.protectedSeed Vault.packedSeed count countPlan
 exact exact _ _ _
#print axioms square
end ExactTree
