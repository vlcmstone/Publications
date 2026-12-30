import VaultSquare
namespace VaultCost
open Stride Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Vault SizeH
set_option maxHeartbeats 3000000
variable {d n k : Nat} {E : Env} {r : Table d}
def cost : Option Bool → Nat
 | none => 0
 | some false => 14
 | some true => 18
def extra (lab : Labels d) : Table d → Nat
 | [] => 12
 | (j,_)::l => cost (lab j) + extra lab l
abbrev count (E : Env) (x : Term) := nodes (put E x)
abbrev base (x : Term) := nodes (Bare.strip (Seal145.close x))
theorem same (E : Env) (x : Term) (h : Closed x) : count E x = base x := by
 have b : Seal145.close x = x := by
   induction x with
   | S => rfl
   | atom => cases h
   | ap a b i j => rw [Seal145.close,i h.1,j h.2]
 rw [count,base,b,ground _ _ h]
theorem memo (vs : List (Update d)) : Rank.Clean (mem vs) := by
 rw [mem,tapeV,Rank.clCat]
 refine ⟨?_,Rank.clOs _⟩
 generalize docs vs = l
 induction l with
 | nil => exact Rank.clNil
 | cons a l ih =>
   have b : Closed (give a.val) := Rank.cleanOp A (Rank.clOs _)
   have e : Closed (Pn (M d) a) := Rank.cleanOp B (by simp [mid,X,U,b])
   rw [stream,List.flatMap_cons,Rank.clCat]
   exact ⟨by simp [tile,e],ih⟩

theorem cards (lab : Labels d) (g : Agrees lab E r) :
 count E (Vault.code lab r) = base (ctrl r) + extra lab r := by
 induction r with
 | nil => rfl
 | cons a r ih =>
   obtain ⟨j,w⟩ := a
   have x : count E (token r.length w (lab j)) = base (ink w) + cost (lab j) := by
     have b := same E (ink w) (inkGround _)
     have t := topFit lab g
     cases e : lab j with
     | none => exact b
     | some v =>
       have h := t v e
       rw [count,ground _ _ (inkGround _)] at b
       rw [← b]
       cases v <;> simp only [count,Vault.token,Vault.put,h,Vault.wrap,cost,nodes,Lock.tag,Lock.key,Lock.core,OutputGuard.T] <;> simp [nodes] <;> omega
   have q := same E (query j) (Rank.cleanOp B (by simp [pad]))
   have a := ih (smaller lab g)
   simp only [Vault.code,ctrl,line,codedLine,Rewind144.frame,pack,install,rows,Head45.w,t,T,
     count,base,Vault.put,Seal145.close,Bare.strip,nodes,extra] at x q a ⊢
   omega
theorem cellsCount (E : Env) (x y : Term) (i : Nat) (e : count E x = base y + i)
 (w : Wd) (h : Rank.Clean w) :
 count E (cells w x) = base (cells w y) + i := by
 induction w with
 | nil => exact e
 | cons a l ih =>
   have b := same E a (h _ (by simp))
   have f := ih (fun u g => h u (by simp [g]))
   simp only [cells,cell,delta,t,count,base,Vault.put,Seal145.close,Bare.strip,nodes] at b f ⊢
   omega
theorem total (lab : Labels d) (r : Table d) (vs : List (Update d)) :
 nodes (compiled lab r vs) = nodes (Bare.strip (Stride.encode r vs)) + 2*extra lab r := by
 let E := assign lab r
 let x := Vault.code lab r
 let y := ctrl r
 have f : count E x = base y + extra lab r := cards lab (fun _ _ => rfl)
 have g : count E (cap x S) = base (cap y S) + extra lab r := by
   simp only [cap,s,t,Head45.d,Head45.w,count,base,Vault.put,Seal145.close,Bare.strip,nodes] at f ⊢
   omega
 have h := cellsCount E _ _ _ g _ (memo vs)
 change count E (Routes60.seed x (cap x S) [] (mem vs)) =
   base (Routes60.seed y (cap y S) [] (mem vs)) + _
 simp only [Routes60.seed,plain,t,o,f0,cells,count,base,Vault.put,Seal145.close,Bare.strip,nodes] at f h ⊢
 omega
theorem limit (lab : Labels d) (r : Table d) :
 extra lab r ≤ 12+18*r.length := by
 induction r with
 | nil => exact Nat.le_refl _
 | cons a r ih =>
   cases a with | mk j w =>
     rw [extra,List.length_cons,Nat.mul_succ]
     have h : cost (lab j) ≤ 18 := by
       cases lab j with
       | none => decide
       | some b => cases b <;> decide
     omega
theorem packed (P : Matrix.Program n k) (lab : Labels (n+n)) (a : Matrix.Conf n k) :
 nodes (Matrix.seed P a) ≤ nodes (Matrix.protectedSeed P lab a) ∧
 nodes (Matrix.protectedSeed P lab a) ≤ nodes (Matrix.seed P a) + 24 + 36*(Matrix.program P).length := by
 unfold Matrix.protectedSeed Vault.packedSeed Matrix.seed Pack.seed
 dsimp only
 rw [total]
 have h := limit (lab ∘ Pack.keys (Matrix.program P))
   (Pack.packRows (Pack.keys (Matrix.program P)) (Matrix.program P))
 simp only [Pack.packRows,List.length_zipWith,List.length_finRange,Nat.min_self] at h
 unfold Pack.packRows
 omega
#print axioms packed
end VaultCost
