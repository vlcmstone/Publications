import LogController
namespace LogProof
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

open ReadoutH (Deposits)
variable {E : Env} {x y z p q : Term} {l : Wd} {n i d : Nat} {s t₁ u : Tree} {w w' : List Bool}

open Stride
open LeftmostH (iter)
theorem nextIter {a b : Tree} (e : LeftmostH.L a = some b) (i : Nat) :
 iter a (i+1) = iter b i := by
 induction i with
 | zero => exact e
 | succ i ih => rw [iter,ih]; rfl

theorem Trace.endAt (h : Trace n s u) : iter s n = some u := by
 induction h with
 | nil => rfl
 | step _ e _ ih => rw [nextIter e]; exact ih
theorem Trace.first (h : Trace n s u) (e : iter s i = some t₁) (b : Bare.D t₁ = .yes) :
 ∃ j, i = n+j ∧ iter u j = some t₁ := by
 induction h generalizing i with
 | nil => exact ⟨i,by omega,e⟩
 | step a g _ ih =>
   cases i with
   | zero =>
     simp [iter] at e; subst t₁; exact (a.1 b).elim
   | succ i =>
     rw [nextIter g] at e
     obtain ⟨j,f,k⟩ := ih e
     exact ⟨j,by omega,k⟩

def Answer (R : Tree → Nat → Option Tree) (a : Tree) (w : List Bool) :=
 ∃ i t, R a i = some t ∧ Bare.D t = .yes ∧ ReadoutH.out t = w
theorem transfer (a : Tree) (w : List Bool) : Answer Bare.orbit a w ↔ Answer iter a w := by
 unfold Answer
 simp only [← and_assoc,LeftmostH.transfer]

theorem closedAnswer {l : List Tree} (h : Trace n s (chain OutputGuard.J l))
 (b : Deposits l w) : Answer iter s w' ↔ w = w' := by
 obtain ⟨v,a,k⟩ := ReadoutH.decoded b
 constructor
 · rintro ⟨i,t,e,d,g⟩
   obtain ⟨j,_,f⟩ := h.first e d
   cases j with
   | zero => simp [iter] at f; subst t; exact v.symm.trans g
   | succ j =>
     obtain ⟨y,c,z⟩ := k j
     rw [c] at f; cases f; rw [z] at d; contradiction
 · intro h'; exact ⟨_,_,h.endAt,a,v.trans h'⟩

variable {vs : List (Update d)} {r : Table d} {s : Nat → Store d}
def First (P : Nat → Prop) (i : Nat) := P i ∧ ∀ j, j<i → ¬P j
theorem firstOf {P : Nat → Prop} (h : ∃ i, P i) : ∃ i, First P i := by
 obtain ⟨i,h⟩ := h
 induction i using Nat.strongRecOn with
 | ind i ih =>
   by_cases b : ∃ j, j<i ∧ P j
   · obtain ⟨j,g,k⟩ := b; exact ih j g k
   · exact ⟨i,h,fun j g k => b ⟨j,g,k⟩⟩

theorem exactTable (lab : Labels d) (g : Models (s 0) vs) (h : Legal r s) (w : List Bool) :
 Answer iter (compiled lab r vs) w ↔
 ∃ i, First (fun j => choose (s j) r = none) i ∧ history lab r s i = w := by
 constructor
 · intro a
   have b : ∃ i, choose (s i) r = none := by
     apply Classical.byContradiction
     intro no
     obtain ⟨i,y,e,b,_⟩ := a
     obtain ⟨x,n,_,bound,f,_⟩ := advance lab g h (i+1) (fun j _ t => no ⟨j,t⟩)
     obtain ⟨_,_,_,z⟩ := f (init (bootOK lab r vs) [] (by simp [tail])) .nil
     obtain ⟨j,c,_⟩ := z.first e b
     omega
   obtain ⟨i,f⟩ := firstOf b
   obtain ⟨_,_,k,z⟩ := deposit lab g h i f.2 f.1
   exact ⟨i,f,(closedAnswer z k).mp a⟩
 · rintro ⟨i,f,e⟩
   obtain ⟨_,_,k,z⟩ := deposit lab g h i f.2 f.1
   exact (closedAnswer z k).mpr e

open Stride.RM
variable {k : Nat} (P : Program n k) (lab : Labels (n+n))
def signal (a : Conf n k) : List Bool :=
 match P a.1 with
 | .halt => []
 | .inc _ _ => (lab (F a.1)).toList
 | .test j _ _ => if a.2 j=0 then (lab (Z a.1)).toList else (lab (F a.1)).toList

theorem emits (a : Conf n k) (l : List (Fin n)) (b : a.1 ∈ l) (g : P a.1 ≠ .halt) :
 pulse lab (RM.view P a) (l.flatMap (RM.row P)) = signal P lab a := by
 induction l with
 | nil => simp at b
 | cons j l ih =>
   rw [List.flatMap_cons]
   by_cases e : j = a.1
   · subst j
     unfold RM.row signal
     cases h : P a.1 with
     | halt => contradiction
     | inc => simp [pulse,fval,flag]
     | test i z t => simp [pulse,fval,zval P a _ _ _ _ h,flag]
   · have u := ih ((List.mem_cons.mp b).resolve_left (Ne.symm e))
     unfold RM.row
     cases h : P j with
     | halt => exact u
     | inc => simp [pulse,fval,flag,e]; exact u
     | test i z t => simp [pulse,fval,zval P a _ _ _ _ h,flag,e]; exact u

def emitted (a : Conf n k) : Nat → List Bool
 | 0 => []
 | i+1 => emitted a i ++ signal P lab (RM.run P a i)
def Graph (a : Conf n k) (w : List Bool) :=
 ∃ i, First (fun j => P (RM.run P a j).1 = .halt) i ∧ emitted P lab a i = w
def seedRM (a : Conf n k) := compiled lab (program P) (startLog (RM.view P a))

theorem historyEq (a : Conf n k) (i : Nat) (b : ∀ j, j<i → P (RM.run P a j).1 ≠ .halt) :
 history lab (program P) (fun j => RM.view P (RM.run P a j)) i = emitted P lab a i := by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [history,emitted,ih (fun j h => b j (by omega))]
   exact congrArg _ (emits P lab _ (List.finRange n) (by simp) (b i (by omega)))

theorem register (a : Conf n k) (w : List Bool) :
 Answer iter (seedRM P lab a) w ↔ Graph P lab a w := by
 unfold seedRM Graph
 refine (exactTable lab (ready _) (legal P a) w).trans ?_
 apply exists_congr
 intro i
 simp only [First,terminal]
 exact and_congr_right fun b => by rw [historyEq P lab a i b.2]
#print axioms register
end LogProof
