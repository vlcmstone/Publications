import Once
namespace Interfaces
open Bare Bare.Tree LogProof SizeH OutputGuard
def stream : Tree → List Bool
 | S => []
 | app f x => (Lock.check x).toList ++ stream f
theorem acc (t : Tree) (r : List Tree) :
 Lock.read (args t r) = Lock.read r ++ stream t := by
 induction t generalizing r with
 | S => simp [args,stream]
 | app f x ih _ =>
   rw [args,ih]
   cases h : Lock.check x <;> simp [Lock.read,h,stream,List.append_assoc]
theorem exactRead (t : Tree) : Durable.read t = stream t := by
 unfold Durable.read
 rw [acc]
 simp [Lock.read]
theorem pos (t : Tree) : 1 ≤ nodes t := by cases t <;> simp [nodes]
theorem payload {x : Tree} {b : Bool} (h : Lock.check x = some b) : 21 ≤ nodes x := by
 unfold Lock.check at h
 split at h
 · rename_i k a c d e
   have := pos a
   have := pos c
   have := pos d
   have := pos e
   split at h
   · subst k; simp [nodes,Lock.tag,Lock.key,Lock.core]; omega
   · split at h
     · subst k; simp [nodes,Lock.tag,Lock.key,Lock.core,T]; omega
     · contradiction
 · contradiction
def depth : Tree → Nat
 | S => 0
 | app f _ => depth f + 1
theorem bound (t : Tree) :
 22*(stream t).length + 1 ≤ nodes t ∧ (stream t).length ≤ depth t ∧
 2*depth t + 1 ≤ nodes t := by
 induction t with
 | S => simp [stream,nodes,depth]
 | app f x ih _ =>
   have := pos x
   cases h : Lock.check x with
   | none => simp [stream,h,nodes,depth]; omega
   | some b => have := payload h; simp [stream,h,nodes,depth]; omega
def leaf : Tree → Bool | S => true | _ => false
def third : Tree → Bool → Bool → Bool → Bool
 | S,_,_,c => c
 | app f x,a,b,_ => third f (leaf x) a b
def bit (r : List Tree) (i : Nat) := (r[i]?.map leaf).getD false
theorem window (t : Tree) (r : List Tree) :
 third t (bit r 0) (bit r 1) (bit r 2) = bit (args t r) 2 := by
 induction t generalizing r with
 | S => rfl
 | app f x ih _ => exact ih (x::r)
def fast (t : Tree) := third t false false false
theorem event (t : Tree) : fast t = true ↔ Dup t := by
 change third t (bit [] 0) (bit [] 1) (bit [] 2) = true ↔ _
 rw [window]
 unfold Dup
 generalize args t [] = l
 match l with
 | [] | [_] | [_,_] | _::_::S::_ | _::_::app _ _::_ => simp [bit,leaf]
#print axioms event
#print axioms bound
#print axioms exactRead
def scan : Tree → Nat
 | S => 1
 | app f _ => scan f + 36
def visits : Tree → Nat
 | S => 1
 | app f x => visits f + visits x + 1
theorem costs (t : Tree) :
 visits t = nodes t ∧ scan t = 1+36*depth t ∧ scan t ≤ 18*nodes t ∧
 22*(Durable.read t).length + 1 ≤ nodes t := by
 rw [exactRead]
 have b := bound t
 induction t with
 | S => simp [visits,scan,nodes,depth,stream]
 | app f x ih j =>
   specialize ih (bound f)
   specialize j (bound x)
   simp only [visits,scan,nodes,depth] at *
   omega
end Interfaces
