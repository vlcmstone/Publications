import Tape
namespace Contract
open Bare Bare.Tree
def input {n : Nat} (q : Fin n) (x : List Bool) : Tape.Cfg n :=
 ⟨q,x.headD false,[],x.tail⟩
def enc {n : Nat} (T : Tape.TM n) (q : Fin n) (x : List Bool) :=
 Tape.encode T (input q x)
def chain : Tree → List Tree → Tree := List.foldl app
def hit (x : Tree) := ∃ rest, x = chain (app (app (app S S) S) S) rest
theorem argsChain (t : Tree) (r s : List Tree) :
 args (chain t r) s = args t (r++s) := by
 induction r generalizing t with
 | nil => rfl
 | cons x r ih => exact ih (app t x)
theorem build (t : Tree) (r : List Tree) : chain S (args t r) = chain t r := by
 induction t generalizing r with
 | S => rfl
 | app f x ih _ => exact ih (x::r)
theorem leaf (t : Tree) : D t = .s ↔ t=S := by
 cases t with
 | S => simp [D]
 | app x y => rw [D]; cases D x <;> cases D y <;> simp [join]
theorem yes (x : Tree) : D x = .yes ↔ hit x := by
 have zero (t : Tree) (r : List Tree) (h : D t = .dead) : D (chain t r) = .dead := by
   induction r generalizing t with
   | nil => exact h
   | cons a r ih => exact ih (app t a) (by rw [D,h]; cases D a <;> rfl)
 have got (t : Tree) (r : List Tree) (h : D t = .yes) : D (chain t r) = .yes := by
   induction r generalizing t with
   | nil => exact h
   | cons a r ih => exact ih (app t a) (by rw [D,h]; cases D a <;> rfl)
 constructor
 · intro h
   have e : chain S (args x []) = x := build x []
   rw [← e] at h
   cases g : args x [] with
   | nil => rw [g] at h; contradiction
   | cons a r =>
     rw [g] at h
     have ha : a=S := by
       apply (leaf a).mp
       cases u : D a with
       | s => rfl
       | _ => have z := zero (app S a) r (by rw [D,u]; rfl); change D (chain S (a::r)) = .dead at z; rw [z] at h; contradiction
     subst a
     cases r with
     | nil => contradiction
     | cons b r =>
       have hb : b=S := by
         apply (leaf b).mp
         cases u : D b with
         | s => rfl
         | _ => have z := zero (app (app S S) b) r (by rw [D,u]; rfl); change D (chain S (S::b::r)) = .dead at z; rw [z] at h; contradiction
       subst b
       cases r with
       | nil => contradiction
       | cons c r =>
         have hc : c=S := by
           apply (leaf c).mp
           cases u : D c with
           | s => rfl
           | _ => have z := zero (app (app (app S S) S) c) r (by rw [D,u]; rfl); change D (chain S (S::S::c::r)) = .dead at z; rw [z] at h; contradiction
         subst c
         rw [g] at e
         exact ⟨r,e.symm⟩
 · rintro ⟨r,rfl⟩
   exact got _ _ rfl
theorem exactInput {n : Nat} (T : Tape.TM n) (q : Fin n) (x : List Bool) :
 Tape.stops T (input q x) ↔ ∃ k y, orbit (enc T q x) k = some y ∧ hit y := by
 simp only [enc, Tape.U4, yes]
#print axioms exactInput
end Contract
