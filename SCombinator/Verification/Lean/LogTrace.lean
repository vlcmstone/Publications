import LogGrammar
namespace LogProof
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

open ReadoutH (Deposits)
variable {E : Env} {x y z p q : Term} {l : Wd} {n i d : Nat} {s t₁ u : Tree} {w w' : List Bool}

def Dup (t : Tree) := ∃ f g r, Bare.args t [] = f::g::Tree.S::r
theorem noDup (f g a : Tree) (r : List Tree) (h : a ≠ Tree.S) :
 ¬ Dup (chain (.app (.app (.app .S f) g) a) r) := by
 simp [Dup,Contract.argsChain,Bare.args,h]
inductive Trace : Nat → Tree → Tree → Prop where
 | nil (s : Tree) : Trace 0 s s
 | step {n s t u} : (Bare.D s ≠ .yes ∧ ¬Dup s) → LeftmostH.L s = some t → Trace n t u → Trace (n+1) s u
theorem Trace.comp {m : Nat} (a : Trace n s t₁) (b : Trace m t₁ u) : Trace (n+m) s u := by
 induction a with
 | nil => simpa
 | step h e _ ih => rw [Nat.succ_add]; exact .step h e (ih b)

theorem sound (E : Env) {v w : St} (h : valid v) (e : Head45.run n v = some w) (r : List Tree) :
 valid w ∧ Trace n (showSt E v r) (showSt E w r) := by
 induction n generalizing v with
 | zero => simp [Head45.run] at e; subst v; exact ⟨h,.nil _⟩
 | succ n ih =>
   rcases v with ⟨z,l⟩
   obtain ⟨b,o,r1⟩ := h
   change z = S ∨ ∃ i, z = atom i at b
   rcases b with rfl|⟨j,rfl⟩
   · match l with
     | [] | [_] | [_,_] => simp [Head45.run] at e
     | f::g::x::xs =>
       simp only [List.forall_mem_cons] at o
       change ∀ t ∈ x::xs, t ≠ S at r1
       simp only [List.forall_mem_cons] at r1
       have t : tail (x::(g ⬝ x)::xs) := by
         simp only [tail,List.forall_mem_cons]
         exact ⟨⟨o.2.2.1,r1.1⟩,⟨.app o.2.1 o.2.2.1 r1.1,by simp⟩,fun i a => ⟨o.2.2.2 i a,r1.2 i a⟩⟩
       obtain ⟨a,j⟩ := ih (init o.1 _ t) e
       refine ⟨a,.step ?_ ?_ j⟩
       · constructor
         · have v : Bare.D (put E x) ≠ .s := fun h => nn E r1.1 ((Contract.leaf _).mp h)
           have d : Bare.D (.app (.app (.app .S (put E f)) (put E g)) (put E x)) = .dead := by
             simp only [Bare.D]
             cases Bare.D (put E f) <;> cases Bare.D (put E g) <;> cases eq : Bare.D (put E x) <;> first | rfl | exact (v eq).elim
           change Bare.D (chain (.app (.app (.app .S (put E f)) (put E g)) (put E x)) (xs.map (put E) ++ r)) ≠ .yes
           rw [OutputGuard.deadTail _ _ d]; simp
         · exact noDup _ _ _ (xs.map (put E) ++ r) (nn E r1.1)
       · rw [sp]
         exact LeftmostH.carry (.app (.app (.app .S (put E f)) (put E g)) (put E x))
           (.app (.app (put E f) (put E x)) (.app (put E g) (put E x)))
           (by simp [LeftmostH.ar]) rfl (xs.map (put E) ++ r)
   · simp [Head45.run] at e

theorem suffix (x : Term) (xs ys : Wd) :
 spine x (xs++ys) = ((spine x xs).1,(spine x xs).2++ys) := by
 induction x generalizing xs with
 | ap a b ih _ => exact ih (b::xs)
 | _ => rfl

theorem cut {ys : Wd} (v : valid (spine x ys)) :
 valid (spine x []) ∧ ∀ t ∈ ys, Ok t := by
 rw [show spine x ys = _ from suffix x [] ys] at v
 simp only [valid,List.forall_mem_append] at v
 refine ⟨⟨v.1,v.2.1.1,?_⟩,v.2.1.2⟩
 intro t h
 apply v.2.2 t
 rw [List.drop_append]
 exact List.mem_append_left _ h

theorem extend (E : Env) (ys : Wd) (ok : ∀ t ∈ ys, Ok t) {r : List Tree}
 (h : Deposits r w) : Deposits (ys.map (put E) ++ r) w := by
 induction ys with
 | nil => exact h
 | cons a ys ih => exact .ignore _ (notRecord _ _ (ok _ (by simp))) (ih (fun t k => ok t (by simp [k])))

def Pass (E : Env) (n : Nat) (x y : Term) (bits : List Bool) :=
 valid (spine x []) → ∀ {r w}, Deposits r w →
 ∃ r', valid (spine y []) ∧ Deposits r' (w++bits) ∧ Trace n (chain (put E x) r) (chain (put E y) r')

theorem chainAppend (a : Tree) (r s : List Tree) : chain a (r++s) = chain (chain a r) s := by
 simp [chain,List.foldl_append]
theorem plainPass (E : Env) (h : Pre n x y z) : Pass E n x (y ⬝ z) [] := by
 intro v r w b
 obtain ⟨l,e⟩ := h []
 have g : run n (spine x []) = some (spine (y ⬝ z) l) := e
 obtain ⟨u,j⟩ := sound E v g r
 obtain ⟨a,o⟩ := cut u
 refine ⟨_,a,by rw [List.append_nil]; exact extend E l o b,?_⟩
 rw [sp0,sp] at j
 exact j
theorem Pass.comp {m : Nat} (a : Pass E n x y w) (b : Pass E m y z w') :
 Pass E (n+m) x z (w++w') := by
 intro v r s h
 obtain ⟨t,g,k,l⟩ := a v h
 obtain ⟨u,i,j,f⟩ := b g k
 exact ⟨u,i,by rw [← List.append_assoc]; exact j,l.comp f⟩
end LogProof
