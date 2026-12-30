import BeaconBase
namespace Beacon
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def flag := Lock.tag false
def On (a : Tree) := flag ∈ (Bare.args a []).drop 2
def Notes (r : List Tree) (v : List Bool) := Lock.Notes r v ∧ flag ∉ r
theorem Notes.nil : Notes [] [] := ⟨.nil,by simp⟩
theorem Notes.admin {r v} (a : Tree) (f : Lock.Fit a) (h : Notes r v) : Notes (a::r) v :=
 ⟨Durable.idle f h.1,by simp [Ne.symm (f.2.2.2 false),flag,show Lock.tag false ∉ r from h.2]⟩
theorem Notes.live {r v} (b y k z) (h : Notes r v) :
 Notes (Lock.note b (ReadoutH.hit y k z)::r) (v++[b]) :=
 ⟨.live b y k z h.1,fun e => (List.mem_cons.mp e).elim (by simp [flag,Lock.note,Lock.tag]) h.2⟩
theorem Notes.skip {r v} (b y z) (h : Notes r v) :
 Notes (Lock.note b (ReadoutH.miss y z)::r) v :=
 ⟨.skip b y z h.1,fun e => (List.mem_cons.mp e).elim (by simp [flag,Lock.note,Lock.tag]) h.2⟩
inductive Trace : Nat → Tree → Tree → Prop where
 | nil (s : Tree) : Trace 0 s s
 | step {n s t u} : (Bare.D s ≠ .yes ∧ ¬LogProof.Dup s ∧ ¬On s) → LeftmostH.L s = some t →
      Trace n t u → Trace (n+1) s u
theorem Trace.comp {n m s t u} (a : Trace n s t) (b : Trace m t u) : Trace (n+m) s u := by
 induction a with
 | nil => simpa
 | step h e _ ih => rw [Nat.succ_add]; exact .step h e (ih b)
theorem Trace.base {n s t} (h : Trace n s t) : LogProof.Trace n s t := by
 induction h with
 | nil => exact .nil _
 | step k e _ ih => exact .step ⟨k.1,k.2.1⟩ e ih
open LogProof (Dup noDup)
variable {E : Env} {x y z p q : Term} {l : Wd} {n i d : Nat} {s t₁ u : Tree} {w w' : List Bool}

theorem sound (E : Env) {v w : St} (h : valid v) (e : Head45.run n v = some w) (r : List Tree) (we : Well E) (fr : flag ∉ r) :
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
       · refine ⟨?_,?_,?_⟩
         · have v : Bare.D (put E x) ≠ .s := fun h => nn E r1.1 ((Contract.leaf _).mp h)
           have d : Bare.D (.app (.app (.app .S (put E f)) (put E g)) (put E x)) = .dead := by
             simp only [Bare.D]
             cases Bare.D (put E f) <;> cases Bare.D (put E g) <;> cases eq : Bare.D (put E x) <;> first | rfl | exact (v eq).elim
           change Bare.D (chain (.app (.app (.app .S (put E f)) (put E g)) (put E x)) (xs.map (put E) ++ r)) ≠ .yes
           rw [OutputGuard.deadTail _ _ d]; simp
         · exact noDup _ _ _ (xs.map (put E) ++ r) (nn E r1.1)
         · change ¬On (chain .S ((f::g::x::xs).map (put E) ++ r))
           simp only [On,Contract.argsChain,List.append_nil,Bare.args,List.map_cons,List.cons_append,List.drop_succ_cons,List.drop_zero]
           intro k
           change flag ∈ (x::xs).map (put E) ++ r at k
           rcases List.mem_append.mp k with k|k
           · obtain ⟨y,d,h⟩ := List.mem_map.mp k
             exact (fit we ((List.forall_mem_cons.mpr o.2.2) y d)).2.2.2 false h
           · exact fr k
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

theorem extend (E : Env) (we : Well E) (ys : Wd) (ok : ∀ t ∈ ys, Ok t) {r : List Tree}
 (h : Notes r w) : Notes (ys.map (put E) ++ r) w := by
 induction ys with
 | nil => exact h
 | cons a ys ih => exact .admin _ (fit we (ok _ (by simp))) (ih (fun t k => ok t (by simp [k])))

def Pass (E : Env) (n : Nat) (x y : Term) (bits : List Bool) :=
 Well E → valid (spine x []) → ∀ {r w}, Notes r w →
 ∃ r', valid (spine y []) ∧ Notes r' (w++bits) ∧ Trace n (chain (put E x) r) (chain (put E y) r')

theorem chainAppend (a : Tree) (r s : List Tree) : chain a (r++s) = chain (chain a r) s := by
 simp [chain,List.foldl_append]
theorem plainPass (E : Env) (h : Pre n x y z) : Pass E n x (y ⬝ z) [] := by
 intro we v r w b
 obtain ⟨l,e⟩ := h []
 have g : run n (spine x []) = some (spine (y ⬝ z) l) := e
 obtain ⟨u,j⟩ := sound E v g r we b.2
 obtain ⟨a,o⟩ := cut u
 refine ⟨_,a,by rw [List.append_nil]; exact extend E we l o b,?_⟩
 rw [sp0,sp] at j
 exact j
theorem Pass.comp {m : Nat} (a : Pass E n x y w) (b : Pass E m y z w') :
 Pass E (n+m) x z (w++w') := by
 intro we v r s h
 obtain ⟨t,g,k,l⟩ := a we v h
 obtain ⟨u,i,j,f⟩ := b we g k
 exact ⟨u,i,by rw [← List.append_assoc]; exact j,l.comp f⟩
end Beacon
