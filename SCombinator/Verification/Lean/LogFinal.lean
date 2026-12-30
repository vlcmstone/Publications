import LogScan
namespace LogProof
open Tape Bare LeftmostH Stride
set_option maxHeartbeats 3000000
variable {n k : Nat} {s u : Tree} {l : List Tree} {w : List Bool}
def FirstDup (R : Tree → Nat → Option Tree) (a : Tree) (v : List Bool) :=
 ∃ i t, R a i = some t ∧ Dup t ∧ ReadoutH.out t = v ∧
   ∀ j, j<i → ∀ y, R a j = some y → ¬ Dup y

theorem Trace.before (h : Trace n s u) (j : Nat) (lt : j<n) (y : Tree)
 (e : iter s j = some y) : ¬ Dup y := by
 induction h generalizing j with
 | nil => omega
 | step a g _ ih =>
   cases j with
   | zero => simp [iter] at e; subst y; exact a.2
   | succ j => rw [nextIter g] at e; exact ih j (by omega) e
theorem dupTime (s : Tree) (i : Nat) (t : Tree) (d : Dup t) :
 orbit s i = some t ↔ iter s i = some t := by
 apply atTime
 obtain ⟨f,g,r,e⟩ := d
 have a := Contract.build t []
 rw [e] at a
 change Contract.chain Tree.S (f::g::Tree.S::r) = t at a
 rw [← a,width]; simp [ar]
theorem firstTransfer (s : Tree) (w : List Bool) : FirstDup orbit s w ↔ FirstDup iter s w := by
 constructor <;> rintro ⟨i,t,e,d,g,h⟩
 · exact ⟨i,t,(dupTime s i t d).mp e,d,g,fun j l y b a => h j l y ((dupTime s j y a).mpr b) a⟩
 · exact ⟨i,t,(dupTime s i t d).mpr e,d,g,fun j l y b a => h j l y ((dupTime s j y a).mp b) a⟩
theorem firstRead (h : Trace n s (Contract.chain OutputGuard.J l))
 (b : ReadoutH.Deposits l w) (v : List Bool) : FirstDup iter s v ↔ w = v := by
 have d : Dup (Contract.chain OutputGuard.J l) := by
   simp [Dup,Contract.argsChain,OutputGuard.J,OutputGuard.M,OutputGuard.F,OutputGuard.T,args]
 have a := (ReadoutH.decoded b).1
 constructor
 · rintro ⟨i,t,e,g,f,k⟩
   have r : i=n := by
     rcases Nat.lt_trichotomy i n with lt|eq|gt
     · exact (h.before _ lt t e g).elim
     · exact eq
     · exact (k n gt _ h.endAt d).elim
   subst i
   rw [h.endAt] at e; cases e; exact a.symm.trans f
 · intro e; exact ⟨_,_,h.endAt,d,a.trans e,h.before⟩

open Stride.RM
theorem simplified (P : Program n k) (lab : Labels (n+n)) (a : Conf n k) (v : List Bool) :
 FirstDup iter (seedRM P lab a) v ↔ Answer iter (seedRM P lab a) v := by
 unfold seedRM
 let r := program P
 let vs := startLog (RM.view P a)
 have h := legal P a
 have g := ready (RM.view P a)
 by_cases b : ∃ i, choose (RM.view P (RM.run P a i)) r = none
 · obtain ⟨i,f⟩ := firstOf b
   obtain ⟨_,_,u,z⟩ := deposit lab g h i f.2 f.1
   exact (firstRead z u v).trans (closedAnswer z u).symm
 · apply iff_of_false
   · rintro ⟨i,t,e,d,_⟩
     obtain ⟨_,_,_,bound,f,_⟩ := advance lab g h (i+1) (fun j _ t => b ⟨j,t⟩)
     obtain ⟨_,_,_,z⟩ := f (init (bootOK lab r vs) [] (by simp [tail])) .nil
     exact z.before i (by omega) t e d
   · intro k
     obtain ⟨i,u,_⟩ := (exactTable lab g h v).mp k
     exact b ⟨i,u.1⟩

def encode (T : TM n) (p : Fin n) (x : List Bool) :=
 seedTM (src p) (ReadoutH.frame x) (finish T) (printer n)
theorem functional (T : TM n) (p : Fin n) (x y : List Bool) :
 let a := encode T p x
 let R := Result T (Contract.input p (ReadoutH.frame x)) y
 (R ↔ Answer orbit a y) ∧ (R ↔ Answer iter a y) ∧
 (R ↔ FirstDup orbit a y) ∧ (R ↔ FirstDup iter a y) := by
 have b : Result T (Contract.input p (ReadoutH.frame x)) y ↔ Answer iter (encode T p x) y :=
   (scanned T _).symm.trans (transducer (src p) (ReadoutH.frame x))
 have d : Result T (Contract.input p (ReadoutH.frame x)) y ↔ FirstDup iter (encode T p x) y :=
   b.trans (simplified _ _ _ _).symm
 exact ⟨b.trans (LogProof.transfer _ _).symm,b,d.trans (firstTransfer _ _).symm,d⟩
#print axioms functional
#check functional
end LogProof