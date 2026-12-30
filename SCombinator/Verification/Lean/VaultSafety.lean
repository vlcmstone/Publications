import Vault
namespace Vault
open Bare Bare.Tree OutputGuard LeftmostH Free Tape LogProof
variable {n : Nat} {T : TM n} {q : Fin n} {x y : List Bool}
theorem uniqueResult {c : Cfg n} (f : Result T c x) (g : Result T c y) : x=y := by
 obtain ⟨i,u,v⟩ := f
 obtain ⟨j,h,k⟩ := g
 have b (c : Cfg n) (i j : Nat) (e : T (trace T c i).q (trace T c i).a = none) :
    trace T c (i+j) = trace T c i := by
   induction i generalizing c with
   | zero =>
     change T c.q c.a = none at e
     simp only [Nat.zero_add,trace]
     induction j with
     | zero => rfl
     | succ j ih => rw [trace,show Tape.next T c=c by simp [Tape.next,e]]; exact ih
   | succ i ih => rw [Nat.succ_add,trace,trace]; exact ih _ e
 have z : trace T c i = trace T c j := by rw [← b c i j u,Nat.add_comm,b c j i h]
 rw [← v,← k,z]
theorem robust (h : Result T (Contract.input q (ReadoutH.frame x)) y) :
 (∃ i t, orbit (Vault.seed T q x) i = some t ∧ D t = .yes ∧ Vault.read t = y) ∧
 (∀ t, Free.Path (Vault.seed T q x) t → D t = .yes → Vault.read t = y) :=
 ⟨(Vault.all T q x y).1.mp h,fun t p d => uniqueResult (every T q x t p d) h⟩
theorem transient {a : Tree} (v : D a = .yes) :
 ∃ b, H a = some b ∧ D b = .dead := by
 obtain ⟨l,rfl⟩ := (Contract.yes _).mp v
 refine ⟨Contract.chain (app T T) l,?_,deadTail _ _ rfl⟩
 rw [H,Contract.argsChain,List.append_nil]; rfl
theorem clear {a : Tree} (h : Lock.safe a) : ∃ t, Free.Path a t ∧ Free.good t := by
 induction a with
 | S => exact ⟨_,.nil _,trivial⟩
 | app a b ih jh =>
   obtain ⟨x,p,f⟩ := ih h.1
   obtain ⟨y,g,k⟩ := jh h.2.1
   by_cases e : y=S
   · have d := reflex g e
     rcases h.2.2.1 d with r|r
     · have z {a b : Tree} (p : Free.Path a b) (w : ar a < 2) : ar b < 2 := by
         induction p with
         | nil => exact w
         | more u _ i => apply i; rwa [deficient u (by omega)]
       exact ⟨_,p.pair g,f,k,fun _ => z p r⟩
     · subst a b
       exact ⟨_,.more (.here S S S) (.nil _),by simp [Free.good,ar]⟩
   exact ⟨_,p.pair g,f,k,fun u => (e u).elim⟩
theorem blocked {d} (lab : Vault.Labels d) (r : Stride.Table d) (vs : List (Stride.Update d)) :
 ∃ t, Miss (Vault.compiled lab r vs) t ∧ ∀ z, Free.Path t z → D z ≠ .yes := by
 have b := (fit (well lab r) (bootOK lab r vs)).1
 let v := put (assign lab r) (Head45.Term.ap
    (Head45.t (.ap .S (Vault.code lab r))) (Head45.t (Routes60.cells (Stride.mem vs) (Bank49.cap (Vault.code lab r) .S))))
 change Lock.safe (app (put (assign lab r) Head45.o) v) at b
 obtain ⟨t,p,h⟩ := clear b.2.1
 refine ⟨_,hidden (put (assign lab r) Head45.o) rfl p,fun z => Free.forever ?_⟩
 exact ⟨by simp [put,Head45.o,Head45.f0,Free.good,ar],h,fun e => by have f := reflex p e; simp [v,put] at f⟩
theorem avoid (T : TM n) (q : Fin n) (x : List Bool) :
 ∃ t, Miss (Vault.seed T q x) t ∧ ∀ z, Free.Path t z → D z ≠ .yes := by
 unfold Vault.seed Vault.packedSeed
 exact blocked _ _ _
#print axioms robust
#print axioms transient
#print axioms avoid
end Vault
