import Cone
namespace Reader
open Bare LogProof Pack Unified Stride LeftmostH Cone
set_option maxHeartbeats 3000000
variable {d n : Nat} {r : Table d} {c : Nat → Store d}
theorem atMost (lab : Labels d) (h : Legal r c) (i : Nat) (u : Tree)
 (e : orbit (packedSeed lab r (c 0)) i = some u) (yes : D u = .yes) :
 Single (packedSeed lab r (c 0)) u := by
 let p := keys r
 let s := packRows p r
 let v := c 0 ∘ p
 have b : Packed p r s := packed r
 have l : Legal s (fun i => c i ∘ p) := by
   intro i w e
   rcases lookup b (c i) with u|⟨x,y,u,z,f⟩
   · rw [u.2] at e; contradiction
   rw [z] at e; cases e
   exact preserves f (h i x u)
 have g := model v (distance v)
 have same : point v (distance v) = v := by
   funext i
   have := Pack.enough v i
   simp [point]; split <;> omega
 rw [same] at g

 have hit {j : Nat} {t : Tree} (a : orbit (packedSeed lab r (c 0)) j = some t) (b : D t = .yes) :
    ∀ k, k<j → ∀ y, orbit (packedSeed lab r (c 0)) k = some y → D y ≠ .yes := by
   have q : ∀ z, D z = .yes → Dup z := by
     intro z f
     obtain ⟨t,rfl⟩ := (Contract.yes z).mp f
     simp [Dup,Contract.argsChain,args]
   have m := UniqueSignal.firstAt (lab ∘ p) l g ((LeftmostH.transfer _ _ _).mp ⟨a,b⟩).1 (q _ b)
   exact fun k t y a₁ d₁ => m k t y ((LeftmostH.transfer _ _ _).mp ⟨a₁,d₁⟩).1 (q _ d₁)
 refine ⟨⟨_,e⟩,yes,?_⟩
 intro j y f d
 rcases Nat.lt_trichotomy i j with a|a|a
 · exact (hit f d i a u e yes).elim
 · subst j; rw [e] at f; cases f; rfl
 · exact (hit e yes j a y f d).elim

open Tape
theorem unified (T : TM n) (q : Fin n) (x y : List Bool)
 (h : Result T (Contract.input q (ReadoutH.frame x)) y) :
 ∃ u, ReadoutH.out u = y ∧
 ∀ b, (Free.Path (Unified.seed T q x) b ∧ D b = .yes ↔ Free.Rel (args u []) (args b [])) := by
 let w := ReadoutH.frame x
 let P := prog (Loader.extend (finish T) (src q) w)
 let lab := marks (extendPrint w (printer n))
 let v := boundary (Loader.blank (n+2) w)
 obtain ⟨i,u,e,d,a⟩ := (allOrders T q x y).1.mp h
 exact ⟨u,a,cone (atMost lab (RM.legal P v) i u e d)⟩
#print axioms unified
end Reader
