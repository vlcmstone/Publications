import Small
namespace Unified
open Stride Stride.RM LogProof Pack Bare LeftmostH
set_option maxHeartbeats 3000000
variable {d m n k : Nat} {p : Fin m → Fin d} {r : Table d} {s : Table m}
 {a : Nat → Store d} {vs : List (Update d)}
theorem pulseEq (h : Packed p r s) (c : Store d) (lab : Labels d) :
 pulse (lab ∘ p) (c ∘ p) s = pulse lab c r := by
 induction h with
 | nil => rfl
 | row i e _ ih => simp only [pulse,Function.comp_apply,ih]
theorem historyEq (h : Packed p r s) (lab : Labels d) (i : Nat) :
 history (lab ∘ p) s (fun j => a j ∘ p) i = history lab r a i := by
 induction i with
 | zero => rfl
 | succ i ih => rw [history,history,ih,pulseEq h]
theorem event (h : Legal r a) (g : Models (a 0) vs) (lab : Labels d) (v : List Bool) :
 FirstDup iter (compiled lab r vs) v ↔ Answer iter (compiled lab r vs) v := by
 by_cases b : ∃ i, choose (a i) r = none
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

def packedSeed (lab : Labels d) (r : Table d) (c : Store d) :=
 let p := keys r
 compiled (lab ∘ p) (packRows p r) (direct (c ∘ p) (distance (c ∘ p)))
theorem correct (lab : Labels d) (h : Legal r a) (w : List Bool) :
 let t := packedSeed lab r (a 0)
 let u := compiled lab r (startLog (a 0))
 (Answer iter u w ↔ Answer iter t w) ∧ (FirstDup iter t w ↔ Answer iter t w) := by
 let p := keys r
 let s := packRows p r
 let c := a 0 ∘ p
 have b : Packed p r s := packed r
 have l : Legal s (fun i => a i ∘ p) := by
   intro i w e
   rcases lookup b (a i) with u|⟨x,y,u,v,f⟩
   · rw [u.2] at e; contradiction
   rw [v] at e; cases e
   exact preserves f (h i x u)
 have g := model c (distance c)
 have same : point c (distance c) = c := by
   funext i
   have := Pack.enough c i
   simp [point]; split <;> omega
 rw [same] at g
 refine ⟨?_,event l g _ _⟩
 dsimp only [packedSeed]
 rw [exactTable lab (ready _) h,exactTable _ g l]
 apply exists_congr
 intro i
 have e (j) : choose (a j ∘ p) s = none ↔ choose (a j) r = none := by
   rcases lookup b (a j) with u|⟨x,y,u,v,_⟩
   · simp [u.1,u.2]
   · simp [u,v]
 rw [historyEq (a:=a) b lab i]
 simp only [First,e]
open Tape
def seed (T : TM n) (q : Fin n) (x : List Bool) :=
 let w := ReadoutH.frame x
 let P := prog (Loader.extend (finish T) (src q) w)
 let lab := marks (extendPrint w (printer n))
 let v := boundary (Loader.blank (n+2) w)
 packedSeed lab (program P) (RM.view P v)
theorem allOrders (T : TM n) (q : Fin n) (x y : List Bool) :
 let t := seed T q x
 let R := Result T (Contract.input q (ReadoutH.frame x)) y
 (R ↔ Answer orbit t y) ∧ (R ↔ Answer iter t y) ∧
 (R ↔ FirstDup orbit t y) ∧ (R ↔ FirstDup iter t y) := by
 let w := ReadoutH.frame x
 let P := prog (Loader.extend (finish T) (src q) w)
 let lab := marks (extendPrint w (printer n))
 let v := boundary (Loader.blank (n+2) w)
 obtain ⟨e,f⟩ := correct lab (legal P v) y
 have z := (functional T q x y).2.1.trans e
 have d := z.trans f.symm
 exact ⟨z.trans (LogProof.transfer _ _).symm,z,d.trans (firstTransfer _ _).symm,d⟩
theorem freeDomain (T : TM n) (q : Fin n) (x : List Bool) :
 stops T (Contract.input q (ReadoutH.frame x)) ↔ ∃ z, Free.Path (seed T q x) z ∧ D z = .yes := by
 rw [Free.arbitrary]
 constructor
 · rintro ⟨i,e⟩
   obtain ⟨j,b,f,g,_⟩ := (allOrders T q x _).1.mp ⟨i,e,rfl⟩
   exact ⟨j,b,f,g⟩
 · rintro ⟨i,b,e,f⟩
   obtain ⟨j,h,_⟩ := (allOrders T q x _).1.mpr ⟨i,b,e,f,rfl⟩
   exact ⟨j,h⟩
#print axioms freeDomain
end Unified