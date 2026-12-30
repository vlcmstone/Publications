import VaultExact
namespace Vault
open Bare Stride Stride.RM Pack LeftmostH
set_option maxHeartbeats 3000000
variable {d n : Nat} {r : Table d} {a : Nat → Store d}
def packedSeed (lab : Labels d) (r : Table d) (c : Store d) :=
 let p := keys r
 compiled (lab ∘ p) (packRows p r) (direct (c ∘ p) (distance (c ∘ p)))

theorem relate (lab : Labels d) (h : Legal r a) (w : List Bool) :
 let u := packedSeed lab r (a 0)
 let R := LogProof.Answer iter (Unified.packedSeed lab r (a 0)) w
 (R → Answer orbit u w) ∧ (Any u w → R) := by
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

 exact exactTable (lab ∘ p) g l w
open Tape LogProof
def seed (T : TM n) (q : Fin n) (x : List Bool) :=
 let w := ReadoutH.frame x
 let P := prog (Loader.extend (finish T) (src q) w)
 let lab := marks (extendPrint w (printer n))
 let v := boundary (Loader.blank (n+2) w)
 Vault.packedSeed lab (program P) (RM.view P v)

theorem all (T : TM n) (q : Fin n) (x y : List Bool) :
 let t := Vault.seed T q x
 let R := Result T (Contract.input q (ReadoutH.frame x)) y
 (R ↔ Vault.Answer orbit t y) ∧ (R ↔ Vault.Answer iter t y) ∧
 (R ↔ Vault.Any t y) := by
 let w := ReadoutH.frame x
 let P := prog (Loader.extend (finish T) (src q) w)
 let lab := marks (extendPrint w (printer n))
 let v := boundary (Loader.blank (n+2) w)
 obtain ⟨f,g⟩ := relate lab (legal P v) y
 have b := (Unified.allOrders T q x y).2.1
 have a : Result T (Contract.input q w) y ↔ Vault.Answer orbit (Vault.seed T q x) y :=
   ⟨fun h => f (b.mp h),fun h => b.mpr (g (lift h))⟩
 exact ⟨a,a.trans (lo _ _),fun h => lift (a.mp h),fun h => b.mpr (g h)⟩
theorem every (T : TM n) (q : Fin n) (x : List Bool) (t : Tree)
 (h : Free.Path (Vault.seed T q x) t) (v : D t = .yes) :
 Result T (Contract.input q (ReadoutH.frame x)) (Vault.read t) :=
 (all T q x _).2.2.mpr ⟨t,h,v,rfl⟩
#print axioms all
#print axioms every
#check all
end Vault
