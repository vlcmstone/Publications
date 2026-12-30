import VaultController
namespace Vault
open Bare Bare.Tree OutputGuard Stride Free LeftmostH Contract
set_option maxHeartbeats 3000000
def read (t : Tree) := Lock.read ((args t []).drop 5)
def Answer (R : Tree → Nat → Option Tree) (a : Tree) (w : List Bool) :=
 ∃ i t, R a i = some t ∧ D t = .yes ∧ read t = w
def Any (a : Tree) (w : List Bool) := ∃ t, Path a t ∧ D t = .yes ∧ read t = w
theorem lift {a w} (h : Answer orbit a w) : Any a w := by
 obtain ⟨_,_,e,d,g⟩ := h
 exact ⟨_,path e,d,g⟩
theorem lo (a w) : Answer orbit a w ↔ Answer iter a w := by
 unfold Answer
 simp only [← and_assoc,LeftmostH.transfer]
variable {d n : Nat} {s : Nat → Store d} {r : Table d} {vs : List (Update d)}
 {a b : Tree} {l : List Tree} {w : List Bool}
theorem tailRead (h : Lock.Notes l w) (g : Rel (args (chain J l) []) (args b [])) :
 read b = w := by
 rw [argsChain,List.append_nil] at g
 change Rel (S::S::S::F::F::l) _ at g
 unfold read
 generalize args b [] = u at *
 cases g with | cons _ g =>
  cases g with | cons _ g =>
   cases g with | cons _ g =>
    cases g with | cons _ g =>
     cases g with | cons _ g => exact Lock.stable h g
theorem soundFree (h : LogProof.Trace n a (chain J l)) (u : Lock.Notes l w)
 (p : Path a b) (d : D b = .yes) : read b = w := by
 obtain ⟨i,y,e,g⟩ := Cone.factorAll p
 have f := (LeftmostH.transfer _ _ _).mp ⟨e,reflects g d⟩
 obtain ⟨j,_,z⟩ := h.first f.1 f.2
 cases j with
 | zero => simp [iter] at z; subst y; exact tailRead u g
 | succ j =>
   obtain ⟨_,a,c⟩ := (unique l).2 j
   rw [a] at z; cases z; rw [c] at f; cases f.2
theorem live (h : LogProof.Trace n a (chain J l)) (u : Lock.Notes l w) :
 Answer orbit a w := by
 have b := (LeftmostH.transfer _ _ _).mpr ⟨h.endAt,(unique l).1⟩
 exact ⟨_,_,b.1,b.2,tailRead u (b:=chain J l) (Free.same _)⟩
theorem pulseEq (lab : Labels d) (v : Store d) (r : Table d) :
 pulse lab v r = LogProof.pulse lab v r := by
 induction r with
 | nil => rfl
 | cons a r ih => cases a; simp [pulse,LogProof.pulse,ih]
theorem hist (lab : Labels d) (r : Table d) (s : Nat → Store d) (i : Nat) :
 history lab r s i = LogProof.history lab r s i := by
 induction i with
 | zero => rfl
 | succ i ih => rw [history,LogProof.history,ih,pulseEq]
theorem exactTable (lab : Labels d) (g : Models (s 0) vs) (h : Legal r s) (w : List Bool) :
 let a := compiled lab r vs
 let R := LogProof.Answer iter (LogProof.compiled lab r vs) w
 (R → Answer orbit a w) ∧ (Any a w → R) := by
 dsimp only
 rw [LogProof.exactTable lab g h]
 constructor
 · rintro ⟨i,f,e⟩
   obtain ⟨_,_,k,z⟩ := deposit lab g h i f.2 f.1
   rw [← e,← hist]
   exact live z k
 · rintro ⟨b,p,v,q⟩
   have e : ∃ i, choose (s i) r = none := by
     apply Classical.byContradiction
     intro no
     obtain ⟨i,y,o,t⟩ := Cone.factorAll p
     have a := (LeftmostH.transfer _ _ _).mp ⟨o,reflects t v⟩
     obtain ⟨_,_,_,bound,f,_⟩ := advance lab g h (i+1) (fun j _ t => no ⟨j,t⟩)
     obtain ⟨_,_,_,z⟩ := f (well lab r) (init (bootOK lab r vs) [] (by simp [tail])) .nil
     obtain ⟨j,c,_⟩ := z.first a.1 a.2
     omega
   obtain ⟨i,f⟩ := LogProof.firstOf e
   obtain ⟨_,_,k,z⟩ := deposit lab g h i f.2 f.1
   exact ⟨i,f,by rw [← hist]; exact (soundFree z k p v).symm.trans q⟩
#print axioms exactTable
end Vault
