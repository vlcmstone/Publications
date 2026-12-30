import BeaconStay
namespace Beacon
open Bare Bare.Tree OutputGuard LeftmostH Free Contract Stride
set_option maxHeartbeats 3200000
variable {d n : Nat} {s : Nat → Store d} {r : Table d} {vs : List (Update d)}
 {a b : Tree} {l : List Tree} {w : List Bool}
def Goal (a : Tree) (w : List Bool) := ∃ i l, Notes l w ∧ Trace i a (chain J (flag::l))
def Cert (a : Tree) (R : List Bool → Prop) :=
 (∀ w, R w → Goal a w) ∧ (∀ b, Path a b → On b → ∃ w, R w ∧ Goal a w)
theorem Cert.change {P Q : List Bool → Prop} (h : Cert a P) (e : ∀ w, Q w ↔ P w) : Cert a Q := by
 refine ⟨fun w g => h.1 w ((e w).mp g),fun t p v => ?_⟩
 obtain ⟨w,z,k⟩ := h.2 t p v
 exact ⟨w,(e w).mpr z,k⟩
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

theorem table (lab : Labels d) (g : Models (s 0) vs) (h : Legal r s) :
 Cert (compiled lab r vs) (LogProof.Answer iter (LogProof.compiled lab r vs)) := by
 constructor
 · intro w z
   obtain ⟨i,f,e⟩ := (LogProof.exactTable lab g h w).mp z
   rw [← e,← hist]
   exact deposit lab g h i f.2 f.1
 · intro b p v
   have e : ∃ i, choose (s i) r = none := by
     apply Classical.byContradiction
     intro no
     obtain ⟨i,y,o,t⟩ := Cone.factorAll p
     have a : On y := (transport t 2).mpr v
     obtain ⟨_,_,_,bound,f,_⟩ := advance lab g h (i+1) (fun j _ t => no ⟨j,t⟩)
     obtain ⟨_,_,_,z⟩ := f (well lab r) (init (bootOK lab r vs) [] (by simp [tail])) .nil
     exact z.before bound ((pull _ _ a).mp o) a
   obtain ⟨i,f⟩ := LogProof.firstOf e
   exact ⟨_,(LogProof.exactTable lab g h _).mpr ⟨i,f,(hist lab r s i).symm⟩,deposit lab g h i f.2 f.1⟩
open Pack
def packedSeed (lab : Labels d) (r : Table d) (c : Store d) :=
 let p := keys r
 compiled (lab ∘ p) (packRows p r) (direct (c ∘ p) (distance (c ∘ p)))


theorem packedCert (lab : Labels d) (h : Legal r s) :
 Cert (packedSeed lab r (s 0)) (LogProof.Answer iter (Unified.packedSeed lab r (s 0))) := by
 let p := keys r
 let rows := packRows p r
 let c := s 0 ∘ p
 have b : Packed p r rows := packed r
 have l : Legal rows (fun i => s i ∘ p) := by
   intro i w e
   rcases lookup b (s i) with u|⟨x,y,u,v,f⟩
   · rw [u.2] at e; contradiction
   rw [v] at e; cases e
   exact preserves f (h i x u)
 have g := model c (distance c)
 have same : point c (distance c) = c := by
   funext i
   have := Pack.enough c i
   simp [point]; split <;> omega
 rw [same] at g


 exact table (lab ∘ p) g l
open Grid GridMarks LogProof
def seed (T : Tape.TM n) (q : Fin n) (x : List Bool) :=
 let A := plan (finish T) (src q) (ReadoutH.frame x)
 packedSeed (labels A (marks (printer n))) (Matrix.program (P A)) (Matrix.view (P A) (VaultSquare.initial A))
open Matrix Stride.RM in
theorem matrix {k} (P : Matrix.Program n k) (lab : Labels (n+n)) (a : Matrix.Conf n k) :
 Cert (packedSeed lab (Matrix.program P) (Matrix.view P a)) (Matrix.Graph P lab a) := by
 apply (packedCert lab (Matrix.legal P a)).change
 intro w
 have b : Matrix.Graph P lab a w ↔ LogProof.Answer LeftmostH.iter (LogProof.compiled lab (Matrix.program P) (RM.startLog (Matrix.view P a))) w := by
   symm
   unfold Matrix.Graph
   refine (LogProof.exactTable lab (RM.ready _) (Matrix.legal P a) w).trans ?_
   apply exists_congr
   intro i
   simp only [First,Matrix.terminal]
   exact and_congr_right fun v => by rw [Matrix.historyEq P lab a i v.2]
 exact b.trans (Unified.correct lab (Matrix.legal P a) w).1

theorem certified (T : Tape.TM n) (q : Fin n) (x : List Bool) :
 Cert (seed T q x) (Result T (Contract.input q (ReadoutH.frame x))) := by
 let w := ReadoutH.frame x
 let A := plan (finish T) (src q) w
 apply (matrix (P A) (labels A (marks (printer n))) (VaultSquare.initial A)).change
 intro y
 exact (scanned T (Contract.input q w) (w:=y)).symm.trans
   (VaultSquare.base (finish T) (src q) w y (printer n)).symm
#print axioms certified
end Beacon
