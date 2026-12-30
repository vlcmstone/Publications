import BareEvent
namespace Once
open Bare Bare.Tree OutputGuard Free Contract Stride LogProof SizeH
variable {n d : Nat} {s : Nat → Store d} {r : Table d} {vs : List (Update d)}
 {a b : Tree}
theorem stamp (lab : Vault.Labels d) (g : Models (s 0) vs) (h : Legal r s)
 (p : Path (Vault.compiled lab r vs) b) (v : Dup b) : ∃ l, Rel (args (chain J l) []) (args b []) := by
 obtain ⟨i,y,o,t⟩ := Cone.factorAll p
 have a := BareEvent.mirror t v
 have z := (dupTime _ _ _ a).mp o
 by_cases e : ∃ j, choose (s j) r = none
 · obtain ⟨j,f⟩ := firstOf e
   obtain ⟨m,l,_,q⟩ := Vault.deposit lab g h j f.2 f.1
   have u := UniqueSignal.only q z a
   subst i
   rw [q.endAt] at z; cases z
   exact ⟨l,t⟩
 · obtain ⟨_,_,_,bound,f,_⟩ := Vault.advance lab g h (i+1) (fun j _ t => e ⟨j,t⟩)
   obtain ⟨_,_,_,tr⟩ := f (Vault.well lab r) (Vault.init (Vault.bootOK lab r vs) [] (by simp [Vault.tail])) .nil
   exact (tr.before i bound y z a).elim

open Pack
theorem packedStamp (lab : Vault.Labels d) (h : Legal r s)
 (b : Tree) (p₁ : Path (Vault.packedSeed lab r (s 0)) b) (v : Dup b) :
 ∃ l, Rel (args (chain J l) []) (args b []) := by
 let p := keys r
 let table := packRows p r
 let c := s 0 ∘ p
 have b : Packed p r table := packed r
 have l : Legal table (fun i => s i ∘ p) := by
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



 exact stamp (lab ∘ p) g l p₁ v
open GridMarks Grid
theorem shape (T : Tape.TM n) (p : Fin n) (x : List Bool) (a : Tree)
 (e : Path (VaultSquare.seed T p x) a) (v : Dup a) : ∃ l, Rel (args (chain J l) []) (args a []) := by
 let A := plan (finish T) (src p) (ReadoutH.frame x)
 exact packedStamp (labels A (marks (printer n))) (Matrix.legal (P A) (VaultSquare.initial A)) a e v

variable {T : Tape.TM n} {p : Fin n} {x : List Bool}
theorem spent (h : Path (VaultSquare.seed T p x) a) (v : Dup a)
 (e : H a = some b) {c : Tree} (g : Path b c) : ¬ Dup c := by
 intro u
 obtain ⟨l,z⟩ := shape T p x a h v
 obtain ⟨t,k,f⟩ := commute z e
 obtain ⟨j,y,m,o⟩ := Cone.factorAll (f.trans g)
 have a := BareEvent.mirror o u
 have r : orbit (chain J l) (j+1) = some y := by rw [Free.shift k]; exact m
 have eq := UniqueSignal.only (LogProof.Trace.nil (chain J l)) ((dupTime _ _ _ a).mp r) a
 omega
theorem later {i j : Nat} (e : orbit a i = some b) (g : i<j)
 {c} (f : orbit a j = some c) : ∃ u, H b = some u ∧ Path u c := by
 induction j generalizing c with
 | zero => omega
 | succ j ih =>
   rw [orbit] at f
   cases z : orbit a j with
   | none => rw [z] at f; contradiction
   | some t =>
     rw [z] at f
     change H t = some c at f
     by_cases h : i=j
     · subst j; rw [e] at z; cases z; exact ⟨_,f,.nil _⟩
     obtain ⟨_,k,p⟩ := ih (by omega) z
     exact ⟨_,k,p.trans (.more (headStep f) (.nil _))⟩
theorem once {i j : Nat} (e : orbit (VaultSquare.seed T p x) i = some a) (u : Dup a)
 (g : orbit (VaultSquare.seed T p x) j = some b) (v : Dup b) : i=j ∧ a=b := by
 rcases Nat.lt_trichotomy i j with l|l|l
 · obtain ⟨_,k,z⟩ := later e l g
   exact (spent (path e) u k z v).elim
 · subst j; rw [e] at g; cases g; exact ⟨rfl,rfl⟩
 · obtain ⟨_,k,z⟩ := later g l e
   exact (spent (path g) v k z u).elim

theorem sameTime {i j : Nat} (e : orbit (VaultSquare.seed T p x) i = some a) (u : Dup a)
 (g : LeftmostH.iter (VaultSquare.seed T p x) j = some b) (v : Dup b) : i=j ∧ a=b :=
 once e u ((dupTime _ _ _ v).mpr g) v

theorem uniqueLO {i j : Nat} (e : LeftmostH.iter (VaultSquare.seed T p x) i = some a) (u : Dup a)
 (g : LeftmostH.iter (VaultSquare.seed T p x) j = some b) (v : Dup b) : i=j ∧ a=b :=
 sameTime ((dupTime _ _ _ u).mpr e) u g v
theorem domain (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 Tape.stops T (input p (ReadoutH.frame x)) ↔ ∃ t, Path (VaultSquare.seed T p x) t ∧ Dup t := by
 constructor
 · rintro ⟨i,h⟩
   let c := Tape.trace T (input p (ReadoutH.frame x)) i
   obtain ⟨t,g,u,_⟩ := (BareEvent.contract T p x (readTape (c.a::c.right))).2.2.1.mp ⟨i,h,rfl⟩
   exact ⟨_,g,u⟩
 · rintro ⟨t,g,u⟩
   obtain ⟨i,h,_⟩ := (BareEvent.contract T p x (Durable.read t)).2.2.1.mpr ⟨t,g,u,rfl⟩
   exact ⟨i,h⟩
#print axioms domain
#print axioms sameTime
#print axioms spent
end Once
