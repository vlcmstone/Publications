import Durable
namespace BareEvent
open Bare Bare.Tree OutputGuard Free Contract Stride LogProof SizeH
variable {n d : Nat} {s : Nat → Store d} {r : Table d} {vs : List (Update d)}
 {a b : Tree}
theorem mirror (p : Rel (args a []) (args b [])) (e : Dup b) : Dup a := by
 obtain ⟨f,g,l,h⟩ := e
 rw [h] at p
 unfold Dup
 generalize args a [] = u at *
 cases p with | cons _ p =>
  cases p with | cons _ p =>
   cases p with | cons x q =>
    rw [reflex x rfl]
    exact ⟨_,_,_,rfl⟩
theorem detect (lab : Vault.Labels d) (g : Models (s 0) vs) (h : Legal r s)
 (p : Path (Vault.compiled lab r vs) b) (v : Dup b) : D b = .yes := by
 obtain ⟨i,y,o,t⟩ := Cone.factorAll p
 have a := mirror t v
 have z := (dupTime _ _ _ a).mp o
 by_cases e : ∃ j, choose (s j) r = none
 · obtain ⟨j,f⟩ := firstOf e
   obtain ⟨m,l,_,q⟩ := Vault.deposit lab g h j f.2 f.1
   have u := UniqueSignal.only q z a
   subst i
   rw [q.endAt] at z; cases z
   exact Cone.keep t (OutputGuard.unique l).1
 · obtain ⟨_,_,_,bound,f,_⟩ := Vault.advance lab g h (i+1) (fun j _ t => e ⟨j,t⟩)
   obtain ⟨_,_,_,tr⟩ := f (Vault.well lab r) (Vault.init (Vault.bootOK lab r vs) [] (by simp [Vault.tail])) .nil
   exact (tr.before i bound y z a).elim

open Pack
theorem packedSignal (lab : Vault.Labels d) (h : Legal r s)
 (b : Tree) (p₁ : Path (Vault.packedSeed lab r (s 0)) b) (v : Dup b) :
 D b = .yes := by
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



 exact detect (lab ∘ p) g l p₁ v
open GridMarks Grid
theorem signal (T : Tape.TM n) (p : Fin n) (x : List Bool) (a : Tree)
 (e : Path (VaultSquare.seed T p x) a) : Dup a ↔ D a = .yes := by
 let A := plan (finish T) (src p) (ReadoutH.frame x)
 refine ⟨packedSignal (labels A (marks (printer n))) (Matrix.legal (P A) (VaultSquare.initial A)) a e,?_⟩
 intro g
 obtain ⟨l,rfl⟩ := (yes _).mp g
 simp [Dup,Contract.argsChain,args]
def flat (t : Tree) := ∃ u, H t = some u ∧ nodes u = nodes t
theorem count (x y : Tree) (r : List Tree) :
 nodes (chain x r) = nodes (chain y r) ↔ nodes x = nodes y := by
 induction r generalizing x y with
 | nil => rfl
 | cons z r ih =>
   change nodes (chain (app x z) r) = nodes (chain (app y z) r) ↔ _
   rw [ih,nodes,nodes]; omega
theorem sizeSignal (t : Tree) : flat t ↔ Dup t := by
 have h : chain S (args t []) = t := build t []
 unfold flat H Dup
 generalize args t [] = l at *
 match l with
 | [] | [_] | [_,_] => simp
 | f::g::z::r =>
   subst t
   change (∃ u, some (chain (app (app f z) (app g z)) r) = some u ∧
     nodes u = nodes (chain (app (app (app S f) g) z) r)) ↔ _
   simp [count]
   cases z with
   | S => simp [nodes]; omega
   | app l r =>
     have v : nodes l > 0 := by cases l <;> simp [nodes]
     simp [nodes]; omega
#print axioms signal
#print axioms sizeSignal
theorem contract (T : Tape.TM n) (p : Fin n) (x y : List Bool) :
 let u := VaultSquare.seed T p x
 let R := Result T (Contract.input p (ReadoutH.frame x)) y
 (R ↔ ∃ i t, orbit u i = some t ∧ Dup t ∧ Durable.read t = y) ∧
 (R ↔ ∃ i t, LeftmostH.iter u i = some t ∧ Dup t ∧ Durable.read t = y) ∧
 (R ↔ ∃ t, Path u t ∧ Dup t ∧ Durable.read t = y) ∧
 (R → ∀ t v, Path u t → Dup t → Path t v → Durable.read v = y) ∧
 (∀ t, Path u t → (flat t ↔ Dup t) ∧ (Dup t ↔ D t = .yes)) := by
 let u := VaultSquare.seed T p x
 let R := Result T (Contract.input p (ReadoutH.frame x)) y
 obtain ⟨f,_,k,l⟩ := Durable.unified T p x y
 have h : R ↔ ∃ i t, orbit u i = some t ∧ Dup t ∧ Durable.read t = y := by
   refine f.trans ?_
   constructor <;> rintro ⟨i,t,e,d,g⟩
   · exact ⟨i,t,e,(signal T p x t (path e)).mpr d,g⟩
   · exact ⟨i,t,e,(signal T p x t (path e)).mp d,g⟩
 refine ⟨h,h.trans ?_,k.trans ?_,fun r t v e d => l r t v e ((signal T p x t e).mp d),
   fun t e => ⟨sizeSignal t,signal T p x t e⟩⟩
 · constructor <;> rintro ⟨i,t,e,d,g⟩
   · exact ⟨i,t,(dupTime _ _ _ d).mp e,d,g⟩
   · exact ⟨i,t,(dupTime _ _ _ d).mpr e,d,g⟩
 · constructor <;> rintro ⟨t,e,d,g⟩
   · exact ⟨t,e,(signal T p x t e).mpr d,g⟩
   · exact ⟨t,e,(signal T p x t e).mp d,g⟩
#print axioms contract
#check contract
end BareEvent
