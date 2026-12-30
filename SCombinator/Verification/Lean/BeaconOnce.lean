import PersistentEmulation
namespace BeaconOnce
open Beacon
open Bare Bare.Tree OutputGuard Free Contract Stride LogProof SizeH
variable {n d : Nat} {s : Nat → Store d} {r : Table d} {vs : List (Update d)}
 {a b : Tree}
theorem stamp (lab : Beacon.Labels d) (g : Models (s 0) vs) (h : Legal r s)
 (p : Path (Beacon.compiled lab r vs) b) (v : Dup b) : On b ∧ ∃ l, Rel (args (chain J l) []) (args b []) := by
 obtain ⟨i,y,o,t⟩ := Cone.factorAll p
 have a := BareEvent.mirror t v
 have z := (dupTime _ _ _ a).mp o
 by_cases e : ∃ j, choose (s j) r = none
 · obtain ⟨j,f⟩ := firstOf e
   obtain ⟨m,l,_,q⟩ := Beacon.deposit lab g h j f.2 f.1
   have u := UniqueSignal.only q.base z a
   subst i
   rw [q.base.endAt] at z; cases z
   exact ⟨(Beacon.transport t 2).mp (Beacon.suffixOn (by decide) l),Beacon.flag::l,t⟩
 · obtain ⟨_,_,_,bound,f,_⟩ := Beacon.advance lab g h (i+1) (fun j _ t => e ⟨j,t⟩)
   obtain ⟨_,_,_,tr⟩ := f (Beacon.well lab r) (Beacon.init (Beacon.bootOK lab r vs) [] (by simp [Beacon.tail])) .nil
   exact (tr.base.before i bound y z a).elim

open Pack
theorem packedStamp (lab : Beacon.Labels d) (h : Legal r s)
 (b : Tree) (p₁ : Path (Beacon.packedSeed lab r (s 0)) b) (v : Dup b) :
 On b ∧ ∃ l, Rel (args (chain J l) []) (args b []) := by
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
 (e : Path (Beacon.seed T p x) a) (v : Dup a) : On a ∧ ∃ l, Rel (args (chain J l) []) (args a []) := by
 let A := plan (finish T) (src p) (ReadoutH.frame x)
 exact packedStamp (labels A (marks (printer n))) (Matrix.legal (P A) (VaultSquare.initial A)) a e v

variable {T : Tape.TM n} {p : Fin n} {x : List Bool}
theorem spent (h : Path (Beacon.seed T p x) a) (v : Dup a)
 (e : H a = some b) {c : Tree} (g : Path b c) : ¬ Dup c := by
 intro u
 obtain ⟨_,l,z⟩ := shape T p x a h v
 obtain ⟨t,k,f⟩ := commute z e
 obtain ⟨j,y,m,o⟩ := Cone.factorAll (f.trans g)
 have a := BareEvent.mirror o u
 have r : orbit (chain J l) (j+1) = some y := by rw [Free.shift k]; exact m
 have eq := UniqueSignal.only (LogProof.Trace.nil (chain J l)) ((dupTime _ _ _ a).mp r) a
 omega
theorem once {i j : Nat} (e : orbit (Beacon.seed T p x) i = some a) (u : Dup a)
 (g : orbit (Beacon.seed T p x) j = some b) (v : Dup b) : i=j ∧ a=b := by
 rcases Nat.lt_trichotomy i j with l|l|l
 · obtain ⟨_,k,z⟩ := Once.later e l g
   exact (spent (path e) u k z v).elim
 · subst j; rw [e] at g; cases g; exact ⟨rfl,rfl⟩
 · obtain ⟨_,k,z⟩ := Once.later g l e
   exact (spent (path g) v k z u).elim

theorem sameTime {i j : Nat} (e : orbit (Beacon.seed T p x) i = some a) (u : Dup a)
 (g : LeftmostH.iter (Beacon.seed T p x) j = some b) (v : Dup b) : i=j ∧ a=b :=
 once e u ((dupTime _ _ _ v).mpr g) v

theorem uniqueLO {i j : Nat} (e : LeftmostH.iter (Beacon.seed T p x) i = some a) (u : Dup a)
 (g : LeftmostH.iter (Beacon.seed T p x) j = some b) (v : Dup b) : i=j ∧ a=b :=
 sameTime ((dupTime _ _ _ u).mpr e) u g v

open Interfaces BareEvent
theorem unified (T : Tape.TM n) (p : Fin n) (x y : List Bool) :
 let u := Beacon.seed T p x
 let R := Result T (Contract.input p (ReadoutH.frame x))
 (∀ a, Path u a → (flat a ↔ fast a = true) ∧ (flat a → On a)) ∧
 (∀ a b c, Path u a → flat a → H a = some b → Path b c → ¬ flat c) ∧
 (R y ↔ ∃ i t, orbit u i = some t ∧ LeftmostH.iter u i = some t ∧
   flat t ∧ On t ∧ Interfaces.stream t = y ∧
   (∀ j, j<i → ∀ v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → ¬ On v) ∧
   (∀ j v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → flat v → i=j ∧ t=v)) := by
 intro u R
 refine ⟨fun a h => ⟨(sizeSignal a).trans (Interfaces.event a).symm,
    fun v => (shape T p x a h ((sizeSignal a).mp v)).1⟩,
    fun a b c h v e g z => spent h ((sizeSignal a).mp v) e g ((sizeSignal c).mp z),?_⟩
 constructor
 · intro r
   obtain ⟨i,t,h,d,o,w,prev⟩ := ((Beacon.certified T p x).1 _ r).event
   have q : Dup t := by
     obtain ⟨l,rfl⟩ := (yes _).mp d
     simp [Dup,Contract.argsChain,args]
   refine ⟨i,t,h,(Beacon.pull _ _ o).mp h,(sizeSignal t).mpr q,o,
     (Interfaces.exactRead t).symm.trans w,?_,?_⟩
   · intro j lt v f z
     exact (prev j lt v (f.elim id (Beacon.pull _ _ z).mpr)).1 z
   · intro j v f z
     have k := (sizeSignal v).mp z
     exact once h q (f.elim id (dupTime _ _ _ k).mpr) k
 · rintro ⟨i,t,h,_,_,o,w,_,_⟩
   rw [← w,← Interfaces.exactRead]
   exact (Beacon.persist (Beacon.certified T p x) (path h) o (.nil _)).2.2

theorem single (T : Tape.TM n) (p : Fin n) (x y : List Bool) :
 let u := Beacon.seed T p x
 let R := Result T (Contract.input p (ReadoutH.frame x))
 (SizeH.nodes u = ExactTree.count T p x + 24 ∧
 (R y ↔ ∃ i t, orbit u i = some t ∧ PersistentEmulation.accept t ∧ Interfaces.stream t = y) ∧
 (R y ↔ ∃ i t, LeftmostH.iter u i = some t ∧ PersistentEmulation.accept t ∧ Interfaces.stream t = y) ∧
 (R y ↔ ∃ t, Path u t ∧ PersistentEmulation.accept t ∧ Interfaces.stream t = y) ∧
 (∀ t z, Path u t → PersistentEmulation.accept t → Path t z →
   PersistentEmulation.accept z ∧ Interfaces.stream z = Interfaces.stream t ∧ R (Interfaces.stream t)) ∧
 (∀ f : Nat → Tree, f 0 = u → Fair f →
   (R y ↔ ∃ j, ∀ k, j ≤ k → PersistentEmulation.accept (f k) ∧ Interfaces.stream (f k) = y)) ∧
 (R y ↔ ∃ j, ∀ k, j ≤ k → PersistentEmulation.accept (Beacon.rounds u k) ∧ Interfaces.stream (Beacon.rounds u k) = y) ∧
 (R y → ∃ i t, orbit u i = some t ∧ D t = .yes ∧ PersistentEmulation.accept t ∧ Interfaces.stream t = y ∧
  (∀ j, j<i → ∀ v, orbit u j = some v → ¬ PersistentEmulation.accept v ∧ fast v ≠ true)) ∧
 (∀ i, ¬ PersistentEmulation.accept (BeaconInner.rounds u i) ∧ Inner.pi (BeaconInner.rounds u i) ≠ none) ∧
 (∃ f : Nat → Tree, f 0 = u ∧ ∀ i, LeftmostH.Step (f i) (f (i+1)) ∧ ¬ PersistentEmulation.accept (f i))) ∧
 (∀ t, visits t = nodes t ∧ Interfaces.scan t = 1+36*depth t ∧ Interfaces.scan t ≤ 18*nodes t ∧
   22*(Durable.read t).length + 1 ≤ nodes t) ∧
 ((∀ a, Path u a → (flat a ↔ fast a = true) ∧ (flat a → On a)) ∧
 (∀ a b c, Path u a → flat a → H a = some b → Path b c → ¬ flat c) ∧
 (R y ↔ ∃ i t, orbit u i = some t ∧ LeftmostH.iter u i = some t ∧
   flat t ∧ On t ∧ Interfaces.stream t = y ∧
   (∀ j, j<i → ∀ v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → ¬ On v) ∧
   (∀ j v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → flat v → i=j ∧ t=v))) :=
 ⟨PersistentEmulation.full T p x y,Interfaces.costs,BeaconOnce.unified T p x y⟩
#print axioms single

-- A functional persistent observation on a directed cone has singleton image
-- whenever the image is nonempty. Only the two accepting cones need meet.
theorem agree {α β : Type} {P : α → α → Prop} {O : α → Option β}
 {u a b : α} {x y : β}
 (join : ∀ v w, P u v → P u w → ∃ z, P v z ∧ P w z)
 (stay : ∀ v w r, P u v → O v = some r → P v w → O w = some r)
 (p : P u a) (q : P u b) (e : O a = some x) (f : O b = some y) : x = y := by
 obtain ⟨z,g,h⟩ := join a b p q
 exact Option.some.inj ((stay a z x p e g).symm.trans (stay b z y q f h))
#print axioms unified
#print axioms agree
end BeaconOnce
