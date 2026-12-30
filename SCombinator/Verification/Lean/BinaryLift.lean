import BinaryShell

/- Conditional extension of the arguments of Beacon, BeaconFair and BeaconOnce.
   No assumption about an implementation of the universal program is discharged here. -/
namespace BinaryLift
open Bare Bare.Tree OutputGuard Free Contract Beacon
open LogProof (Dup dupTime)
open BinaryShell (core residue liftTrace liftGoal)
variable {u p r a b c : Tree} {R : List Bool → Prop} {w : List Bool}

/-- The missing simulation must produce a clean endpoint for every answer
    and unbounded active clean prefixes if there is no answer. -/
structure Source (u : Tree) (R : List Bool → Prop) : Prop where
  success : ∀ w, R w → Goal u w
  divergence : (¬∃ w, R w) → ∀ i, ∃ n b, i<n ∧ Trace n u b ∧ 3 ≤ LeftmostH.ar b
theorem lift (g : Source (core p r) R) : Source (BinaryShell.seed p r) R := by
  refine ⟨fun _ h => liftGoal (g.success _ h),?_⟩
  intro v i
  obtain ⟨n,b,e,k,d⟩ := g.divergence v i
  exact ⟨_,_,by show i < 2+n; omega,liftTrace p r k d,by rw [LeftmostH.ar]; omega⟩

theorem cert (g : Source u R) : Cert u R := by
  refine ⟨g.success,?_⟩
  intro a p v
  by_cases e : ∃ w, R w
  · obtain ⟨w,h⟩ := e
    exact ⟨w,h,g.success _ h⟩
  obtain ⟨i,y,h,f⟩ := Cone.factorAll p
  obtain ⟨n,b,lt,z,_⟩ := g.divergence e i
  have a := (transport f 2).mpr v
  exact (z.before lt ((pull _ _ a).mp h) a).elim

theorem shape (g : Source u R) (p : Path u a) (v : Dup a) :
    On a ∧ ∃ l, Rel (args (chain J l) []) (args a []) := by
  obtain ⟨i,y,h,f⟩ := Cone.factorAll p
  have d := BareEvent.mirror f v
  have t := (dupTime _ _ _ d).mp h
  by_cases e : ∃ w, R w
  · obtain ⟨w,h⟩ := e
    obtain ⟨m,l,_,tr⟩ := g.success _ h
    have z := UniqueSignal.only tr.base t d
    subst i
    rw [tr.base.endAt] at t; cases t
    exact ⟨(transport f 2).mp (suffixOn (by decide) l),flag::l,f⟩
  obtain ⟨n,b,lt,z,_⟩ := g.divergence e i
  exact (z.base.before i lt y t d).elim

variable (src : Source u R)
include src
theorem spent (h : Path u a) (v : Dup a)
 (e : H a = some b) {c : Tree} (g : Path b c) : ¬ Dup c := by
 intro newDup
 obtain ⟨_,l,z⟩ := shape src h v
 obtain ⟨t,k,f⟩ := commute z e
 obtain ⟨j,y,m,o⟩ := Cone.factorAll (f.trans g)
 have a := BareEvent.mirror o newDup
 have r : orbit (chain J l) (j+1) = some y := by rw [Free.shift k]; exact m
 have eq := UniqueSignal.only (LogProof.Trace.nil (chain J l)) ((dupTime _ _ _ a).mp r) a
 omega
theorem once {i j : Nat} (e : orbit u i = some a) (du : Dup a)
 (g : orbit u j = some b) (v : Dup b) : i=j ∧ a=b := by
 rcases Nat.lt_trichotomy i j with l|l|l
 · obtain ⟨_,k,z⟩ := Once.later e l g
   exact (spent src (path e) du k z v).elim
 · subst j; rw [e] at g; cases g; exact ⟨rfl,rfl⟩
 · obtain ⟨_,k,z⟩ := Once.later g l e
   exact (spent src (path g) v k z du).elim


open Interfaces BareEvent
theorem first (y : List Bool) :
 (∀ a, Path u a → (flat a ↔ fast a = true) ∧ (flat a → On a)) ∧
 (∀ a b c, Path u a → flat a → H a = some b → Path b c → ¬ flat c) ∧
 (R y ↔ ∃ i t, orbit u i = some t ∧ LeftmostH.iter u i = some t ∧
   flat t ∧ On t ∧ Interfaces.stream t = y ∧
   (∀ j, j<i → ∀ v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → ¬ On v) ∧
   (∀ j v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → flat v → i=j ∧ t=v)) := by
 refine ⟨fun a h => ⟨(sizeSignal a).trans (Interfaces.event a).symm,
    fun v => (shape src h ((sizeSignal a).mp v)).1⟩,
    fun a b c h v e g z => spent src h ((sizeSignal a).mp v) e g ((sizeSignal c).mp z),?_⟩
 constructor
 · intro r
   obtain ⟨i,t,h,d,o,w,prev⟩ := ((cert src).1 _ r).event
   have q : Dup t := by
     obtain ⟨l,rfl⟩ := (yes _).mp d
     simp [Dup,Contract.argsChain,args]
   refine ⟨i,t,h,(Beacon.pull _ _ o).mp h,(sizeSignal t).mpr q,o,
     (Interfaces.exactRead t).symm.trans w,?_,?_⟩
   · intro j lt v f z
     exact (prev j lt v (f.elim id (Beacon.pull _ _ z).mpr)).1 z
   · intro j v f z
     have k := (sizeSignal v).mp z
     exact once src h q (f.elim id (dupTime _ _ _ k).mpr) k
 · rintro ⟨i,t,h,_,_,o,w,_,_⟩
   rw [← w,← Interfaces.exactRead]
   exact (Beacon.persist (cert src) (path h) o (.nil _)).2.2


theorem functional (y : List Bool) :
 (R y ↔ Answer orbit u y) ∧ (R y ↔ Answer LeftmostH.iter u y) ∧
 (R y ↔ ∃ t, Path u t ∧ On t ∧ stream t = y) ∧
 (∀ t z, Path u t → On t → Path t z → On z ∧ stream z = stream t ∧ R (stream t)) := by
 have h := cert src
 have a : R y ↔ Answer orbit u y := by
   constructor
   · intro r
     obtain ⟨i,t,e,_,f,g,_⟩ := (h.1 _ r).event
     exact ⟨i,t,e,f,g⟩
   · rintro ⟨i,t,e,f,rfl⟩
     exact (persist h (path e) f (.nil _)).2.2
 simp only [← exactRead]
 refine ⟨a,a.trans ?_,?_,fun _ _ p v g => persist h p v g⟩
 · constructor <;> rintro ⟨i,t,e,f,g⟩
   · exact ⟨i,t,(pull _ _ f).mp e,f,g⟩
   · exact ⟨i,t,(pull _ _ f).mpr e,f,g⟩
 · constructor
   · intro r
     obtain ⟨i,t,e,f,g⟩ := a.mp r
     exact ⟨t,path e,f,g⟩
   · rintro ⟨t,p,f,rfl⟩
     exact (persist h p f (.nil _)).2.2

theorem unique {v w} (a : R v) (b : R w) : v=w := by
 obtain ⟨i,t,e,_,p,r,_⟩ := (src.success _ a).event
 obtain ⟨j,s,f,_,q,h,_⟩ := (src.success _ b).event
 rcases Nat.lt_trichotomy i j with l|l|l
 · obtain ⟨_,k,z⟩ := Once.later e l f
   exact r.symm.trans (((persist (cert src) (path e) p (.more (headStep k) z)).2.1).symm.trans h)
 · subst j; rw [e] at f; cases f; exact r.symm.trans h
 · obtain ⟨_,k,z⟩ := Once.later f l e
   exact r.symm.trans ((persist (cert src) (path f) q (.more (headStep k) z)).2.1.trans h)
theorem eventual (y : List Bool) (f : Nat → Tree) (start : f 0 = u) (g : Fair f) :
 R y ↔ ∃ j, ∀ k, j ≤ k → On (f k) ∧ stream (f k) = y := by
 have h := cert src
 rw [← start] at h
 simp only [← exactRead]
 constructor
 · intro r
   obtain ⟨i,t,e,_,v,_,_⟩ := (h.1 _ r).event
   obtain ⟨j,_,z⟩ := fairHit h g 0 (n:=i) ⟨i,t,Nat.le_refl _,e,v⟩
   refine ⟨j,fun k l => ?_⟩
   obtain ⟨a,b,c⟩ := persist h (span g.1 (Nat.zero_le j)) z (span g.1 l)
   exact ⟨a,b.trans (unique src c r)⟩
 · rintro ⟨j,v⟩
   obtain ⟨k,b⟩ := v j (Nat.le_refl _)
   rw [← b]
   exact (persist h (span g.1 (Nat.zero_le j)) k (.nil _)).2.2

theorem parallel (y : List Bool) :
 R y ↔ ∃ j, ∀ k, j ≤ k → On (rounds u k) ∧ stream (rounds u k) = y :=
 eventual src y _ rfl (outerFair _)
#print axioms lift
#print axioms first
#print axioms functional
#print axioms eventual
#print axioms parallel
end BinaryLift
