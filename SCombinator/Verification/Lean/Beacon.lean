import BeaconGraph
namespace Beacon
open Bare Bare.Tree OutputGuard LeftmostH Free Contract
variable {n : Nat} {R : List Bool → Prop} {a b c : Tree} {w : List Bool}
theorem marked {l} (f : Notes l w) : Lock.Notes (flag::l) w := by
 refine .admin _ ?_ f.1
 intro t p
 rw [(rigid p).mp rfl]
 rfl
theorem Goal.event (h : Goal a w) :
 ∃ i t, orbit a i = some t ∧ D t = .yes ∧ On t ∧ Durable.read t = w ∧
 (∀ j, j<i → ∀ u, orbit a j = some u → ¬On u ∧ ¬LogProof.Dup u) := by
 obtain ⟨i,l,f,g⟩ := h
 have q := (LeftmostH.transfer _ _ _).mpr ⟨g.base.endAt,(unique _).1⟩
 refine ⟨i,_,q.1,q.2,suffixOn (by decide) _,Durable.forever (marked f) (.nil _),?_⟩
 intro j lt t e
 exact ⟨fun z => g.before lt ((pull _ _ z).mp e) z,
   fun z => g.base.before _ lt _ ((LogProof.dupTime _ _ _ z).mp e) z⟩
theorem persist (h : Cert a R) (p : Path a b) (v : On b) (g : Path b c) :
 On c ∧ Durable.read c = Durable.read b ∧ R (Durable.read b) := by
 obtain ⟨w,z,_,l,f,k⟩ := h.2 b p v
 have u := done k p v
 have r := Durable.forever (marked f) u
 exact ⟨remain (u.trans g),(Durable.forever (marked f) (u.trans g)).trans r.symm,r.symm ▸ z⟩
def Answer (F : Tree → Nat → Option Tree) (a : Tree) (w : List Bool) :=
 ∃ i t, F a i = some t ∧ On t ∧ Durable.read t = w
theorem unified (T : Tape.TM n) (q : Fin n) (x y : List Bool) :
 let u := seed T q x
 let R := LogProof.Result T (Contract.input q (ReadoutH.frame x))
 (R y ↔ Answer orbit u y) ∧ (R y ↔ Answer iter u y) ∧
 (R y ↔ ∃ t, Path u t ∧ On t ∧ Durable.read t = y) ∧
 (∀ t z, Path u t → On t → Path t z → On z ∧ Durable.read z = Durable.read t ∧ R (Durable.read t)) := by
 intro u R
 have h := certified T q x
 have a : R y ↔ Answer orbit u y := by
   constructor
   · intro r
     obtain ⟨i,t,e,_,f,g,_⟩ := (h.1 _ r).event
     exact ⟨i,t,e,f,g⟩
   · rintro ⟨i,t,e,f,rfl⟩
     exact (persist h (path e) f (.nil _)).2.2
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
#print axioms unified
end Beacon
