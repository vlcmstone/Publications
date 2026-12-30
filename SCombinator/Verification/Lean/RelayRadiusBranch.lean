import RelayRadiusRegion

/- At a terminal no descendant can exhibit a pair. A legal continuation
   reaches another stage and provides new witnesses for both arms. -/
namespace Relay.Radius
open Bare Bare.Tree Free Contract
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms)
open Fresh (Level atLevel Develop Rim Cut)
open Early (Clear Opened Mount Seek Good)
open Intact (Reset)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids js : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r s : List Tree} {P : Tree → Prop}

theorem noPair (g : Trip [] [] (x,[]) t) (k : Done v w (atLevel t))
    (p : Path x y) (d : Opened y) : False := by
  have q := Early.Ready.stop (x:=y) (.inr (.inl d))
  obtain ⟨_,_,e⟩ := d
  rw [(Fibre.finish k (g.strict y p q)).1] at e
  contradiction

theorem Arm.region (law : Laws v) (g : Arm v p M u c i (x,[])) :
    Region (Offspring v p M u) x := by
  have h := g.live law
  unfold Arm at g
  split at g
  · obtain ⟨_,e,t⟩ := g
    refine ⟨h,?_,?_⟩
    · intro a s f _ k
      obtain ⟨_,r,j⟩ := k.2.2
      exact (noPair e t (f.trans r) j).elim
    · intro y f a b d
      exact (noPair e t f ⟨a,b,d⟩).elim
  · obtain ⟨_,e,t⟩ := g
    exact ((t.stage law).before e).region

theorem Offspring.region (law : Laws v) (h : Offspring v p M u x) :
    Region (Offspring v p M u) x := by
  obtain ⟨_,_,_,g,q⟩ := h
  exact (g.region law).down q

theorem beforePair (m : Mount y a b r) (g : Good x) (q : Seek x y) (d : Clear x) :
    Surprise x := by
  refine ⟨d.1,?_,_,q.path,_,_,m.read⟩
  rintro ⟨z,f,u,e⟩
  obtain ⟨_,h,t⟩ := q.project g f m.stays
  have o : ¬ Clear z := fun i => u i.1
  cases h.unique (.stop o)
  obtain ⟨_,_,k⟩ := m.stays _ t
  rw [e] at k
  contradiction

theorem strictRestart (h : Region P x) (d : Path x (chain z l)) (live : Live z)
    (g : Good (chain z l)) (e : Clear (chain z l)) (q : Seek (chain z l) y)
    (m : Mount y a b r) :
    ∃ k w s, 0<k ∧ k≤19 ∧ orbit z k=some (chain w s) ∧
        Intact.Proper z w ∧ sizeOf w<sizeOf z ∧ Live w := by
  obtain ⟨k,w,s,i,j,o,p,v⟩ := h.descent _ _ d live (beforePair m g q e)
  exact ⟨k,w,s,i,j,o,p,p.smaller,v⟩

#print axioms Relay.Radius.noPair
#print axioms Relay.Radius.Arm.region
#print axioms Relay.Radius.Offspring.region
#print axioms Relay.Radius.beforePair
#print axioms Relay.Radius.strictRestart
end Relay.Radius
