import RelayFreshMachine
import RelayPrinting

/- A level records the active application and its precise external list.
   The same split of the spine is used at both ends of a composition. -/
namespace Relay.Fresh
open Bare Bare.Tree Free Contract
open SignalPath (Front Tour)
open Blocks (Version)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {v : Version} {x y z f a b c : Tree} {i j : Nat}
  {l r : List Tree} {ids js ks : List Nat} {out : List Bool}

abbrev Level := Tree × List Tree
def atLevel (u : Level) := chain u.1 u.2
def Develop (u : Level) (a : Tree) :=
  ∃ b r, a=chain b r ∧ Rim u.1 b ∧ Rel u.2 r

def Cut (x y : Tree) := ∀ a, Path x a → ¬((Look.scan a).2=none ∧ ¬Beacon.On a) → Path y a

theorem Cut.refl (x : Tree) : Cut x x := fun _ h _ => h
theorem Cut.join (g : Cut x y) (h : Cut y z) : Cut x z :=
  fun _ e p => h _ (g _ e p) p

theorem firstCut (g : Front v x l ids out) (h : H (chain x l)=some z)
    (b : Growth.broad 2 (chain x l)) : Cut (chain x l) z := by
  intro t p k
  rcases Cone.splitPath p with u|⟨_,e,q⟩
  · have off := (SignalPath.hide g b u).2.2
    obtain ⟨y,r,rfl,j,d⟩ := SignalPath.split u
    apply (k ⟨?_,off⟩).elim
    rw [Fibre.readTail g.2.2.2.1.1 g.2.2.2.2 d y,
        SignalPath.unseen g.1 (Detach.under l g.2.1) j]
  · rw [h] at e;cases e;exact q

theorem cutSteps (g : Front v x l ids out) (d : Veil.Steps i x y) :
    Cut (chain x l) (chain y l) := by
  induction d with
  | nil => exact .refl _
  | @go x y z n a b c _ ih =>
    obtain ⟨e,z,_⟩ := Growth.delta a l
    have d : Growth.broad 2 (chain x l) := by unfold Growth.broad;rw [z];exact b
    have m := c.initial (Detach.under l g.2.1) g.1
    have step := Markers.closed (headStep e) g.2.1
    have h := (Clean.advance g.2.2.1 e d).1
    exact (firstCut g e d).join (ih ⟨m,step,h,g.2.2.2⟩)

structure Trip (ids js : List Nat) (u w : Level) : Prop where
  tour : Tour ids js (atLevel u) (atLevel w)
  strict : Cut (atLevel u) (atLevel w)
  copy : ∀ a, Develop u a → ∃ b, Path a b ∧ Develop w b

variable {u w k : Level}
theorem Develop.path (g : Develop u a) : Path (atLevel u) a := by
  obtain ⟨_,_,rfl,i,j⟩ := g
  exact Free.under i.path j

theorem Trip.refl (ids) (u) : Trip ids ids u u :=
  ⟨.nil _ _,.refl _,fun _ g => ⟨_,.nil _,g⟩⟩

theorem Trip.join (h : Trip ids js u w) (g : Trip js ks w k) : Trip ids ks u k := by
  refine ⟨h.tour.join g.tour,h.strict.join g.strict,fun _ e => ?_⟩
  obtain ⟨_,f,t⟩ := h.copy _ e
  obtain ⟨_,s,d⟩ := g.copy _ t
  exact ⟨_,f.trans s,d⟩

theorem serve (g : Front v x l ids out) (h : Moves i x y) :
    ∃ r, Trip ids ids (x,l) (y,r) ∧ Front v y r ids out := by
  obtain ⟨r,k,f,d⟩ := h
  obtain ⟨t,j⟩ := SignalPath.noNews g f
  have m := cutSteps g f
  rw [Growth.cat] at t m
  refine ⟨r++l,⟨t,m,?_⟩,Veil.under r j.1,?_,?_,?_,j.2.2.2.2⟩
  · rintro a ⟨b,s,rfl,e,p⟩
    obtain ⟨_,u,f,k,j⟩ := d b e
    exact ⟨_,Free.under f (same s),_,u++s,Growth.cat _ _ _,k,concat j p⟩
  · rw [← Growth.cat];exact j.2.1
  · rw [← Growth.cat];exact j.2.2.1
  · have x := j.2.1
    rw [Growth.cat] at x
    exact Debris.surround k (fun z k => Debris.fields x z (List.mem_append.mpr (.inl k))) j.2.2.2.1


theorem Rim.three (h : Rim (S ⊛ x ⊛ y ⊛ z) a) :
    ∃ b c d, a=S ⊛ b ⊛ c ⊛ d ∧ Path x b ∧ Path y c ∧ Path z d := by
  cases h with
  | @keep _ _ f t p q =>
    rcases Cone.splitPath p with u|⟨_,e,_⟩
    · have eq : chain S (args f [])=f := Contract.build f []
      generalize args f []=l at eq u
      change Rel [x,y] l at u
      cases u with
      | cons i j =>
        cases j with
        | cons m n =>
          cases n
          subst f
          exact ⟨_,_,_,rfl,i,m,q⟩
    · cases e

theorem crossing (h : Rim (S ⊛ x ⊛ y ⊛ z) a) :
    ∃ b c, H a=some (b ⊛ c) ∧ Rim (x ⊛ z) b ∧ Rim (y ⊛ z) c := by
  obtain ⟨_,_,_,rfl,i,j,k⟩ := h.three
  exact ⟨_,_,rfl,.keep i k,.keep j k⟩

theorem tagStep (d : Cut (chain (S ⊛ x ⊛ y ⊛ z) l) (chain (x ⊛ z) ((y ⊛ z)::l)))
    (h : Tour ids js (chain (S ⊛ x ⊛ y ⊛ z) l) (chain (x ⊛ z) ((y ⊛ z)::l))) :
    Trip ids js (S ⊛ x ⊛ y ⊛ z,l) (x ⊛ z,(y ⊛ z)::l) := by
  refine ⟨h,d,?_⟩
  rintro a ⟨t,r,rfl,d,e⟩
  obtain ⟨b,c,f,g,k⟩ := crossing d
  exact ⟨_,Free.under (.more (Free.headStep f) (.nil _)) (same r),b,c::r,rfl,g,.cons k.path e⟩

#print axioms Relay.Fresh.firstCut
#print axioms Relay.Fresh.cutSteps
#print axioms Relay.Fresh.Develop.path
#print axioms Relay.Fresh.Trip.join
#print axioms Relay.Fresh.serve
#print axioms Relay.Fresh.Rim.three
#print axioms Relay.Fresh.crossing
#print axioms Relay.Fresh.tagStep
end Relay.Fresh
