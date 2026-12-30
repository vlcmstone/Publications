import F50Shell
import RelayOccurrenceBoot

/- Keep the two projections of a single itinerary together. Keeping
   the cut before a waiting door is essential to the radius proof. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Level atLevel Cut)
open Relay.Occurrence (Trip Moves)
open Relay.Early (Tour)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {x y z f a b c : Tree} {i j : Nat}
  {l r : List Tree} {ids js ks : List Nat} {out : Word}

structure Track (ids js : List Nat) (u w : Level) : Prop where
  tour : Tour ids js (atLevel u) (atLevel w)
  trip : Trip ids js u w

variable {u w k : Level}
theorem Track.refl (ids) (u) : Track ids ids u u := ⟨.nil _ _,.refl _ _⟩

theorem Track.join (h : Track ids js u w) (g : Track js ks w k) : Track ids ks u k :=
  ⟨h.tour.join g.tour,h.trip.join g.trip⟩

theorem firstCut (g : Front x l ids out) (h : H (chain x l)=some z)
    (b : Growth.broad 2 (chain x l)) : Cut (chain x l) z := by
  intro t p k
  rcases Cone.splitPath p with u|⟨_,e,q⟩
  · have off := (hidden g b u).2.2
    obtain ⟨y,r,rfl,j,d⟩ := SignalPath.split u
    apply (k ⟨?_,off⟩).elim
    rw [Fibre.readTail g.2.2.2.1.1 g.2.2.2.2 d y,
        unseen g.1 (Detach.under l g.2.1) j]
  · rw [h] at e;cases e;exact q

theorem cutSteps (g : Front x l ids out) (d : Veil.Steps i x y) :
    Cut (chain x l) (chain y l) := by
  induction d with
  | nil => exact .refl _
  | @go x y z n a b c _ ih =>
    obtain ⟨e,z,_⟩ := Growth.delta a l
    have d : Growth.broad 2 (chain x l) := by unfold Growth.broad;rw [z];exact b
    have m := close c (Detach.under l g.2.1) g.1
    have step := Markers.closed (headStep e) g.2.1
    have h := (Clean.advance g.2.2.1 e d).1
    exact (firstCut g e d).join (ih ⟨m,step,h,g.2.2.2⟩)

/- Administrative suffixes cancel on every incoming valid pair of
   journals, not just on the particular history of this execution. -/
def Neutral (r : List Tree) : Prop :=
  ∀ {l ids out}, Detach.Both l ids out → Detach.Both (r++l) ids out

theorem Neutral.observe (a : Neutral r) (g : Detach.Both l ids out)
    {t : List Tree} (p : Rel (r++l) t) :
    Markers.read t = ids ∧ Lock.read t = out :=
  Detach.read (a g) p

theorem Neutral.empty (a : Neutral r) {t : List Tree} (p : Rel r t) :
    Markers.read t = [] ∧ Lock.read t = [] := by
  apply a.observe (l:=[]) ⟨.nil,.nil⟩
  rw [List.append_nil]
  exact p

theorem neutral (k : Debris.Silent r) (s : Markers.safe (chain y (r++l))) :
    Neutral r := by
  intro _ _ _ old
  exact Debris.surround k (fun z hz => Debris.fields s z (List.mem_append.mpr (.inl hz))) old

def Passage (ids : List Nat) (out : Word) (x y : Tree) (l : List Tree) (i : Nat) :=
  ∃ r, Neutral r ∧ orbit (chain x l) i = some (chain y (r++l)) ∧
    Track ids ids (x,l) (y,r++l) ∧ Front y (r++l) ids out

theorem passage (g : Front x l ids out) (h : Moves i x y) :
    Passage ids out x y l i := by
  obtain ⟨r,k,f,d,e⟩ := h
  obtain ⟨t,j⟩ := noNews g f
  have m := cutSteps g f
  have u := Fresh.concrete (f.extra l)
  have s := j.2.1
  have c := j.2.2.1
  rw [Growth.cat] at t m u s c
  have a : Neutral r := neutral k s
  exact ⟨r,a,u,⟨t,t.old,m,Occurrence.lift d l,Occurrence.bound e f l⟩,
    under r j.1,s,c,a j.2.2.2.1,j.2.2.2.2⟩

theorem visited (g : Front x l ids out) (h : Moves i x y) :
    ∃ r, Track ids ids (x,l) (y,r) ∧ Front y r ids out := by
  obtain ⟨r,_,_,t,f⟩ := passage g h
  exact ⟨_,t,f⟩

theorem markStep (g : Front (app (app (app S a) b) c) l ids out)
    (h : H (chain (app (app (app S a) b) c) l)=some (chain (app a c) (app b c::l)))
    (d : Growth.broad 2 (chain (app (app (app S a) b) c) l)) (inc : ids <+: js) :
    Track ids js (app (app (app S a) b) c,l) (app a c,app b c::l) := by
  have t : Tour ids js (chain (app (app (app S a) b) c) l) (chain (app a c) (app b c::l)) :=
    .go h inc (hide g d) (.nil _ _)
  exact ⟨t,Occurrence.tagStep (firstCut g h d) t.old⟩

#print axioms Fixed50.Screen.Track.refl
#print axioms Fixed50.Screen.Track.join
#print axioms Fixed50.Screen.firstCut
#print axioms Fixed50.Screen.cutSteps
#print axioms Fixed50.Screen.Neutral.observe
#print axioms Fixed50.Screen.Neutral.empty
#print axioms Fixed50.Screen.neutral
#print axioms Fixed50.Screen.passage
#print axioms Fixed50.Screen.visited
#print axioms Fixed50.Screen.markStep
end Fixed50.Screen
