import F50Origin
import RelayEarlyStart

/- S0's quiet open identities apply without changing their traces.
   Their hypothesis on the owners is proved here with the 50-line bank. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical Free
open Contract (chain)
open Fixed50.Placement (Initial)
open Relay.SignalPath (Hidden split)
open Relay.Early (Tour Precise)
open Relay.Look (arms)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {x y z a b c h t : Tree} {i j k n : Nat} {s r l : List Tree}
  {ids : List Nat} {out : Word}

theorem small (i : Nat) : ¬ Fixed50.Birth.Owner i (app S S) := by
  rintro ⟨_,e,w⟩
  cases e
  rcases w with ⟨_,k⟩|⟨j,_,_,_,k⟩
  · have d := Free.reflex k rfl
    cases d
  · exact (Safety.pencil j).2 (Free.reflex k rfl)

theorem close (q : Veil.Closed a b) (s : Markers.safe a) (h : Initial a) : Initial b := by
  induction q with
  | fire f g x e =>
    have nx : ∀ j, x ≠ Boot.marker j := by
      intro j k
      obtain ⟨z,w,_⟩ := h.2.2.1 j k
      cases w
    have ns (z : Tree) (j : Nat) : app z x ≠ Boot.marker j := by
      intro k
      cases s.2.2.2 j (app.inj k).2
    refine ⟨⟨h.1.1.2.1,h.2.1,fun j k => (nx j k).elim,?_⟩,
      ⟨h.1.2.1,h.2.1,fun j k => (nx j k).elim,?_⟩,
      fun j k => (ns _ j k).elim,fun j k => (ns _ j k).elim⟩
    · intro j k
      obtain ⟨z,w,_⟩ := h.1.1.2.2.1 j k
      cases w
    · intro j k
      rcases e with rfl|e
      · exact small j (h.1.2.2.1 j k)
      · exact e j k
  | left _ d ih =>
    refine ⟨ih s.1 h.1,h.2.1,fun j e => (h.2.2.1 j e).next d.step,?_⟩
    intro j e
    subst_vars
    exact ((Lock.one (Boot.rigid j)).2 _ d.step).elim

theorem under (l : List Tree) (h : Initial (chain x l)) : Initial x := by
  induction l generalizing x with
  | nil => exact h
  | cons a l ih => exact (ih (x:=app x a) h).1

theorem many (q : Veil.Steps n a b) (s : Markers.safe a) (h : Initial a) : Initial b := by
  induction q with
  | nil => exact h
  | go _ _ c _ ih => exact ih (Markers.closed c.step s) (close c s h)

theorem retainCall (g : Initial (S ⊛ h ⊛ y ⊛ c)) :
    Initial (h ⊛ c) := by
  refine ⟨g.1.1.2.1,g.2.1,?_,?_⟩
  · intro j k
    obtain ⟨_,e,_⟩ := g.2.2.1 j k
    cases e
  · intro j k
    obtain ⟨_,e,_⟩ := g.1.1.2.2.1 j k
    cases e

def Front (x : Tree) (r : List Tree) (ids : List Nat) (out : Word) :=
  Initial x ∧ Markers.safe (chain x r) ∧ Clean.Good (chain x r) ∧
  Detach.Both r ids out ∧ 8∉ids

theorem plain (g : Initial x) : Markers.plain x := by
  cases x with
  | S => trivial
  | app a b => exact fun i e => g.2.2.2 i e

theorem unseen (g : Initial x) (h : Markers.safe x) (f : Rel (args x []) (args y [])) :
    Look.scan y=([],none) := by
  induction x generalizing y with
  | S =>
    have w := Cone.rebuildPath f
    rw [Shield.fixed w];rfl
  | app x a ih _ =>
    obtain ⟨_,_,rfl,u,d⟩ := split (x:=x) (l:=[a]) f
    cases d with
    | cons k p =>
      cases p
      rw [Look.cons]
      simp only [chain,List.foldl_nil]
      rw [Look.clear _ (Markers.forever k h.2.1 (plain g.2.1))]
      exact ih g.1 h.1 u

theorem hidden (g : Front x l ids out) (d : Growth.broad 2 (chain x l))
    (f : Rel (args (chain x l) []) (args y [])) : Hidden ids y := by
  obtain ⟨z,t,rfl,k,m⟩ := split f
  have a := unseen g.1 (Detach.under l g.2.1) k
  have b := Fibre.readTail g.2.2.2.1.1 g.2.2.2.2 m z
  have r : ¬Beacon.On (chain z t) := fun h =>
    Clean.notDup d (Clean.covered g.2.2.1.2 ((Beacon.transport f 2).mpr h))
  exact ⟨by simp [b,a],by simp [b,a,arms],r⟩

theorem hide (g : Front x l ids out) (d : Growth.broad 2 (chain x l)) :
    Precise ids (chain x l) := by
  left
  intro y f
  refine ⟨hidden g d f,?_⟩
  obtain ⟨z,t,rfl,k,m⟩ := split f
  rw [Fibre.readTail g.2.2.2.1.1 g.2.2.2.2 m z,unseen g.1 (Detach.under l g.2.1) k]

theorem noNews (g : Front x l ids out) (d : Veil.Steps i x y) :
    Tour ids ids (chain x l) (chain y l) ∧ Front y l ids out := by
  induction d with
  | nil => exact ⟨.nil _ _,g⟩
  | @go x y z n a b c _ ih =>
    obtain ⟨e,z,_⟩ := Growth.delta a l
    have d : Growth.broad 2 (chain x l) := by unfold Growth.broad; rw [z];exact b
    have m := close c (Detach.under l g.2.1) g.1
    have step := Markers.closed (headStep e) g.2.1
    have h := (Clean.advance g.2.2.1 e d).1
    obtain ⟨t,f⟩ := ih ⟨m,step,h,g.2.2.2⟩
    exact ⟨.go e (List.prefix_refl _) (hide g d) t,f⟩

theorem serve (g : Front x l ids out) (h : Veil.Moves i x y) :
    ∃ r, Tour ids ids (chain x l) (chain y r) ∧ Front y r ids out := by
  obtain ⟨r,k,f⟩ := h
  obtain ⟨t,j⟩ := noNews g f
  rw [Growth.cat] at t
  refine ⟨_,t,under r j.1,?_,?_,?_,j.2.2.2.2⟩
  · rw [← Growth.cat];exact j.2.1
  · rw [← Growth.cat];exact j.2.2.1
  · have x := j.2.1
    rw [Growth.cat] at x
    exact Debris.surround k (fun z k => Debris.fields x z (List.mem_append.mpr (.inl k))) j.2.2.2.1

#print axioms Fixed50.Screen.small
#print axioms Fixed50.Screen.close
#print axioms Fixed50.Screen.many
#print axioms Fixed50.Screen.retainCall
#print axioms Fixed50.Screen.unseen
#print axioms Fixed50.Screen.hidden
#print axioms Fixed50.Screen.hide
#print axioms Fixed50.Screen.noNews
#print axioms Fixed50.Screen.serve
end Fixed50.Screen
