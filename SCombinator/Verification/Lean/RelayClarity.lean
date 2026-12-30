import RelayFaithful

/- Separate a waiting marker (three arguments) from a genuinely
   unmarked column. The distinction must survive all field paths. -/
namespace Relay.Early
open Bare Bare.Tree Free Contract
open SignalPath (Front Hidden unseen split)
open Growth (LargePath)
open Blocks (Version)
open Placement (Initial)
open Look (scan arms)
open Search (Bits)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Version} {a b d x y z t : Tree} {i j k : Nat} {s r l : List Tree}
  {p q w ids : List Nat} {out : Bits}

def Three (x : Tree) := ∃ f g a, (scan x).2=some (app (app (app S f) g) a)

def Precise (p : List Nat) (x : Tree) :=
  (∀ a, Rel (args x []) (args a []) → Hidden p a ∧ (scan a).2=none) ∨
  (∀ a, Rel (args x []) (args a []) → Hidden p a ∧ Three a)

inductive Tour : List Nat → List Nat → Tree → Tree → Prop where
  | nil (p : List Nat) (x : Tree) : Tour p p x x
  | go {p w q : List Nat} {x y z : Tree} : H x=some y → p <+: w →
      Precise p x → Tour w q y z → Tour p q x z

theorem Tour.join (h : Tour p w x y) (g : Tour w q y z) : Tour p q x z := by
  induction h with
  | nil => exact g
  | go e a b _ ih => exact .go e a b (ih g)

theorem Tour.old (h : Tour p q x y) : SignalPath.Tour p q x y := by
  induction h with
  | nil => exact .nil _ _
  | go e a b _ ih =>
    refine .go e a ?_ ih
    intro m k
    rcases b with d|d <;> exact (d m k).1

theorem hide (g : Front v x l ids out) (d : Growth.broad 2 (chain x l)) :
    Precise ids (chain x l) := by
  left
  intro y f
  refine ⟨SignalPath.hide g d f,?_⟩
  obtain ⟨z,t,rfl,k,m⟩ := split f
  rw [Fibre.readTail g.2.2.2.1.1 g.2.2.2.2 m z,unseen g.1 (Detach.under l g.2.1) k]

theorem noNews (g : Front v x l ids out) (d : Veil.Steps i x y) :
    Tour ids ids (chain x l) (chain y l) ∧ Front v y l ids out := by
  induction d with
  | nil => exact ⟨.nil _ _,g⟩
  | @go x y z n a b c _ ih =>
    obtain ⟨e,z,_⟩ := Growth.delta a l
    have d : Growth.broad 2 (chain x l) := by unfold Growth.broad; rw [z];exact b
    have m := c.initial (Detach.under l g.2.1) g.1
    have step := Markers.closed (headStep e) g.2.1
    have h := (Clean.advance g.2.2.1 e d).1
    obtain ⟨t,f⟩ := ih ⟨m,step,h,g.2.2.2⟩
    exact ⟨.go e (List.prefix_refl _) (hide g d) t,f⟩

theorem serve (g : Front v x l ids out) (h : Veil.Moves i x y) :
    ∃ r, Tour ids ids (chain x l) (chain y r) ∧ Front v y r ids out := by
  obtain ⟨r,k,f⟩ := h
  obtain ⟨t,j⟩ := noNews g f
  rw [Growth.cat] at t
  refine ⟨_,t,Veil.under r j.1,?_,?_,?_,j.2.2.2.2⟩
  · rw [← Growth.cat];exact j.2.1
  · rw [← Growth.cat];exact j.2.2.1
  · have x := j.2.1
    rw [Growth.cat] at x
    exact Debris.surround k (fun z k => Debris.fields x z (List.mem_append.mpr (.inl k))) j.2.2.2.1

#print axioms Relay.Early.Tour.old
#print axioms Relay.Early.Tour.join
#print axioms Relay.Early.hide
#print axioms Relay.Early.noNews
#print axioms Relay.Early.serve
end Relay.Early
