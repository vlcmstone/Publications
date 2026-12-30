import RelayVeilBoot

/- Once a cut can be read, every continuation preserves the same
   ordered pair of occurrences, with independent reductions in each. -/
namespace Relay.SignalPath
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live Span)
open Search (Bits)
open Look (scan arms spot)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}

theorem nodeLive (law : Laws v) (g : Node v p M u c ids x) : Live x := by
  intro k
  induction k generalizing c ids x with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨br,r,⟨_,t,h,j⟩,_,_,f⟩ := focus law g
    have d : Span k (br false) := by
      have m := f false
      unfold Arm at m
      split at m
      · obtain ⟨_,q,e⟩ := m
        exact Fibre.pull q.path (Fibre.terminal e k)
      · obtain ⟨_,q,e⟩ := m
        exact Fibre.pull q.path (ih e)
    exact Fibre.pull h (Fibre.cost j (Fibre.carry d (br true::r)))

theorem armLive (law : Laws v) (g : Arm v p M u c i x) : Live x := by
  unfold Arm at g
  split at g
  · obtain ⟨_,q,e⟩ := g
    exact (Fibre.terminal e).up q.path
  · obtain ⟨_,q,e⟩ := g
    exact (nodeLive law e).up q.path

def Next (x a b : Tree) :=
  arms (scan x).2=some (a,b) ∧
  ∀ y, Path x y → ∃ d e, arms (scan y).2=some (d,e) ∧ Path a d ∧ Path b e

theorem stuck {r s : List Tree} (h : Live a) (k : 8∉ids) (g : Look.Hinge r ids)
    (o : Detach.Both r (ids++[8]) []) (f : Rel r s) (b : Tree) :
    (scan (duo a b s)).1=ids ∧ Next (duo a b s) a b := by
  have t := Fibre.held k g o f a b
  refine ⟨by rw [t],by simp [t,arms,h.wide],?_⟩
  intro y u
  obtain ⟨_,_,_,rfl,i,j,l⟩ := Fibre.pair h u
  exact ⟨_,_,by simp [Fibre.held k g o (Cone.compose f l),arms,(h.down i).wide],i,j⟩

theorem noEight (g : Node v p M u c ids x) : 8∉ids := by
  obtain ⟨_,_,_,_,_,t,_⟩ := g
  exact t.2.2.2.2

theorem inspect (law : Laws v) (g : Node v p M u c ids x) (h : Path x y) :
    (scan y).1=ids ∧ (arms (scan y).2=none ∨
      ∃ (br : Bool → Tree) (d : Bool → Tree), Next y (d false) (d true) ∧
        ∀ i, Arm v p M u c i (br i) ∧ Path (br i) (d i)) := by
  obtain ⟨br,r,j,o,b,f⟩ := focus law g
  rcases j.1.current h with a|⟨w,u,t,k⟩
  · have l := armLive law (f false)
    obtain ⟨d,e,s,rfl,i,j,m⟩ := Fibre.pair l a
    obtain ⟨p,q⟩ := stuck (l.down i) (noEight g) b o m e
    refine ⟨p,.inr ⟨br,(fun v => bif v then e else d),q,?_⟩⟩
    intro bit
    cases bit;exact ⟨f _,i⟩;exact ⟨f _,j⟩
  · exact ⟨k.1.trans (t.eq_of_length_le u.length_le),.inl k.2.1⟩

#print axioms Relay.SignalPath.nodeLive
#print axioms Relay.SignalPath.armLive
#print axioms Relay.SignalPath.stuck
#print axioms Relay.SignalPath.inspect
end Relay.SignalPath
