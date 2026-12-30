import RelayFreshGuide

/- A representative fixed by lookahead can expose its next pair
   without adding any address. The two sides can then be edited separately. -/
namespace Relay.Fresh
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms spot)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r : List Tree}
open Early (Clear Later Mount Promise Patch Seek Child)
open Look (walk)

def Fixed (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (x : Tree) :=
  Promise (Child v p M u) x ∧ Patch x x

theorem form (q : Patch x y) :
    (∃ z, Seek y z ∧ arms (scan z).2=none) ∨
    ∃ a b r, Mount y a b r ∧ Patch a a ∧ Patch b b := by
  cases q with
  | still f h => exact .inl ⟨_,f,h⟩
  | split _ _ m q e => exact .inr ⟨_,_,_,(m.change q.path e.path).1,q.settled,e.settled⟩

theorem blocked (e : Seek x y) (h : arms (scan y).2=none) : arms (scan x).2=none := by
  cases e with
  | stop => exact h
  | more d => rw [d.1];rfl

theorem Wing.wake (law : Laws v) (g : Wing v p M u c i x) (q : Fixed v p M u x)
    (d : spot p c x=none) :
    ∃ y e, Path x y ∧ Fixed v p M u y ∧ spot p c y=some e ∧ arms (scan y).2=none := by
  rcases form q.2 with ⟨y,f,k⟩|⟨_,_,_,m,_⟩
  · obtain ⟨_,a⟩ := g.ready law f.path f.last
    exact ⟨_,_,f.path,⟨q.1.down f.path,.still (.stop f.last) k⟩,a,k⟩
  · obtain ⟨_,a⟩ := g.ready law (.nil _) (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩)))
    rw [d] at a;contradiction

theorem Fixed.build (q : Promise (Child v p M u) x) (m : Mount x a b r)
    (f : Patch a a) (g : Patch b b) : Fixed v p M u x := by
  refine ⟨q,?_⟩
  have t := Patch.split q.1 (.stop (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩)))) m f g
  exact m.1.symm ▸ t

theorem Fixed.parts (law : Laws v) (q : Promise (Child v p M u) x) (m : Mount x a b r) :
    Promise (Child v p M u) a ∧ Promise (Child v p M u) b := by
  obtain ⟨_,_,g,j⟩ := q.2 _ (.nil _) _ _ m.read
  exact ⟨Early.next law g,Early.next law j⟩

def Pair (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (c : Tape.Cfg n)
    (x a b : Tree) (r : List Tree) :=
  Mount x a b r ∧ Promise (Child v p M u) x ∧
  Wing v p M u c false a ∧ Wing v p M u c true b ∧
  Fixed v p M u a ∧ Fixed v p M u b

theorem arrange (law : Laws v) (h : Guide v p M u c x) (q : Fixed v p M u x) :
    ∃ y a b r, Path x y ∧ (∀ s, walk p s c x=walk p s c y) ∧ Pair v p M u c y a b r := by
  rcases form q.2 with ⟨y,f,k⟩|⟨a,b,r,m,i,j⟩
  · rcases h _ f.path f.last with ⟨_,_,_,m,_⟩|⟨_,z,a,b,r,e,m,d,t⟩
    · rw [m.read] at k;contradiction
    have w := f.path.trans (.more (headStep e) (.nil _))
    have s := q.1.down w
    obtain ⟨l,r'⟩ := Fixed.parts law s m
    refine ⟨z,a,b,r,w,?_,m,s,d.1,t.1,⟨l,d.2.2.still l⟩,⟨r',t.2.2.still r'⟩⟩
    intro u
    cases u with
    | nil => rfl
    | cons bit l =>
      cases bit <;> simp [walk,blocked f k,m.read,d.2.1,t.2.1]
  · rcases h _ (.nil _) (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩))) with
      ⟨_,_,_,k,d,t⟩|⟨w,_⟩
    · cases k.read.symm.trans m.read
      obtain ⟨l,r'⟩ := Fixed.parts law q.1 m
      exact ⟨_,_,_,_,.nil _,fun _ => rfl,m,q.1,d,t,⟨l,i⟩,⟨r',j⟩⟩
    · rw [m.read] at w;contradiction

#print axioms Relay.Fresh.form
#print axioms Relay.Fresh.Wing.wake
#print axioms Relay.Fresh.Fixed.build
#print axioms Relay.Fresh.arrange
end Relay.Fresh
