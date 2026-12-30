import RelayFreshArrange

/- Change just one occurrence of an exposed pair. The unchanged side is
   literally the same tree even if both arms happened to be equal. -/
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
open Look (walk Label terminal)
variable {s : Bits}

def side (p : Fin n) (c : Tape.Cfg n) (x : Tree) (s : Bits) : Option (Label n) :=
  match spot p c x with
  | none => none
  | some (.inl w) => terminal c w s
  | some (.inr d) => walk p s d x

theorem atSide (h : Mount x a b r) (i : Bool) (s : Bits) :
    walk p (i::s) c x=side p c (bif i then b else a) s := by
  rw [walk,h.read];rfl

theorem Pair.pick (h : Pair v p M u c x a b r) (i : Bool) :
    Wing v p M u c i (bif i then b else a) ∧ Fixed v p M u (bif i then b else a) := by
  obtain ⟨_,_,a,b,g,k⟩ := h
  cases i
  · exact ⟨a,g⟩
  · exact ⟨b,k⟩

theorem Pair.replace (h : Pair v p M u c x a b r)
    (d : Path (bif i then b else a) y) (f : Fixed v p M u y) :
    ∃ z, Path x z ∧ Fixed v p M u z ∧
      (∀ s, walk p (i::s) c z=side p c y s) ∧
      ∀ j, j≠i → ∀ s, walk p (j::s) c x=walk p (j::s) c z := by
  obtain ⟨m,w,_,_,l,q⟩ := h
  cases i
  · obtain ⟨g,j⟩ := m.change d (.nil _)
    refine ⟨_,j,Fixed.build (w.down j) g f.2 q.2,atSide g false,?_⟩
    intro bit e s
    cases bit
    · contradiction
    · rw [atSide m,atSide g];rfl
  · obtain ⟨g,j⟩ := m.change (.nil _) d
    refine ⟨_,j,Fixed.build (w.down j) g l.2 f.2,atSide g true,?_⟩
    intro bit e s
    cases bit
    · rw [atSide m,atSide g];rfl
    · contradiction

theorem atZero : side p c x []=none ↔ spot p c x=none := by
  unfold side
  cases spot p c x with
  | none => simp
  | some z => cases z <;> simp [terminal,walk]

theorem addHere (law : Laws v) (g : Wing v p M u c i x) (q : Fixed v p M u x)
    (d : side p c x []=none) :
    ∃ y e, Path x y ∧ Fixed v p M u y ∧ side p c y []=some e ∧
      ∀ r : Bits, r≠[] → side p c x r=side p c y r := by
  have off := atZero.mp d
  obtain ⟨y,e,f,k,t,m⟩ := g.wake law q off
  cases e with
  | inl w =>
    refine ⟨y,(c,some w),f,k,by simp [side,t,terminal],?_⟩
    intro r j
    simp [side,t,off,terminal,j]
  | inr b =>
    refine ⟨y,(b,none),f,k,by simp [side,t,walk],?_⟩
    rintro (_|⟨j,r⟩) n
    · contradiction
    · simp [side,off,t,walk,m]

#print axioms Relay.Fresh.atSide
#print axioms Relay.Fresh.Pair.pick
#print axioms Relay.Fresh.Pair.replace
#print axioms Relay.Fresh.atZero
#print axioms Relay.Fresh.addHere
end Relay.Fresh
