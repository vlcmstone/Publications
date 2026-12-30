import RelayAttribution
import RelayViews

/- A visible 8 gives a real fork in a predecessor. The independent
   developments start there. No lifting from an arbitrary later term. -/
namespace Relay.Bifurcate
open Bare Bare.Tree Compile Free Rows
open Birth (Fired)
open Projection (PartOf)
open LeftmostH (Step)
open Blocks (Version)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {a b c x y r t : Tree} {i : Nat} {f : Tree}

inductive Frame : (Tree → Tree) → Prop where
  | hole : Frame id
  | left {E} (t) : Frame E → Frame (fun z => E z ⊛ t)
  | right {E} (t) : Frame E → Frame (fun z => t ⊛ E z)

theorem Frame.step {E} (e : Frame E) (d : Step a b) : Step (E a) (E b) := by
  induction e with
  | hole => exact d
  | left t _ ih => exact .left t ih
  | right t _ ih => exact .right t ih
theorem Frame.path {E} (e : Frame E) (d : Path a b) : Path (E a) (E b) := by
  induction d with
  | nil => exact .nil _
  | more h _ ih => exact .more (e.step h) ih
theorem Frame.injective {E} (e : Frame E) : Function.Injective E := by
  induction e with
  | hole => exact Function.injective_id
  | left _ _ ih => exact fun _ _ h => ih (app.inj h).1
  | right _ _ ih => exact fun _ _ h => ih (app.inj h).2

def before (i : Nat) (f x : Tree) := S ⊛ f ⊛ Boot.marker i ⊛ x
def opened (i : Nat) (f x : Tree) := f ⊛ x ⊛ Boot.tail i x
theorem factor (h : Fired i f x b c) :
    ∃ E, Frame E ∧ b=E (before i f x) ∧ c=E (opened i f x) := by
  induction h with
  | here => exact ⟨id,.hole,rfl,rfl⟩
  | left z _ ih =>
    obtain ⟨E,k,rfl,rfl⟩ := ih
    exact ⟨_,.left z k,rfl,rfl⟩
  | right z _ ih =>
    obtain ⟨E,k,rfl,rfl⟩ := ih
    exact ⟨_,.right z k,rfl,rfl⟩

def choice (i : Bool) : Action := ⟨.dec,.keep,.keep,.keep,bif i then .high else .low,.keep⟩
def fork : Row := ⟨8,.fork,4,[choice false,choice true],0,none,0⟩
theorem present : fork ∈ rows :=
  List.mem_of_getElem? (i:=17) (by rfl)
def arm (v : Version) (i : Bool) (x : Tree) := Packets.writer v .fork (choice i) ⊛ x
def pair (E : Tree → Tree) (a b k : Tree) := E (a ⊛ b ⊛ k)

theorem split (v : Version) {E} (e : Frame E) (x : Tree) :
    Step (E (opened 8 (pen v fork) x))
      (pair E (arm v false x) (arm v true x) (Boot.tail 8 x)) :=
  e.step (.left _ (.here _ _ _))

theorem square {E} (e : Frame E) (k : Tree) {a' b' : Tree} (p : Path a a') (q : Path b b') :
    (Path (pair E a b k) (pair E a' b k) ∧ Path (pair E a' b k) (pair E a' b' k)) ∧
    (Path (pair E a b k) (pair E a b' k) ∧ Path (pair E a b' k) (pair E a' b' k)) := by
  obtain ⟨⟨u,z⟩,⟨f,g⟩⟩ := Views.orders p q
  exact ⟨⟨e.path (u.pair (.nil k)),e.path (z.pair (.nil k))⟩,
    ⟨e.path (f.pair (.nil k)),e.path (g.pair (.nil k))⟩⟩

theorem excluded {x y : Tree} (d : Path x y) (n : Markers.note (Boot.tail 8 y) = some 8) :
    ∀ q z, ¬Path (ReadoutH.miss q z) x := by
  intro q z h
  have p := Path.pair (.nil (Boot.marker 8)) (h.trans d)
  have f : Markers.note (Boot.tail 8 y) = .none :=
    Markers.none (fun j => Markers.bad 8 j q z p)
  rw [n] at f
  contradiction

theorem physical (v : Version) (rom input : List Bool) (p : Path (machine v rom input) t)
    (u : PartOf t a) (n : Markers.note a = some 8) :
    ∃ (E : Tree → Tree) (x y : Tree), Frame E ∧ Function.Injective E ∧
      Path (machine v rom input) (E (before 8 (pen v fork) x)) ∧
      Step (E (before 8 (pen v fork) x)) (E (opened 8 (pen v fork) x)) ∧
      Path (E (opened 8 (pen v fork) x)) t ∧
      a=Boot.tail 8 y ∧ Path x y ∧ (∀ q z, ¬Path (ReadoutH.miss q z) x) ∧
      ∀ l r, Path (arm v false x) l → Path (arm v true x) r →
        Path (E (opened 8 (pen v fork) x)) (pair E l r a) := by
  obtain ⟨_,j,_,_,one,b,c,x,y,h,d,z,g,rfl,q⟩ := Attribution.physical v rom input p u n
  obtain rfl : fork=j := one _ present rfl
  obtain ⟨E,e,rfl,rfl⟩ := factor d
  refine ⟨E,x,y,e,e.injective,h,z,g,rfl,q,excluded q n,?_⟩
  intro l r k m
  exact .more (split v e x) (e.path ((k.pair m).pair (Path.pair (.nil _) q)))

#print axioms Relay.Bifurcate.factor
#print axioms Relay.Bifurcate.present
#print axioms Relay.Bifurcate.split
#print axioms Relay.Bifurcate.square
#print axioms Relay.Bifurcate.excluded
#print axioms Relay.Bifurcate.physical
end Relay.Bifurcate
