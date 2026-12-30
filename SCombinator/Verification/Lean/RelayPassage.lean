import RelayVeilMachine
import RelayHeld

/- Each internal position records the observed prefix, including all
   argument-wise developments at that position. The endpoint is open. -/
namespace Relay.SignalPath
open Bare Bare.Tree Free Contract
open Growth (LargePath)
open Blocks (Version)
open Placement (Initial)
open Look (scan arms)
open Search (Bits)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Version} {a b d x y z t : Tree} {i j k : Nat} {s r l : List Tree}
  {p q w ids : List Nat} {out : Bits}

def Hidden (ids : List Nat) (x : Tree) :=
  (scan x).1=ids ∧ arms (scan x).2=none ∧ ¬Beacon.On x

inductive Tour : List Nat → List Nat → Tree → Tree → Prop where
  | nil (p : List Nat) (x : Tree) : Tour p p x x
  | go {p w q : List Nat} {x y z : Tree} : H x=some y → p <+: w →
      (∀ a, Rel (args x []) (args a []) → Hidden p a) →
      Tour w q y z → Tour p q x z

theorem Tour.join (h : Tour p w x y) (g : Tour w q y z) : Tour p q x z := by
  induction h with
  | nil => exact g
  | go e a b _ ih => exact .go e a b (ih g)

theorem Tour.order (h : Tour p q x y) : p <+: q := by
  induction h with
  | nil => exact List.prefix_refl _
  | go _ a _ _ ih => exact a.trans ih

theorem Tour.path (h : Tour p q x y) : Path x y := by
  induction h with
  | nil => exact .nil _
  | go e _ _ _ ih => exact .more (headStep e) ih

def PartialView (p q : List Nat) (x : Tree) :=
  ∃ w, p <+: w ∧ w <+: q ∧ Hidden w x

theorem Tour.current (h : Tour p q x y) (g : Path x z) :
    Path y z ∨ PartialView p q z := by
  induction h with
  | nil => exact .inl g
  | go e a b h ih =>
    rcases Cone.splitPath g with r|⟨_,i,d⟩
    · exact .inr ⟨_,List.prefix_refl _,a.trans h.order,b _ r⟩
    · rw [e] at i; cases i
      rcases ih d with u|⟨_,m,l,f⟩
      · exact .inl u
      · exact .inr ⟨_,a.trans m,l,f⟩

theorem Tour.progress (h : Tour p q x y) (g : Path x z) :
    Path y z ∨ ∃ w, p <+: w ∧ w <+: q ∧ Hidden w z ∧
      ∀ t, Path z t → Path y t ∨ PartialView w q t := by
  induction h with
  | nil => exact .inl g
  | go e a b h ih =>
    rcases Cone.splitPath g with r|⟨_,i,d⟩
    · exact .inr ⟨_,List.prefix_refl _,a.trans h.order,b _ r,fun _ f =>
        (Tour.go e a b h).current (g.trans f)⟩
    · rw [e] at i; cases i
      rcases ih d with u|⟨_,m,l,f,k⟩
      · exact .inl u
      · exact .inr ⟨_,a.trans m,l,f,k⟩

theorem strip {u : List Tree} (g : Rel (r++l) u) :
    ∃ s t, u=s++t ∧ Rel r s ∧ Rel l t := by
  induction r generalizing u with
  | nil => exact ⟨[],_,rfl,.nil,g⟩
  | cons a r ih =>
    cases g with
    | cons h j =>
      obtain ⟨s,t,rfl,k,d⟩ := ih j
      exact ⟨_::s,t,rfl,.cons h k,d⟩

theorem split (g : Rel (args (chain x l) []) (args y [])) :
    ∃ z t, y=chain z t ∧ Rel (args x []) (args z []) ∧ Rel l t := by
  rw [Forest.col,← List.nil_append l,BinaryShell.argCat] at g
  obtain ⟨s,t,h,k,d⟩ := strip g
  have b : chain S (args y [])=y := Contract.build y []
  rw [h,← Growth.cat] at b
  refine ⟨_,_,b.symm,?_,d⟩
  rw [argsChain,List.append_nil]
  exact k

#print axioms Relay.SignalPath.Tour.join
#print axioms Relay.SignalPath.Tour.path
#print axioms Relay.SignalPath.Tour.progress
#print axioms Relay.SignalPath.split
end Relay.SignalPath
