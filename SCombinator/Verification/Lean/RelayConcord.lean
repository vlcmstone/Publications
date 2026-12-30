import RelayFocus
import RelayCalm
import RelayOneEdge

/- Compare both readers on one trajectory. The times of first
   visibility need not agree. At both ends of each isolated extension
   they do agree, including silence outside the requested mask. -/
namespace Relay.Focus
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}
open Ladder (Add Series)
open Canopy (Shape Extends)
open Forest (has)
variable {l q : Shape}

open Report (Room room)

theorem closedForm (h : Room v p M w q x) : Early.Patch x x := by
  have law := Canopy.certified v
  have g := (Early.global law p M (Blocks.trailer p) w).down h.path
  obtain ⟨_,_,_,t,a,b,f,d,k,_,rfl⟩ := h
  have safe := Markers.Guard.physical v _ _ f
  exact Early.paddedStage law d (by simp) g
    (Fibre.skipBoot v _ _ safe k t)

theorem chosen (h : Room v p M w q x) (s : Bits) :
    W n x s=(bif has q s then Forest.source M s (Contract.input p w) else none) := by
  rw [equal h.path (closedForm h),h.exactAt]

def SameOff (n : Nat) (s : Bits) (x y : Tree) :=
  ∀ t, t≠s → W n x t=W n y t
def Joint (n : Nat) (s : Bits) (x y : Tree) :=
  Report.SameOff n s x y ∧ SameOff n s x y

theorem middle (h : Path (seed v p M w) x) (g : Path x y) (k : Path y z)
    (a : W n x s=W n z s) : W n x s=W n y s := by
  cases b : W n x s with
  | none =>
    cases f : W n y s with
    | none => rfl
    | some e =>
      rw [b,(sound (h.trans g) f).2 _ k] at a
      contradiction
  | some e => exact ((sound h b).2 y g).symm

theorem between (h : Path (seed v p M w) x) (f : SameOff n s x z)
    (g : Path x y) (k : Path y z) : SameOff n s x y ∧ SameOff n s y z := by
  have t : SameOff n s x y := fun _ j => middle h g k (f _ j)
  exact ⟨t,fun _ j => (t _ j).symm.trans (f _ j)⟩

theorem both (h : Path (seed v p M w) x) (f : Joint n s x z)
    (g : Path x y) (k : Path y z) : Joint n s x y ∧ Joint n s y z := by
  obtain ⟨a,b⟩ := Report.between h f.1 g k
  obtain ⟨i,j⟩ := between h f.2 g k
  exact ⟨⟨a,i⟩,b,j⟩

theorem isolated (h : Room v p M w l x) (k : Add s l q) :
    ∃ z, Room v p M w q z ∧ Path x z ∧ Joint n s x z := by
  obtain ⟨z,f,a,b⟩ := Report.isolated h k
  exact ⟨z,f,a,b,fun t j => by rw [chosen h,chosen f,k.only t j]⟩

theorem fixedPath (h : Path (seed v p M w) x) :
    ∃ y, Path x y ∧ observe n y=W n x ∧
      ∀ z, Path x z → Path z y → W n z=W n x := by
  obtain ⟨_,f,a,b⟩ := material h
  exact ⟨_,f,a.symm,fun _ e d => funext (fun s => (middle h e d (congrFun b.symm s)).symm)⟩

#print axioms Relay.Focus.closedForm
#print axioms Relay.Focus.chosen
#print axioms Relay.Focus.both
#print axioms Relay.Focus.isolated
#print axioms Relay.Focus.fixedPath
end Relay.Focus
