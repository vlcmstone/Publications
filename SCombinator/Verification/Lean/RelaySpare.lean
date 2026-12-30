import RelayVeilBoot

/- A permanent supply of genuine single S steps in a detached slot.
   No identity step and no requirement of distinct unfolded sizes. -/
namespace Relay.Spare
open Bare Bare.Tree Compile Input Free
open Fibre (Live)
open LeftmostH (Step)
open Blocks (Version)
open Bifurcate (Frame)
variable {x y : Tree} {v : Version}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Reserve (t : Tree) := ∃ E, Frame E ∧ ∃ x, Live x ∧ t=E x
theorem Reserve.left (h : Reserve x) (y : Tree) : Reserve (app x y) := by
  obtain ⟨_,f,_,k,rfl⟩ := h
  exact ⟨_,.left y f,_,k,rfl⟩
theorem Reserve.right (h : Reserve y) (x : Tree) : Reserve (app x y) := by
  obtain ⟨_,f,_,k,rfl⟩ := h
  exact ⟨_,.right x f,_,k,rfl⟩
theorem Reserve.u (h : Reserve x) : Reserve (U x) := h.right S
theorem Reserve.more (h : Reserve x) : ∃ t, Step x t ∧ Reserve t := by
  obtain ⟨E,k,x,l,rfl⟩ := h
  obtain ⟨t,a,_⟩ := Fibre.peel (l 1)
  have f := Free.headStep a
  exact ⟨_,k.step f,E,k,_,l.down (.more f (.nil _)),rfl⟩

theorem Reserve.append (h : Reserve x) (l : List Tree) : Reserve (I x l) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih.u.u.left a

theorem bank (v : Version) (r : List Rows.Row) : Reserve (program v r) := by
  induction r with
  | nil =>
    have h : Reserve OutputGuard.J := ⟨id,.hole,_,Fibre.never,rfl⟩
    exact h.left Beacon.flag
  | cons i r ih =>
    have h : Reserve (save (program v r)) := (ih.append [OutputGuard.T]).u.u.right _
    rw [program,Compile.line]
    exact (h.right _).u.u.left S

theorem slot (v : Version) (d : Tree) : Reserve (BinaryShell.residue (controller v) d) := by
  have p := bank v Rows.rows
  exact ((p.u.right OutputGuard.T).left _).right _

#print axioms Relay.Spare.Reserve.more
#print axioms Relay.Spare.bank
#print axioms Relay.Spare.slot
end Relay.Spare
