import RelayMaximal
import F50Backwards
import F50Recall

/- Immobile outer application of the actual 50-row bank under innermost
   waves. A live occurrence in the program suffices, even on empty input. -/
namespace Fixed50.InnerProof
open Bare Bare.Tree Free Relay OutputGuard Input Physical
open LeftmostH (Step ar)
open BeaconInner (rounds Busy infinite moving)
open Inner (pi)
open Fixed50.Placement (Initial)
open Relay.InnerAudit (Plain Protected Blocked steps zero guard two hard written terminal bottom filled top atom)
open Relay.Preserve (leaf make bb cat copies cons gg nil)
open Relay.Compile (marks save)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {x y : Tree} {i j : Nat}

theorem plain (h : Initial x) : Markers.plain x := by
  cases x with
  | S => trivial
  | app a b => exact fun i e => h.2.2.2 i e

theorem origin (h : Initial x) : Plain x := by
  induction x with
  | S => trivial
  | app a b i j => exact ⟨plain h,i h.1,j h.2.1⟩

theorem protectedRounds (s : Protected x) (g : Markers.safe x) (h : Initial x) (n : Nat) :
    Plain (rounds x n) := by
  induction s with
  | fixed e => rw [e _ (steps _ _)];exact origin h
  | neutral b => exact zero (Fibre.inert g b (steps _ _))
  | pair f _ _ i j =>
    have p := Markers.forever (steps _ n) g (plain h)
    rw [f.rounds] at p ⊢
    exact ⟨p,i g.1 h.1,j g.2.1 h.2.1⟩

theorem refuse (g : Plain x) (k : Backwards.Kept x) (h : Early.Seek x y) :
    Look.arms (Look.scan y).2=none := by
  cases t : Look.arms (Look.scan y).2 with
  | none => rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨_,i,j⟩ := Backwards.original h k t
    exact (g.absent j i).elim

theorem ask (i : Line) (j : Nat) : Protected (question i j) := by
  unfold question
  split
  · exact .fixed (make bb (cat.mpr ⟨copies bb _,cons.mpr ⟨gg,cons.mpr ⟨bb,nil⟩⟩⟩))
  · exact guard _

theorem label (i : Line) : Protected (stamp i (pen i)) := by
  have t : Protected (if i.tag ∈ marks then app (app S (pen i)) (Boot.marker i.tag)
      else pen i) := by
    have q := Protected.fixed (Integrity.fixedPen i)
    split
    · exact two q (hard (Lock.one (Boot.rigid i.tag)))
    · exact q
  unfold stamp
  cases i.note with
  | none => exact t
  | some b => exact two t (hard (Lock.one (Lock.hk b)))

theorem controllerSafe (r : List Line) : Protected (program r) := by
  induction r with
  | nil => exact .pair (.inr (.core (.nil _))) terminal (hard (Lock.one (Lock.hk false)))
  | cons i r ih => exact written (ask i _) (label i) ih

theorem busy (r : List Line) : Busy (program r) := by
  induction r with
  | nil => exact .l (.core (.nil _))
  | cons i r ih =>
    have k : Busy (I (program r) [T]) := .l (.r (.r ih))
    have s : Busy (save (program r)) := .r (.r (.r k))
    exact .l (.r (.r (.r s)))

theorem lock :
    Busy (app (app S (BinaryShell.program controller)) (Boot.marker 0)) :=
  .l (.r (.r (.r (.r (busy rows)))))

theorem boot (w : Word) : Protected (seed w) := by
  have e := controllerSafe rows
  exact .pair (.inr lock) (two (top e) (hard (Lock.one (Boot.rigid 0))))
    (two atom (filled (Recall.protectedData w) (bottom e)))

theorem noTag (w : Word) (i : Nat) :
    Plain (rounds (seed w) i) :=
  protectedRounds (boot w) (Guard.ownerSafe w) (Fixed50.Origin.owner_seed w) i

theorem avoids (w : Word) (i : Nat) :
    ¬Beacon.On (rounds (seed w) i) ∧ pi (rounds (seed w) i) ≠ none := by
  let d := load (data w) (Orientation.bottom controller)
  let p := BinaryShell.program controller
  have f : Blocked (app (app S p) (Boot.marker 0)) := .inr lock
  have g : Blocked (app S p) := .inl (Nat.lt_succ_self 1)
  have h : Blocked S := .inl (by decide)
  have l : ∀ i, Busy (rounds (seed w) i) := by
    intro j
    induction j with
    | zero => exact .l lock
    | succ j ih => exact (infinite ih).2
  refine ⟨?_,(infinite (l i)).1⟩
  change ¬Beacon.On (rounds (app (app (app S p) (Boot.marker 0)) (BinaryShell.data d)) i)
  rw [f.rounds,g.rounds,h.rounds,leaf _ (steps S i)]
  change Beacon.flag ∉ [rounds (BinaryShell.data d) i]
  intro e
  have z := (Beacon.rigid (steps (BinaryShell.data d) i)).mpr (List.mem_singleton.mp e).symm
  cases z

#print axioms Fixed50.InnerProof.protectedRounds
#print axioms Fixed50.InnerProof.refuse
#print axioms Fixed50.InnerProof.label
#print axioms Fixed50.InnerProof.controllerSafe
#print axioms Fixed50.InnerProof.busy
#print axioms Fixed50.InnerProof.boot
#print axioms Fixed50.InnerProof.noTag
#print axioms Fixed50.InnerProof.avoids
end Fixed50.InnerProof
