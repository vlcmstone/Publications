import RelayBlockedHead

/- Syntax of Relay and Balanced. The only required activity is the
   persistent J inside the first operand of boot, under the program. -/
namespace Relay.InnerAudit
open Bare Bare.Tree Free
open LeftmostH (Step ar)
open BeaconInner (rounds Busy infinite moving)
open Inner (pi)
open Blocks (Version)
open Placement (Initial)
open Fibre (Blank)
open _root_.Relay.Preserve (Rigid)
open Search (Bits)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {v : Version} {x y z a b d t : Tree} {i j : Nat}

open Input Compile Rows OutputGuard
open _root_.Relay.Preserve (aa bb gg tee eff leaf make copies cat cons nil bank Fixed)
variable {l : List Tree} {r w : Bits}

theorem atom : Protected S := .fixed leaf
theorem up (h : Protected x) : Protected (U x) :=
  .pair (.inl (by decide)) atom h
theorem two (h : Protected x) (g : Protected y) : Protected (app (U x) y) :=
  .pair (.inl (show ar (U x) < 2 from Nat.lt_succ_self 1)) (up h) g

theorem hard (h : Lock.hard x) : Protected x := by
  apply Protected.fixed
  intro t p
  cases p with
  | nil => rfl
  | more e => exact (h.1 _ e).elim

theorem guard (w : Bits) : Protected (probe w) := by
  induction w with
  | nil => exact .fixed aa
  | cons b r ih =>
    cases b
    · exact two ih (.fixed tee)
    · exact two (up ih) (.fixed eff)

theorem ask (i : Row) (j : Nat) : Protected (question i j) := by
  unfold question
  split
  · exact .fixed (make bb (cat.mpr ⟨copies bb _,cons.mpr ⟨gg,cons.mpr ⟨bb,nil⟩⟩⟩))
  · exact guard _

theorem label (i : Row) : Protected (stamp i (pen v i)) := by
  have t : Protected (if i.tag ∈ marks then app (app S (pen v i)) (Boot.marker i.tag)
      else pen v i) := by
    have q := Protected.fixed (Attribution.fixedPen v i)
    split
    · exact two q (hard (Lock.one (Boot.rigid i.tag)))
    · exact q
  unfold stamp
  cases i.note with
  | none => exact t
  | some b => exact two t (hard (Lock.one (Lock.hk b)))

theorem written (e : Protected x) (f : Protected y) (g : Protected z) :
    Protected (Compile.line x y z) := by
  have t : Protected T := .fixed tee
  have a : Protected (save z) := two (up t) (up (up (two (up g) t)))
  have b : Protected (app Orientation.W (U (U y))) :=
    two (up (up atom)) (up (up f))
  exact two (up (two (up (two (up (two (up (two (up e) b)) atom)) t)) a)) atom

theorem terminal : Protected J := by
  apply Protected.neutral
  simp [J,OutputGuard.M,F,T,Blank,Boot.key]

theorem controllerSafe (v : Version) (r : List Row) : Protected (program v r) := by
  induction r with
  | nil => exact .pair (.inr (.core (.nil _))) terminal (hard (Lock.one (Lock.hk false)))
  | cons i r ih => exact written (ask i _) (label i) ih

theorem busy (v : Version) (r : List Row) : Busy (program v r) := by
  induction r with
  | nil => exact .l (.core (.nil _))
  | cons i r ih =>
    have k : Busy (I (program v r) [T]) := .l (.r (.r ih))
    have s : Busy (save (program v r)) := .r (.r (.r k))
    exact .l (.r (.r (.r s)))

theorem bottom (e : Protected x) : Protected (Orientation.bottom x) := by
  have h : Protected (app Orientation.W S) := two (up (up atom)) atom
  exact two h (up (two (two atom e) (up h)))

theorem filled (h : Fixed l) (g : Protected x) : Protected (load l x) := by
  induction l with
  | nil => exact g
  | cons a r ih =>
    obtain ⟨i,j⟩ := cons.mp h
    exact two (up (up (.fixed i))) (two atom (up (ih j)))

theorem top (e : Protected x) : Protected (BinaryShell.program x) :=
  two (up (.fixed aa)) (two atom (up e))

theorem lock (v : Version) :
    Busy (app (app S (BinaryShell.program (controller v))) (Boot.marker 0)) :=
  .l (.r (.r (.r (.r (busy v rows)))))

theorem boot (v : Version) (r w : Bits) : Protected (machine v r w) := by
  have e := controllerSafe v rows
  exact .pair (.inr (lock v)) (two (top e) (hard (Lock.one (Boot.rigid 0))))
    (two atom (filled (bank v r w) (bottom e)))

theorem noTag (v : Version) (r w : Bits) (i : Nat) :
    Plain (rounds (machine v r w) i) :=
  (boot v r w).safe (Markers.Guard.physical v _ _ (.nil _)) (Origin.initial _ _ _) i

theorem avoids (v : Version) (r w : Bits) (i : Nat) :
    ¬Beacon.On (rounds (machine v r w) i) ∧ pi (rounds (machine v r w) i) ≠ none := by
  let d := load (data v r w) (Orientation.bottom (controller v))
  let p := BinaryShell.program (controller v)
  have f : Blocked (app (app S p) (Boot.marker 0)) := .inr (lock v)
  have g : Blocked (app S p) := .inl (Nat.lt_succ_self 1)
  have h : Blocked S := .inl (by decide)
  have l : ∀ i, Busy (rounds (machine v r w) i) := by
    intro j
    induction j with
    | zero => exact .l (lock v)
    | succ j ih => exact (infinite ih).2
  refine ⟨?_,(infinite (l i)).1⟩
  change ¬Beacon.On (rounds (app (app (app S p) (Boot.marker 0)) (BinaryShell.data d)) i)
  rw [f.rounds,g.rounds,h.rounds,leaf _ (steps S i)]
  change Beacon.flag ∉ [rounds (BinaryShell.data d) i]
  intro e
  have z := (Beacon.rigid (steps (BinaryShell.data d) i)).mpr (List.mem_singleton.mp e).symm
  cases z

#print axioms Relay.InnerAudit.label
#print axioms Relay.InnerAudit.controllerSafe
#print axioms Relay.InnerAudit.busy
#print axioms Relay.InnerAudit.boot
#print axioms Relay.InnerAudit.noTag
#print axioms Relay.InnerAudit.avoids
end Relay.InnerAudit
