import RelayMachine

namespace Relay.Ledger
open Bare Bare.Tree Input Contract Growth Drive Engine Stacks Rows
open Compile (pen marks stamp)
open Blocks (Version)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {h x y z p : Tree} {v : Version} {l : List Tree} {w : List Bool}
def selected (v : Version) (i : Row) :=
  match i.edges with
  | [] => A
  | u::_ => Packets.writer v i.pc u
def marked (i : Row) (h : Tree) :=
  if i.tag ∈ marks then S ⊛ h ⊛ Boot.marker i.tag else h
def response (p x : Tree) (b : Bool) := bif b then rho p x else t x
def word (i : Row) (b : Bool) (w : List Bool) :=
  bif b then (match i.note with | none => w | some j => w++[j]) else w

theorem rhs (a : Big x) (g : Big p) (b : Bool) : Big (response p x b) := by
  cases b
  · exact bt a
  · exact br g a
theorem broadPen (v : Version) (i : Row) : Big (pen v i) := by
  refine ⟨Fabric.pencil v i,?_⟩
  unfold pen
  split
  · exact Engine.base.2
  · exact Fabric.written _ _ _
  · simp
theorem broadStamp (v : Version) (i : Row) : Big (stamp i (pen v i)) := by
  refine ⟨Fabric.stampOK _ (broadPen v i).1,?_⟩
  unfold stamp
  cases i.note with
  | none =>
    change marked i (pen v i) ≠ S
    unfold marked
    split
    · simp
    · exact (broadPen v i).2
  | some b => intro e; cases e

theorem detach (h k : Tree) (a : Big x) (g : Well.OK k) :
    Runs (S ⊛ h ⊛ k ⊛ x) (h ⊛ x) := by
  refine ⟨1,[k ⊛ x],Well.cons.mpr ⟨(extend g a).1,Well.empty⟩,?_⟩
  exact .go rfl (Start.wide (s:=S ⊛ h ⊛ k ⊛ x) a.2) (.nil _)
theorem marker (i : Row) (h : Tree) (a : Big x) :
    Runs (marked i h ⊛ x) (h ⊛ x) := by
  unfold marked
  split
  · exact detach _ _ a (Well.mark _)
  · exact .refl _
theorem splitPen (v : Version) (i : Row) (a : Big x) :
    Runs (pen v i ⊛ x) (selected v i ⊛ x) := by
  unfold pen selected
  cases i.edges with
  | nil => exact .refl _
  | cons u us =>
    cases us with
    | nil => exact .refl _
    | cons j js => exact detach _ _ a (Fabric.write v i.pc j)

theorem note (i : Row) (b : Bool) (h y p x : Tree)
    (f : Big (ret y (response p x b))) (g : Beacon.Notes l w) :
    ∃ n r, Beacon.Notes r (word i b w) ∧
      LargePath 2 n (chain (stamp i h ⊛ ret y (response p x b)) l)
        (chain (marked i h ⊛ ret y (response p x b)) r) := by
  cases k : i.note with
  | none =>
    have j : stamp i h = marked i h := by simp [stamp,marked,k]
    have a : word i b w = w := by cases b <;> simp [word,k]
    rw [j,a]
    exact ⟨0,l,g,.nil _⟩
  | some c =>
    have j : stamp i h = S ⊛ marked i h ⊛ Lock.tag c := by simp [stamp,marked,k]
    rw [j]
    have a : Beacon.Notes (Lock.note c (ret y (response p x b))::l) (word i b w) := by
      cases b
      · exact .skip c y x g
      · rw [word,k]
        exact .live c y p x g
    refine ⟨1,_,a,?_⟩
    have e : LargePath 2 1 (S ⊛ marked i h ⊛ Lock.tag c ⊛ ret y (response p x b))
        (marked i h ⊛ ret y (response p x b) ⊛ Lock.note c (ret y (response p x b))) :=
      .go rfl (Start.wide (s:=S ⊛ marked i h ⊛ Lock.tag c ⊛ ret y (response p x b)) f.2) (.nil _)
    exact Drive.append e l

theorem route (v : Version) (i : Row) (b : Bool) (c : Big y) (a : Big x) (k : Big p)
    (g : Beacon.Notes l w) :
    ∃ n r, Beacon.Notes r (word i b w) ∧
      LargePath 2 n (chain (stamp i (pen v i) ⊛ ret y (response p x b)) l)
        (chain (selected v i ⊛ ret y (response p x b)) r) := by
  have f := bret c (rhs a k b)
  obtain ⟨_,_,u,t⟩ := note i b (pen v i) y p x f g
  obtain ⟨m,j⟩ := (marker i (pen v i) f).trans (splitPen v i f)
  obtain ⟨r,o,z⟩ := j.applyTo u
  exact ⟨_,r,o,Drive.comp t z⟩

#print axioms Relay.Ledger.detach
#print axioms Relay.Ledger.splitPen
#print axioms Relay.Ledger.note
#print axioms Relay.Ledger.route
end Relay.Ledger
