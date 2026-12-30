import RelayOccurrenceErase
import RelayFreshDoor

/- Only a hidden open cut needs a restart. In the closed case the
   search returns its original operand. A single reachable waiting cut
   is enough to rule out an open answer. -/
/- Specialization of RelayRadiusRegion to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Bare Bare.Tree Free Contract
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms)
open Fresh (Level atLevel Develop Rim Cut)
open Early (Clear Opened Mount Seek Good)
open Tagged (Restart)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids js : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r s : List Tree} {P : Tree → Prop}

def Barrier (x : Tree) :=
  ∃ y, Path x y ∧ (scan y).2≠none ∧ arms (scan y).2=none

def Surprise (x : Tree) :=
  (scan x).2=none ∧ ¬ Barrier x ∧ ∃ y, Path x y ∧ Opened y

structure Region (P : Tree → Prop) (x : Tree) : Prop where
  live : Live x
  descent : ∀ a s, Path x (chain a s) → Live a → Surprise (chain a s) → Restart a
  branches : ∀ y, Path x y → ∀ a b, arms (scan y).2=some (a,b) → P a ∧ P b

structure Stage (P : Tree → Prop) (t : Level) : Prop where
  active : Live t.1
  closed : ∀ x, Develop t x → Barrier x
  region : Region P (atLevel t)

theorem Barrier.up (h : Barrier y) (d : Path x y) : Barrier x := by
  obtain ⟨_,f,k⟩ := h
  exact ⟨_,d.trans f,k⟩

theorem Region.down (h : Region P x) (q : Path x y) : Region P y :=
  ⟨h.live.down q, fun _ _ f => h.descent _ _ (q.trans f), fun _ f => h.branches _ (q.trans f)⟩

theorem Stage.pull (h : Stage P t) (k : Cut x (atLevel t))
    (p : Tagged.Window x t.1 t.2) (g : Live x) : Region P x := by
  refine ⟨g,?_,?_⟩
  · intro a s m j r
    rcases p h.active a s j m with w|⟨b,e,f⟩|u
    · exact h.region.descent a s w j r
    · exact (r.2.1 ((h.closed _ f).up e)).elim
    · exact u
  · intro y f a b e
    have q := Early.Ready.stop (x:=y) (.inr (.inl ⟨a,b,e⟩))
    exact h.region.branches _ (k _ f q) a b e

theorem Stage.before (h : Stage P t) (e : Trip ids js d t) : Stage P d := by
  refine ⟨e.bound.up h.active,?_,h.pull e.strict e.bound.window (h.region.live.up e.tour.path)⟩
  intro x v
  obtain ⟨_,f,k⟩ := e.copy x v
  exact (h.closed _ k).up f

theorem Door.closed (h : Door ids t br) (j : Develop t x) :
    (scan x).2≠none ∧ arms (scan x).2=none := by
  obtain ⟨f,g,a,e,_,_,o,k,n,_⟩ := h
  obtain ⟨b,r,rfl,m,u⟩ := j
  rw [e] at m
  obtain ⟨d,y,z,rfl,_,_,_⟩ := m.three
  have v := Fibre.held n k o u (app (app S d) y) z
  change (scan (duo (app (app S d) y) z r)).2≠none ∧ arms (scan (duo (app (app S d) y) z r)).2=none
  rw [v]
  exact ⟨(by intro h;cases h),rfl⟩

theorem Door.active (h : Door ids t br) (e : Live (br false)) : Live t.1 := by
  obtain ⟨f,g,a,q,i,j,_⟩ := h
  have u := e.ap (br true)
  rw [q]
  rw [i,j] at u
  exact u.up (.more (.here _ _ _) (.nil _))

def Offspring (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (x : Tree) :=
  ∃ c i a, Arm v p M u c i (a,[]) ∧ Path a x

theorem Door.stage (law : Laws v) (e : Door ids t br)
    (j : ∀ i, Arm v p M u c i (br i,[])) : Stage (Offspring v p M u) t := by
  have h : Fresh.Door ids t br := e
  have a := (j false).live law
  have b := e.active a
  refine ⟨b,(fun _ f => ⟨_,.nil _,e.closed f⟩),b.extra _,?_,?_⟩
  · intro y s f _ k
    rcases h.shape f with d|d
    · exact ((e.closed d).1 k.1).elim
    · obtain ⟨_,_,u⟩ := (h.full a).stays _ d
      rw [k.1] at u
      contradiction
  · intro y f u v' k
    rcases h.shape f with d|d
    · rw [(e.closed d).2] at k;contradiction
    · obtain ⟨_,_,_,m,i,l,_⟩ := (h.full a).down d
      rw [m.read] at k
      cases k
      exact ⟨⟨_,_,_,j false,i⟩,⟨_,_,_,j true,l⟩⟩

theorem Node.stage (law : Laws v) (h : Node v p M u c ids t) :
    Stage (Offspring v p M u) t := by
  obtain ⟨_,_,trip,d,k⟩ := focus law h
  exact (d.stage law k).before trip

#print axioms Relay.Occurrence.Region.down
#print axioms Relay.Occurrence.Stage.pull
#print axioms Relay.Occurrence.Stage.before
#print axioms Relay.Occurrence.Door.active
#print axioms Relay.Occurrence.Door.stage
#print axioms Relay.Occurrence.Node.stage
end Relay.Occurrence
