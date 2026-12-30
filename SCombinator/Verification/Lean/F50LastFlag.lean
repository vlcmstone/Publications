import F50FinalCone

/- A local alternative on the descendant language. At the outermost
   flag on the spine, look only at the shape of the adjacent request
   and three applications to the left. Never enter the clock. -/
namespace Fixed50.LastFlag
open Bare Bare.Tree Relay Free
open Beacon (On flag)
open Fixed50.Seam (Pieces inspect assemble)
open Fixed50.FinalCone (atEnd origin)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def wide : Tree → Bool
  | app (app (app _ _) _) _ => true
  | _ => false

def answer (t : Tree) : Option (List Bool) :=
  match inspect t with
  | none => none
  | some c => bif wide c.clock then some (Lock.read c.notes) else none

variable {a t z : Tree} {i : Nat} {r : List Tree} {w : List Bool}

theorem three (v : Tree) : wide v = true ↔ 3 ≤ LeftmostH.ar v := by
  match v with
  | S | app S _ | app (app S _) _ => simp [wide,LeftmostH.ar]
  | app (app (app f x) y) b =>
    simp [wide,LeftmostH.ar]

theorem sound (h : answer t = some w) : On t := by
  unfold answer at h
  cases e : inspect t with
  | none => rw [e] at h; contradiction
  | some c =>
    rw [e] at h
    cases k : wide c.clock with
    | false => simp [k] at h
    | true =>
      rw [Seam.sound e]
      exact Beacon.suffixOn ((three _).mp k) _

theorem complete (g : Beacon.Notes r w) (h : Path (atEnd z r) t) :
    answer t = some w ∧ Durable.read t = w := by
  obtain ⟨c,q,_,f⟩ := Seam.separate (FinalCone.valid g.2 z) h
  have v := (three c.clock).mpr (Seam.valid (FinalCone.valid g.2 z) q).1.wide
  have j : Lock.read c.notes = w := Seam.localRead g.1 q
  exact ⟨by simp [answer,f,v,j],(FinalCone.recover g h).2.1⟩

theorem iffOn (p : Beacon.Trace i a (atEnd z r)) (g : Beacon.Notes r w)
    (h : Path a t) : answer t = some w ↔ On t :=
  ⟨sound,fun e => (complete g ((FinalCone.illuminated p t).mp ⟨h,e⟩)).1⟩

/-- This coincidence does not hold on arbitrary trees. A live clock
    followed by the bare flag lacks even a request field. -/
theorem strict :
    ∃ t, On t ∧ answer t = none := by
  refine ⟨app OutputGuard.J flag,Beacon.suffixOn Fibre.never.wide [],?_⟩
  rfl

#print axioms Fixed50.LastFlag.three
#print axioms Fixed50.LastFlag.sound
#print axioms Fixed50.LastFlag.complete
#print axioms Fixed50.LastFlag.iffOn
#print axioms Fixed50.LastFlag.strict
end Fixed50.LastFlag
