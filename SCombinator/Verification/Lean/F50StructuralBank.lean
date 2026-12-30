import F50Requests
import F50Simulation

/- Both parts of the law live on the literal packer. No invoice or
   precomputed per-action result is assumed. -/
namespace Fixed50.Reserves
open Bare Bare.Tree Relay Input Physical Boundaries
open Machine (Eval)
open Segment (Seg)
open Digits (Skip)
open Packets (a b Packet pack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem layout (p : Phase) (e : Action) (h : WideEnough e) :
    ∃ x y, addition p e=x++y ∧ Index e.dest 0 rows x ∧ Span p e 0 y := by
  let g := guards e.dest 0 0 rows
  have fee : due 0 (plan p e) := by
    cases plan p e with
    | nil => rfl
    | cons => exact Nat.zero_le _
  have f : Sheet (g.1 ++ (List.range 5).map (stepPacket p e g.2)) (addition p e) :=
    packed fee
  obtain ⟨x,v,q,a0,a1⟩ := f.split
  rw [List.range_eq_range'] at a1
  obtain ⟨u,y,rfl,b0,b1⟩ := columns p e g.2 h (by decide : 0+5=5) a1
  rw [← List.append_assoc] at q
  exact ⟨x++u,y,q,table a0 b0 (Nat.zero_add _),b1⟩

theorem layer (p : Phase) (e : Action) (f : WideEnough e) : Layer p e := by
  obtain ⟨x,y,h,g,c⟩ := layout p e f
  have k (j : Nat) (m : j<5) : Reach y (off e.dest j)
      (rows.length+off p j) (changeAt (e.edit j)) := by
    have q := c.2 j (Nat.zero_le _) m
    change Reach y (off e.dest j-0) _ _ at q
    exact q
  rw [Layer,h]
  constructor
  · intro j m
    have z : Skip x rows.length := by simpa only [Nat.zero_add] using g.1
    exact (k j m).before z
  intro a i t d v
  have q := g.2.2 d
  have k0 := early d v
  have k1 : i ∈ rows := by rw [d]; simp
  rw [Nat.zero_add,Present] at q
  dsimp only
  rw [position d]
  split at q <;> rename_i b
  · rw [ite_eq_left b]
    exact submit v k0 q (k _ (laneBound k1)) k1
  · rw [ite_eq_right b]
    exact reject v k0 (q.after _)

theorem allLayers : Finite := fun i h e k => layer i.phase e (room h k)

theorem laws : Simulation.Laws :=
  ⟨reads (Initial.init (@initialQuestions)) allLayers,writes⟩

#print axioms Fixed50.Reserves.layout
#print axioms Fixed50.Reserves.layer
#print axioms Fixed50.Reserves.allLayers
#print axioms Fixed50.Reserves.laws
end Fixed50.Reserves
