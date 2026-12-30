import F50AlarmLoops
import F50CellStates

/- The receiver which waits for a complete cell satisfies the same
   local conditions. It is allowed to hold either of the two bits. -/
namespace Fixed50.CellAdapter
open Fixed50.AlarmMealy (Machine Bits Same Reached run finish)
open Fixed50.AlarmAdapter (phases Filter product Full)
open Fixed50.CellReader (Mode number fire post send)
open Fixed50.CellStream (adapt shift48)
open Relay.Schedule (digit)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem digits {u v : Bits} (e : u.map digit=v.map digit) : u=v :=
  (List.map_inj_right Relay.Numeric.digitInj).mp e

theorem back (r s : Nat) (b : Bool) (l : r<48) (k : s<48)
    (e : shift48 r b=shift48 s b) : r=s := by
  have shape (x : Nat) : x=0 ∨ x=30 ∨ x=39 ∨ (x≠0 ∧ x≠30 ∧ x≠39) := by omega
  rcases shape r with rfl|rfl|rfl|⟨a,c,d⟩ <;>
    rcases shape s with rfl|rfl|rfl|⟨f,g,h⟩ <;>
    cases b <;> simp_all [shift48] <;> omega

theorem undo {i j : Mode} {c : Nat} (e : adapt i c=adapt j c) : i=j := by
  by_cases h : c=0
  · simp [adapt,h] at e; exact e
  by_cases k : c=3
  · simp [adapt,k] at e; exact e
  simp only [adapt,ite_eq_right h,ite_eq_right k,Prod.mk.injEq] at e
  have r : fire i (decide (c=2))=fire j (decide (c=2)) := Prod.ext e.1 (digits e.2)
  apply CellStream.modeCode
  apply back _ _ (decide (c=2)) (CellReader.index _) (CellReader.index _)
  rw [CellStream.shiftEq,CellStream.shiftEq,r]

def filter : Filter Mode := ⟨adapt,CellReader.first,fun _ => rfl,fun _ => rfl,
  CellStream.forwards,fun {_ _ _} => undo⟩

theorem action (i : Mode) (w : Bits) :
    finish (phases filter) i w=post fire i w ∧
    run (phases filter) i w=(send fire i w).map digit := by
  induction w generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨p,h⟩ := ih (fire i b).1
    rw [finish,run,post,send,List.map_append]
    simp only [phases,filter,CellStream.primitive] at p h ⊢
    exact ⟨p,congrArg (List.append ((fire i b).2.map digit)) h⟩

theorem full : Full filter := by
  apply AlarmAdapter.lift
  · intro i
    obtain ⟨w,e⟩ := CellReader.reach i
    exact ⟨w,(action CellReader.first w).1.trans e⟩
  · intro i j h
    apply CellReader.separate
    intro w
    exact digits ((action i w).2.symm.trans ((h w).trans (action j w).2))

theorem aligned (q : CellStream.State) (w : Bits) :
    run (product filter) q w=CellStream.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [run,CellStream.run]
    exact congrArg (List.append (CellStream.step q b).2) (ih (CellStream.step q b).1)

end

#print axioms Fixed50.CellAdapter.digits
#print axioms Fixed50.CellAdapter.back
#print axioms Fixed50.CellAdapter.undo
#print axioms Fixed50.CellAdapter.action
#print axioms Fixed50.CellAdapter.full
#print axioms Fixed50.CellAdapter.aligned
end Fixed50.CellAdapter
