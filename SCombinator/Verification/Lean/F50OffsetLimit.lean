import F50OffsetSeed
import F50CellAnswer
import F50CellLag

/- The two-state witness is minimal in the number of source states,
   for the standard input convention only. Not a lower bound on time,
   on the number of serialized bits, or on raw tape inputs. -/
namespace Fixed50.Offset
open Bare Relay
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem stationary {n : Nat} {T : Tape.TM n} {v : Tape.Cfg n}
    (h : T v.q v.a=none) (i : Nat) : Tape.trace T v i=v := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Tape.trace,Tape.next,h]; exact ih

theorem onOne (T : Tape.TM 1) (p : Fin 1) (x w : Word)
    (h : LogProof.Result T (Contract.input p (Standard.input x)) w) :
    w=LinearBridge.literal x ∨ w=[] := by
  let c := Contract.input p (Standard.input x)
  have a : c.a=true := by rfl'
  have r : LogProof.readTape (c.a :: c.right)=LinearBridge.literal x := by
    change LogProof.readTape (Input.raw (LinearBridge.literal x)) = _
    exact Input.readRaw _
  obtain ⟨i,u,v⟩ := h
  change T (Tape.trace T c i).q (Tape.trace T c i).a=none at u
  change LogProof.readTape ((Tape.trace T c i).a :: (Tape.trace T c i).right)=w at v
  by_cases e : T c.q c.a=none
  · rw [stationary (T:=T) (v:=c) e i] at v
    exact .inl (v.symm.trans r)
  · have k : (Tape.trace T c i).a=false := by
      have t : (Tape.trace T c i).q=c.q := Subsingleton.elim _ _
      cases d : (Tape.trace T c i).a with
      | false => rfl
      | true =>
        rw [t,d] at u
        rw [a] at e
        exact (e u).elim
    rw [k] at v
    exact .inr v.symm

def Agrees {n : Nat} (p : Fin n) (M : ROM.Machine n) (x : Word) : Prop :=
  let a := Physical.atInput p M (Standard.input x)
  ∀ i, Observable.read (Observable.state a i)=Observable.decodeBits (Observable.bits a i)

theorem oneStateOfLaws (law : Simulation.Laws) (p : Fin 1) (M : ROM.Machine 1) (x : Word) : Agrees p M x := by
  apply (CellLag.everywhere (R:=LogProof.Result (M false) (Contract.input p (Standard.input x)))
    (Result.tapeOfLaws law p M (Standard.input x) (fun _ => Iff.rfl))
    (Coverage.onColumn law M p (Standard.input x) (fun _ => Iff.rfl))).mpr
  intro w h
  rcases onOne (M false) p x w h with rfl|rfl
  · rw [LinearBridge.literal,List.length_append,LinearBridge.blockLength,
        show LinearBridge.introBits.length=26 by rfl']
    omega
  · decide

theorem oneState (p : Fin 1) (M : ROM.Machine 1) (x : Word) : Agrees p M x :=
  oneStateOfLaws Result.verified p M x

theorem minimalOfLaws (law : Simulation.Laws) {n : Nat} (p : Fin n) (M : ROM.Machine n) (x : Word)
    (h : ¬ Agrees p M x) : 2≤n := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    cases n with
    | zero => exact (h (oneStateOfLaws law p M x)).elim
    | succ n => omega

theorem minimal {n : Nat} (p : Fin n) (M : ROM.Machine n) (x : Word)
    (h : ¬ Agrees p M x) : 2≤n :=
  minimalOfLaws Result.verified p M x h

theorem sharpOfLaws (law : Simulation.Laws) (x : Word) (k : x≠[]) : ¬ Agrees 0 (Blocks.twin scanner) x := by
  obtain ⟨j,_,d⟩ := mismatchOfLaws law x k
  exact fun h => (d j (Nat.le_refl j)).2.2 (h j)

theorem sharp (x : Word) (k : x≠[]) : ¬ Agrees 0 (Blocks.twin scanner) x :=
  sharpOfLaws Result.verified x k

theorem repairedOfLaws (law : Simulation.Laws) (x : Word) :
    ∃ j, RawTime.At (inputTree x) (word x) j ∧
      ∀ i, j≤i → CellStream.decode (Observable.bits (inputTree x) i)=some (zeros x.tail) := by
  obtain ⟨j,h⟩ := realOfLaws law x
  refine ⟨j,h,?_⟩
  intro i e
  rw [← delayed x]
  exact (CellStream.atSignal h e).2.2

theorem repaired (x : Word) :
    ∃ j, RawTime.At (inputTree x) (word x) j ∧
      ∀ i, j≤i → CellStream.decode (Observable.bits (inputTree x) i)=some (zeros x.tail) :=
  repairedOfLaws Result.verified x

end

#print axioms Fixed50.Offset.stationary
#print axioms Fixed50.Offset.onOne
#print axioms Fixed50.Offset.oneState
#print axioms Fixed50.Offset.minimal
#print axioms Fixed50.Offset.sharp
#print axioms Fixed50.Offset.repaired
end Fixed50.Offset
