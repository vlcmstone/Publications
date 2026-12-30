import F50Offset
import F50RawTime

/- Both signals certify the very same raw word. The disagreement occurs
   only if the two literal adapters are applied outside their joint domain. -/
namespace Fixed50.Offset
open Bare Relay
open Fixed50.Observable (state read bits decodeBits)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem realOfLaws (law : Simulation.Laws) (x : Word) :
    ∃ j, RawTime.At (inputTree x) (word x) j :=
  RawTime.signal
    (Result.tapeOfLaws law 0 (Blocks.twin scanner) (Standard.input x) (fun _ => Iff.rfl))
    (Coverage.onColumn law (Blocks.twin scanner) 0 (Standard.input x) (fun _ => Iff.rfl))
    (six x)

theorem real (x : Word) : ∃ j, RawTime.At (inputTree x) (word x) j :=
  realOfLaws Result.verified x

theorem mismatchOfLaws (law : Simulation.Laws) (x : Word) (h : x ≠ []) :
    ∃ j, RawTime.At (inputTree x) (word x) j ∧
      ∀ i, j≤i →
        read (state (inputTree x) i)=some (zeros x.tail) ∧
        decodeBits (bits (inputTree x) i)=some (zeros x) ∧
        read (state (inputTree x) i) ≠ decodeBits (bits (inputTree x) i) := by
  obtain ⟨j,k⟩ := realOfLaws law x
  refine ⟨j,k,?_⟩
  intro i e
  obtain ⟨d,r⟩ := RawTime.decoders k i e
  rw [delayed] at d
  rw [early,Observable.online] at r
  have g := (Observable.sealed _ _).mpr r
  exact ⟨d,g,fun f => different h (Option.some.inj (d.symm.trans (f.trans g)))⟩

theorem mismatch (x : Word) (h : x ≠ []) :
    ∃ j, RawTime.At (inputTree x) (word x) j ∧
      ∀ i, j≤i →
        read (state (inputTree x) i)=some (zeros x.tail) ∧
        decodeBits (bits (inputTree x) i)=some (zeros x) ∧
        read (state (inputTree x) i) ≠ decodeBits (bits (inputTree x) i) :=
  mismatchOfLaws Result.verified x h

theorem oneBitOfLaws (law : Simulation.Laws) (b : Bool) :
    let a := inputTree [b]
    SizeH.nodes a=1402509 ∧ Physical.height a=8367 ∧
      ∃ j t, orbit a j=some t ∧ LeftmostH.iter a j=some t ∧
        BareEvent.flat t ∧ Beacon.On t ∧ Interfaces.stream t=word [b] ∧
        (word [b]).length=36 ∧ read t=some [] ∧ decodeBits (bits a j)=some [false] := by
  have n := Observable.physicalSize fileBits [b]
  rw [(sizes [b]).1,← show inputTree [b] = Result.tree fileBits [b] from rfl] at n
  dsimp only
  obtain ⟨j,k,v⟩ := mismatchOfLaws law [b] (by simp)
  have l := Nat.le_refl j
  have p := Observable.trajectory k.active j
  have g := k.after j l
  refine ⟨?_,?_,j,state (inputTree [b]) j,p.1,p.2.1,(k.once j).mpr rfl,g.1,g.2.1,
         ?_,(v j l).1,(v j l).2.1⟩
  · refine Eq.trans n.1 ?_
    rw [show ([b] : Word).length = 1 from rfl]
  · refine Eq.trans n.2 ?_
    rw [show ([b] : Word).length = 1 from rfl]
  · exact (sizes [b]).2

theorem oneBit (b : Bool) :
    let a := inputTree [b]
    SizeH.nodes a=1402509 ∧ Physical.height a=8367 ∧
      ∃ j t, orbit a j=some t ∧ LeftmostH.iter a j=some t ∧
        BareEvent.flat t ∧ Beacon.On t ∧ Interfaces.stream t=word [b] ∧
        (word [b]).length=36 ∧ read t=some [] ∧ decodeBits (bits a j)=some [false] :=
  oneBitOfLaws Result.verified b

theorem outsideOfLaws (law : Simulation.Laws) (x : Word) (f : Word →. Word) :
    ¬ JointGraph.Both (inputTree x) (Parity.encoded f x) := by
  intro b
  obtain ⟨j,h⟩ := realOfLaws law x
  obtain ⟨o,d,_⟩ := h.after j (Nat.le_refl _)
  obtain ⟨y,_,e⟩ := (b.2 (word x)).2.2.1.mpr
    ⟨_,Free.path (Observable.trajectory h.active j).1,o,d⟩
  exact notLiteral x y e

theorem outside (x : Word) (f : Word →. Word) :
    ¬ JointGraph.Both (inputTree x) (Parity.encoded f x) :=
  outsideOfLaws Result.verified x f

end

#print axioms Fixed50.Offset.real
#print axioms Fixed50.Offset.mismatch
#print axioms Fixed50.Offset.oneBit
#print axioms Fixed50.Offset.outside
end Fixed50.Offset
