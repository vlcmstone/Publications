import F50Main
import F50DecodedRoot
import F50Source
import F50Constants

/- A small statement assembled from the finite obligations. The exported
   implication below does not depend on any of the 47 closed payments.
   Its closed application is a separate module. -/
namespace Fixed50.Link
open Bare Relay Physical
open Relay.Parity (encoded)
open Relay.JointGraph (Both)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

def Ready := Boundaries.Questions .load Initial.headPart Initial.toLane
def PaidAll := Relay.Grid.All Grid.Paid 47

theorem laws (i : Ready) (p : PaidAll) : Simulation.Laws := by
  obtain ⟨r,w,_⟩ := Grid.complete i p
  exact ⟨r,w⟩

/-- All views refer to the file constructed from this very table. -/
def PhysicalProgram (f : Word →. Word) :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
    let p := file q (Blocks.twin T)
    Source.serialize (Source.listing q T) = p ∧
    Main.same p f ∧ ∀ x, Nine.Correct (tree p x) (f x)

theorem oneTable (law : Simulation.Laws) (f : Word →. Word) :
    Partrec f ↔ PhysicalProgram f := by
  constructor
  · intro h
    obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
    let T := PostBridge.compile M
    let a := PostBridge.base q
    let p := file a (Blocks.twin T)
    have both (x : Word) : Both (tree p x) (encoded f x) ∧ Numeric.sync (tree p x) (encoded f x) := by
      have d (w : Word) : LogProof.Result T (Contract.input a (Standard.input x)) w ↔
          encoded f x w :=
        (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w)
      exact ⟨Result.tapeOfLaws law a (Blocks.twin T) (Standard.input x) d,
        Coverage.tape law T a (Standard.input x) d⟩
    refine ⟨n+n,T,a,Source.exactFile a T,⟨fun x => Stream.decoded (both x).2,?_⟩,
      Nine.correct (p:=p) (fun x => (both x).1)⟩
    intro x
    obtain ⟨b,t⟩ := both x
    exact ⟨b,t,Assembly.timing f x _ b t,Main.physical b⟩
  · rintro ⟨n,T,q,_,_,reply⟩
    exact Nine.reverse (p:=file q (Blocks.twin T)) (fun x => (reply x).head)

theorem assemble (i : Ready) (p : PaidAll) :
    (∀ w, seed w=outer (w.foldr bit Z) ∧
      SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length) ∧
    (∀ f : Word →. Word, Partrec f ↔ PhysicalProgram f) ∧
    (∀ f : Word →. Word, Partrec f ↔ ∃ z, Main.byBits z f) := by
  have b := oneTable (laws i p)
  refine ⟨fun w => ⟨Physical.fold w,Physical.measures w⟩,b,fun f => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨n,T,q,_,s,_⟩ := (b f).mp h
    exact ⟨file q (Blocks.twin T),s.1⟩
  · rintro ⟨_,h⟩
    exact Main.reverse h

end
#print axioms Fixed50.Link.laws
#print axioms Fixed50.Link.oneTable
#print axioms Fixed50.Link.assemble
end Fixed50.Link
