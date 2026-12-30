import RelayNumeric
import RelayTotal

/- The same table and address serve both physical versions and every
   input. The observation receives only the successive growth bits. -/
namespace Relay.Parity
open Bare Compile Numeric
open Blocks (Version)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem tape (v : Version) {n : ℕ} (T : Tape.TM n) (q : Fin n) (x : Words)
    {R : Words → Prop} (d : ∀ w, LogProof.Result T (Contract.input q x) w ↔ R w) :
    JointGraph.Both (machine v (rom T q) x) R ∧
    sync (machine v (rom T q) x) R :=
  ⟨JointGraph.tape v T q x d,Numeric.tape v (Certificate.reads v) (Root.writers v) T q x d⟩

theorem matched {a : Tree} {R : Words → Prop}
    (b : JointGraph.Both a R) (s : sync a R) {w} (r : R w) :
    ∃ j t, orbit a j=some t ∧ LeftmostH.iter a j=some t ∧ BareEvent.flat t ∧
      Beacon.On t ∧ Interfaces.stream t=w ∧ timed a w j := by
  obtain ⟨i,t,e,flat,k⟩ := s.2.2.1 w r
  obtain ⟨j,u,g,h,f,o,v,_,only⟩ := (BinaryLift.first b.1 w).2.2.mp r
  obtain ⟨rfl,rfl⟩ := only i t (.inl e) flat
  exact ⟨_,_,g,h,f,o,v,k⟩

def encoded (f : Words →. Words) (x w : Words) :=
  ∃ y, y ∈ f x ∧ w=LinearBridge.literal y

theorem complete (f : Words →. Words) (h : Partrec f) :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) x,
      let a := machine v (rom T q) (Standard.input x)
      JointGraph.Both a (encoded f x) ∧ sync a (encoded f x) ∧
        ∀ y, y ∈ f x ↔ ∃ w, answer a w ∧ Standard.out w=y := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
  refine ⟨n+n,PostBridge.compile M,PostBridge.base q,fun v x => ?_⟩
  have d := tape v (PostBridge.compile M) (PostBridge.base q) (Standard.input x)
    (R:=encoded f x) (fun w => (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w))
  refine ⟨d.1,d.2,fun y => ?_⟩
  constructor
  · intro j
    exact ⟨_,(d.2.2.1 _).mp ⟨y,j,rfl⟩,Standard.recoverWord y⟩
  · rintro ⟨w,a,rfl⟩
    obtain ⟨z,k,rfl⟩ := (d.2.2.1 w).mpr a
    rw [Standard.recoverWord]
    exact k

def usingBits (f : Words →. Words) :=
  ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) x w,
    encoded f x w ↔ answer (machine v (rom T q) (Standard.input x)) w

theorem parts (f : Words →. Words) : Partrec f ↔ usingBits f := by
  constructor
  · intro h
    obtain ⟨n,T,q,g⟩ := complete f h
    exact ⟨n,T,q,fun v x => (g v x).2.1.2.1⟩
  · rintro ⟨n,T,q,h⟩
    apply (JointGraph.words f).mpr
    refine ⟨n,T,q,fun v x => JointGraph.tape v T q (Standard.input x) (fun w => ?_)⟩
    have a := (tape v T q (Standard.input x)
      (R:=LogProof.Result T (Contract.input q (Standard.input x))) (fun _=>Iff.rfl)).2
    exact (a.2.1 w).trans (h v x w).symm

theorem universal :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) (c : Nat.Partrec.Code) (x : ℕ),
      let a := machine v (rom T q) (Input.raw (StandardBridge.coded (c,x)))
      let R := fun w => ∃ y, y ∈ Nat.Partrec.Code.eval c x ∧ w=StandardBridge.coded y
      JointGraph.Both a R ∧ sync a R := by
  obtain ⟨n,T,q,g⟩ := JointGraph.universal
  refine ⟨n,T,q,fun v c x => tape v T q _ (fun w => ?_)⟩
  exact (Certificate.graph v T q _ w).1.trans (((g v c x).2 w).1.symm)
end

#print axioms Relay.Parity.tape
#print axioms Relay.Parity.matched
#print axioms Relay.Parity.complete
#print axioms Relay.Parity.parts
#print axioms Relay.Parity.universal
end Relay.Parity
