import RelayCacheEquation

/- All ranges are justified for arbitrary trees, with no promise on
   their origin. A message obtained under a fresh extension is itself
   a valid message of a possibly different tree. -/
namespace Relay.Cache
open Bare Bare.Tree Contract
open Question (DFA Cube)
open Tagged (Term anchor tail)
open Tagged.Term
open Early (Opened Clear Seek)
open Inverse (gate Gate universeGate)
open DirectRead (Base base bit bits vector vectors optional)
open Column (both product Observer)
open Horizon (Layer eval profile)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n m j : Nat} {x y : Tree} {d : Term}
  {Q : DFA n m} {V : Tree → Cube n m} {A : Tree → Entry n m} {b : Message n m}

theorem finiteGate (x : Tree) : gate x∈universeGate := by
  have r : min 4 (LeftmostH.ar x) ∈ List.range 5 := List.mem_range.mpr (by omega)
  exact both (fun a (z : Nat × Bool × Bool × Bool) => Gate.mk a z.1 z.2.1 z.2.2.1 z.2.2.2)
    (Column.shape ShapeCode.limit x) (both Prod.mk r (both Prod.mk (DirectRead.bit (Question.signal x))
      (both Prod.mk (DirectRead.bit (Look.scan x).2.isSome) (DirectRead.bit (Look.arms (Look.scan x).2).isSome))))

def messages (n m : Nat) :=
  product Prod.mk (Column.words Compile.marks (Trailer.width n+3)) (vectors n m)

theorem Valid.finite (h : Valid Q V x b) : b∈messages n m := by
  obtain ⟨y,_,u⟩ := h
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp u
  exact both Prod.mk (Column.prefixWord _ (DirectRead.letters y)) (vector c)

theorem Consistent.bounded (h : Consistent Q V A) (d : Term) :
    (eval extend A d).offer ∈ DirectRead.optional (messages n m) := by
  cases e : (eval extend A d).offer with
  | none => exact List.Mem.head _
  | some b =>
    obtain ⟨a,c,j,rfl⟩ := (h.reads.transmit d b).mp e
    exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨_,((h.sound j).pass a).finite,rfl⟩)

def entries (n m : Nat) :=
  product (fun g (u : Bool × Option (Message n m)) => Entry.mk g u.1 u.2)
    universeGate (product Prod.mk bits (DirectRead.optional (messages n m)))

theorem Consistent.finite (h : Consistent Q V A) (d : Term) :
    eval extend A d∈entries n m := by
  have f : (eval extend A d).gate∈universeGate := by
    rw [(h.reads.visible d).1];exact finiteGate _
  exact both (fun g (u : Bool × Option (Message n m)) => Entry.mk g u.1 u.2)
    f (both Prod.mk (DirectRead.bit (eval extend A d).instant) (h.bounded d))

def states (n m j : Nat) :=
  product (fun b (p : Entry n m × Layer (Entry n m) j) => State.mk b p.1 p.2)
    (DirectRead.space n m) (product Prod.mk (entries n m) (Horizon.space (entries n m) j))

theorem supported (Q : DFA n m) (x : Tree) : run Q 19 x∈states n m 19 := by
  have d : (run Q 19 x).direct∈DirectRead.space n m := by
    rw [directOK];exact DirectRead.finiteBase _ _ _
  have f := (consistent Q).finite
  have g : (run Q 19 x).levels∈Horizon.space (entries n m) 19 := by
    rw [levelsOK];exact Horizon.finite f _ _
  exact both (fun b (p : Entry n m × Layer (Entry n m) 19) => State.mk b p.1 p.2)
    d (both Prod.mk (f (old x)) g)

def machine (Q : DFA n m) : Observer (State n m 19) :=
  ⟨init n m 19,combine Q,states n m 19,supported Q⟩

theorem regular (Q : DFA n m) : Inverse.Regular (run Q 19) :=
  ⟨_,machine Q,id,fun _ => rfl⟩

#print axioms Relay.Cache.finiteGate
#print axioms Relay.Cache.Valid.finite
#print axioms Relay.Cache.Consistent.bounded
#print axioms Relay.Cache.Consistent.finite
#print axioms Relay.Cache.supported
#print axioms Relay.Cache.regular
end Relay.Cache
