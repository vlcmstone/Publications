import RelayDirectVector
import RelayInverseOps

/- The physical decoder at every subtree is a fixed transition.
   The vector used by a parent is synthesized before it is read. -/
namespace Relay.DirectRead
open Bare Bare.Tree
open Question (DFA Cube nothing pair)
open Column (product both fold Observer)
open Inverse (Regular)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m : Nat} {Q : DFA n m} {t : Tree}

abbrev Fields (n m : Nat) :=
  Nat × Bool × List Nat × Bool × Option (Cube n m) × Cube n m

def entry (a : Tree) (z : Fields n m) : Base n m :=
  ⟨a,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2⟩

def space (n m : Nat) : List (Base n m) :=
  product entry (Column.shapes ShapeCode.limit)
    (product Prod.mk (List.range 5)
    (product Prod.mk bits (product Prod.mk (Column.words Compile.marks (Trailer.width n+3))
    (product Prod.mk bits (product Prod.mk (optional (vectors n m)) (vectors n m))))))

theorem finiteBase (Q : DFA n m) (A : Tree → Cube n m) (t : Tree) :
    base Q A t∈space n m := by
  have r : min 4 (LeftmostH.ar t) ∈ List.range 5 := List.mem_range.mpr (by omega)
  exact both entry (Column.shape ShapeCode.limit t)
    (both Prod.mk r (both Prod.mk (bit (Question.signal t))
      (both Prod.mk (Column.prefixWord (Trailer.width n+3) (letters t))
        (both Prod.mk (bit (Look.scan t).2.isSome)
          (both Prod.mk (opt vector (atCut Q A (Look.scan t).2)) (vector (kids Q A t)))))))

def under (s : Base n m) := s.openPair.getD (nothing n m)
def side (Q : DFA n m) (s : Base n m) := Question.answer Q s.word s.cut s.on (under s)

def merge (Q : DFA n m) (l r : Base n m) := join Q l r (side Q l) (side Q r)
def run (Q : DFA n m) := fold (leaf n m) (merge Q)
def supply (Q : DFA n m) (x : Tree) := side Q (run Q x)

theorem equation (Q : DFA n m) (t : Tree) :
    run Q t=base Q (supply Q) t := by
  induction t with
  | S => exact leafOK Q (supply Q)
  | app a b l r =>
    change join Q (run Q a) (run Q b) (supply Q a) (supply Q b)=_
    rw [l,r,joinOK]

def machine (Q : DFA n m) : Observer (Base n m) :=
  ⟨leaf n m,merge Q,space n m,by
     intro t
     change run Q t∈_
     rw [equation]
     exact finiteBase Q _ t⟩

theorem regular (Q : DFA n m) : Regular (run Q) := ⟨_,machine Q,id,fun _ => rfl⟩

theorem noKids (h : Look.arms (Look.scan t).2=none) :
    under (run Q t)=nothing n m := by
  rw [equation]
  simp [under,base,atCut,h]

theorem twoKids {a b : Tree} (h : Look.arms (Look.scan t).2=some (a,b)) :
    under (run Q t)=pair Q (supply Q a) (supply Q b) := by
  rw [equation]
  simp [under,base,atCut,h]

theorem readAt (Q : DFA n m) (t : Tree) :
    supply Q t=Question.compiled Q t (under (run Q t)) := by
  rw [supply,equation];rfl

#print axioms Relay.DirectRead.finiteBase
#print axioms Relay.DirectRead.equation
#print axioms Relay.DirectRead.regular
#print axioms Relay.DirectRead.noKids
#print axioms Relay.DirectRead.twoKids
#print axioms Relay.DirectRead.readAt
end Relay.DirectRead
