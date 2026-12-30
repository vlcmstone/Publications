import F50Terminal

/- The physical eight-dimensional witness, independent of global W. -/
namespace Fixed50.Eight
open Bare Bare.Tree Relay Physical Subtree Free
open Fixed50.Cube (Layout Mask Incl Cost gap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def table : ROM.Machine 3 := fun i q _ =>
  if q.val=0 then some (1,i,true) else if q.val=1 then some (2,i,true) else none
def tape := channel (file 0 table) []
def x := atInput 0 table []
def frontier : List (Nat × Word) :=
  [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def ids := frontier.map Prod.fst

theorem data : file 0 table = [false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] := by rfl'
theorem lengths : (file 0 table).length=68 ∧ tape.length=137 := by
  unfold tape
  rw [lengthChannel,data]
  decide

theorem plan : Complete table (Contract.input 0 [],none) frontier := by
  have two (i : Nat) (l : Word) :
      Complete table (⟨2,false,l,[]⟩,none) [(i,[]),(i+1,[])] :=
    .fork (d:=[(i,[])]) (e:=[(i+1,[])]) (c:=⟨2,false,l,[]⟩)
      (.endAt i ⟨2,false,l,[]⟩ []) (.endAt (i+1) ⟨2,false,l,[]⟩ [])
  have four (i : Nat) (b : Bool) :
      Complete table (⟨1,false,[b],[]⟩,none) [(i,[]),(i+1,[]),(i+2,[]),(i+3,[])] :=
    .fork (d:=[(i,[]),(i+1,[])]) (e:=[(i+2,[]),(i+3,[])]) (c:=⟨1,false,[b],[]⟩)
      (two i [false,b]) (two (i+2) [true,b])
  exact .fork (d:=[(0,[]),(1,[]),(2,[]),(3,[])]) (e:=[(4,[]),(5,[]),(6,[]),(7,[])])
    (c:=Contract.input 0 []) (four 0 false) (four 4 true)

theorem product : Subtree.Product x frontier :=
  Subtree.realize 0 table [] plan

theorem witness :
    ∃ (f : Mask → Tree) (vs : List Tree), Layout ids x f ∧ Seen frontier f ∧
      vs.length=256 ∧ vs.Nodup ∧ (∀ t, t ∈ vs ↔ ∃ a, f a=t) ∧ (∀ t ∈ vs, Path x t) ∧
      ∀ a b, (Path (f a) (f b) ↔ Incl ids a b) ∧
        (Incl ids a b → Cost (gap ids a b) (f a) (f b) ∧
          ∀ k, Cost k (f a) (f b) → gap ids a b ≤ k) := by
  obtain ⟨_,f,g,s⟩ := product
  have h : ids.Nodup := by decide
  obtain ⟨vs,n,d,r,p⟩ := Cube.vertices g h
  exact ⟨f,vs,g,s,n,d,r,p,fun _ _ => ⟨g.order,Cube.cube_distance g⟩⟩

#print axioms Fixed50.Eight.data
#print axioms Fixed50.Eight.lengths
#print axioms Fixed50.Eight.plan
#print axioms Fixed50.Eight.product
#print axioms Fixed50.Eight.witness
end Fixed50.Eight
