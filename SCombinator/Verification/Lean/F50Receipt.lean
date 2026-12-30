import F50Retrospect
import F50Isolation

/- At the first signal the right argument sits at a fixed index in the
   head spine. This is a separate structural audit, not an input to the
   growth reader, and has no stability claim after further contractions. -/
namespace Fixed50.Receipt
open Bare Bare.Tree Relay Physical
open Fixed50.Price (Journey wrapped)
open Fixed50.Retrospect (Visits)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def extract (x : Tree) := Cursor.arg ((args x [])[6]?.getD S)
def account (x : Tree) := Strip.read (extract x)
def original (x : Tree) := Recall.readRaw (Boot.seed controller (account x).base)

theorem index (w : Word) (z : Tree) (l : List Tree) :
    extract (wrapped w (Safety.cursor [] z l)) = z := by
  let r := BinaryShell.residue controller (Safety.body w)
  let b := Boot.pad (Safety.body w)
  change Cursor.arg ((args (Safety.cursor [] z l) [r,b])[6]?.getD S) = z
  rw [Safety.cursor,Contract.argsChain]
  rfl

theorem on (w : Word) (z : Tree) (l : List Tree) :
    Beacon.On (wrapped w (Safety.cursor [] z l)) := by
  let r := BinaryShell.residue controller (Safety.body w)
  let b := Boot.pad (Safety.body w)
  have f := Beacon.suffixOn (a:=OutputGuard.J) (by decide)
    (Start.request z :: (l ++ [r,b]))
  change Beacon.On (Contract.chain (app (program []) (Start.request z)) (l ++ [r,b])) at f
  rw [Beacon.chainAppend] at f
  exact f

def First (t : Tree) (n : Nat) (x : Tree) := Visits t n x ∧ Beacon.On x
variable {t x y : Tree} {n m : Nat} {p z : Word} {js : List Nat} {a : Rows.State}

theorem earliest (h : First t n x)
    (e : orbit t m = some y ∨ LeftmostH.iter t m = some y) (g : Beacon.On y) :
    n ≤ m := by
  have v := e.elim (Beacon.pull t m g).mp id
  exact Nat.le_of_not_gt (fun b => h.1.1.before b v g)

theorem unique (h : First t n x) (g : First t m y) : n=m ∧ x=y := by
  have e := Nat.le_antisymm (earliest h (.inl g.1.2.1) g.2) (earliest g (.inl h.1.2.1) h.2)
  subst m
  exact ⟨rfl,Option.some.inj (h.1.2.1.symm.trans g.1.2.1)⟩

theorem contents (j : Journey (start p z) js (.run a)) (stop : a.pc = .stop) :
    let w := channel p z
    ∃ n x, First (seed w) n x ∧ original x = some (p,z) ∧
      Votes.Seen (extract x) (Safety.body w) js [] a.out ∧
      Stacks.Stack .right (Orientation.bottom controller) (Logbook.archive w js) (extract x) ∧
      ∃ l, x = wrapped w (Safety.cursor [] (extract x) l) ∧ Beacon.Notes l a.out := by
  let w := channel p z
  obtain ⟨k,_,_,e,y,l,_,stack,log,_,bill,rfl⟩ :=
    Retrospect.reached j (a:=rows) (d:=[]) (by simp) (Simulation.disabled stop)
  let x := wrapped w (Safety.cursor [] y l)
  have f : extract x = y := index w y l
  have b : Votes.Seen (extract x) (Safety.body w) js [] a.out := by
    rw [f]
    exact bill
  have g : original x = some (p,z) := by
    rw [original,account,b.1]
    exact Isolation.recall (p:=p) (z:=z) (Free.Path.nil _)
  exact ⟨k,x,⟨e,on w y l⟩,g,b,by rw [f];exact stack,l,by rewrite [f]; rfl,log⟩

theorem recover (j : Journey (start p z) js (.run a)) (stop : a.pc = .stop)
    (h : First (seed (channel p z)) n x) :
    original x = some (p,z) ∧ (account x).ids = js ∧ (account x).out = a.out := by
  obtain ⟨_,_,u,g,b,_⟩ := contents j stop
  have e := (unique h u).2
  rw [e]
  exact ⟨g,congrArg Strip.Account.ids b.1,congrArg Strip.Account.out b.1⟩

#print axioms Fixed50.Receipt.index
#print axioms Fixed50.Receipt.on
#print axioms Fixed50.Receipt.earliest
#print axioms Fixed50.Receipt.unique
#print axioms Fixed50.Receipt.contents
#print axioms Fixed50.Receipt.recover
end Fixed50.Receipt
