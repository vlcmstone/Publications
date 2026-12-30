import RelayCacheLaws

/- Structural synthesis before and after the local attempt. The count j
   is a fixed parameter. The value 19 is used only at the final assembly. -/
namespace Relay.Cache
open Bare Bare.Tree
open Question (DFA Cube)
open Tagged (Term)
open Tagged.Term
open Early (Opened Clear Seek)
open Inverse (gate Gate)
open DirectRead (Base base leaf)
open Horizon (Layer eval profile pick)
open Column (fold)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n m j : Nat} {x y : Tree} {d : Term}
  {Q : DFA n m} {V : Tree → Cube n m} {A : Tree → Entry n m}

structure State (n m j : Nat) where
  direct : Base n m
  cur : Entry n m
  levels : Layer (Entry n m) j

def view (b : Base n m) : Gate := ⟨b.tag,b.arity,b.on,b.cut,b.openPair.isSome⟩
def immediate (b : Base n m) : Option (Message n m) :=
  b.openPair.map (fun k => (b.word,k))

def prepare (b : Base n m) (t : Layer (Entry n m) j) : State n m j :=
  let v := view b
  let z := if !v.cut && !v.on then pick probe go j t else immediate b
  let a := Entry.mk v v.opened z
  ⟨b,a,Horizon.replace a j t⟩

def kids (s : State n m j) : Cube n m :=
  match s.cur.offer with
  | none => DirectRead.under s.direct
  | some (_,c) => c

def answer (Q : DFA n m) (s : State n m j) : Cube n m :=
  match s.cur.offer with
  | none => DirectRead.side Q s.direct
  | some (w,c) => Question.answer Q w true false c

def init (n m j : Nat) : State n m j :=
  prepare (leaf n m) (Horizon.single ⟨view (leaf n m),false,none⟩ j)

def combine (Q : DFA n m) (a b : State n m j) : State n m j :=
  prepare (DirectRead.join Q a.direct b.direct (answer Q a) (answer Q b))
    (Horizon.join extend j a.levels b.levels)

def run (Q : DFA n m) (j : Nat) := fold (init n m j) (combine Q)
def record (Q : DFA n m) (j : Nat) (x : Tree) := (run Q j x).cur
def supply (Q : DFA n m) (j : Nat) (x : Tree) := answer Q (run Q j x)

theorem viewOK (Q : DFA n m) (V : Tree → Cube n m) (x : Tree) :
    view (base Q V x)=gate x := by
  simp [view,base,DirectRead.atCut,gate]

theorem directOK (Q : DFA n m) (j : Nat) (x : Tree) :
    (run Q j x).direct=base Q (supply Q j) x := by
  induction x with
  | S => exact DirectRead.leafOK _ _
  | app a b l r =>
    change DirectRead.join Q (run Q j a).direct (run Q j b).direct
      (supply Q j a) (supply Q j b)=_
    rw [l,r,DirectRead.joinOK]

theorem built (Q : DFA n m) (j : Nat) (x : Tree) :
    ∃ t,run Q j x=prepare (base Q (supply Q j) x) t := by
  rw [← directOK]
  cases x <;> exact ⟨_,rfl⟩

theorem readsOK (Q : DFA n m) (j : Nat) : Reads (record Q j) := by
  intro x
  obtain ⟨t,e⟩ := built Q j x
  simp [record,e,prepare,viewOK]

theorem singleReplace (a b : Entry n m) (j : Nat) :
    Horizon.replace a j (Horizon.single b j)=Horizon.single a j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun x : Layer (Entry n m) j => (x,Inverse.Phase.none (α:=Layer (Entry n m) j))) ih

theorem levelsOK (Q : DFA n m) (j : Nat) (x : Tree) :
    (run Q j x).levels=profile extend (record Q j) j (old x) := by
  induction x with
  | S =>
    change Horizon.replace (record Q j S) j
      (Horizon.single (Entry.mk (view (leaf n m)) false none) j)=_
    rw [singleReplace]
    exact Horizon.atom extend (record Q j) j
  | app a b l r =>
    change Horizon.replace (record Q j (app a b)) j
      (Horizon.join extend j (run Q j a).levels (run Q j b).levels)=_
    rw [l,r,Horizon.oldJoin]

#print axioms Relay.Cache.viewOK
#print axioms Relay.Cache.directOK
#print axioms Relay.Cache.built
#print axioms Relay.Cache.readsOK
#print axioms Relay.Cache.levelsOK
end Relay.Cache
