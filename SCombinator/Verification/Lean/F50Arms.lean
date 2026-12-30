import F50Divide

/- Two continuations of a real split. The tape and exact word are retained
   on each terminal arm. No renumbering of the observation is assumed. -/
namespace Fixed50.Subtree
open Bare Bare.Tree Relay Physical Free
open Simulation (At)
open Relay.Fibre (Live)
open Contract (chain)
open Relay.Service (child duo)
open Relay.Canopy (before)
open OutputGuard (J)
open LeftmostH (Step)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {n : Nat} {p q : Fin n} {M : ROM.Machine n} {c : Tape.Cfg n}
  {i : Bool} {x y t : Tree} {w z : Word} {m : Nat}

def Node (p : Fin n) (M : ROM.Machine n) (c : Tape.Cfg n) (x : Tree) :=
  ∃ a, Cycle.Represents p (file p M) c a ∧ At rows (.run (Rows.embed a)) x

def Pending (x : Tree) (w : Word) :=
  ∃ m l, 0<m ∧ Beacon.Notes l w ∧ Beacon.Trace m x (chain J (Beacon.flag::l))

def Response (p : Fin n) (M : ROM.Machine n) (c : Tape.Cfg n) (i : Bool) (x : Tree) :=
  match M i c.q c.a with
  | none => Pending x (Cycle.result c)
  | some (a,b,d) => ∃ y, Path x y ∧ Node p M (Tape.move c a b d) y

theorem read {a b : Decision.St} (step : Cycle.Turn i a b) :
    Rows.Path (child (before a) i) (Rows.embed b) := by
  obtain ⟨t,y,x,start,h,d⟩ := step
  have e : child (before a) i = Rows.lookup a.r a.l t := by
    cases start <;> cases i <;> rfl
  rw [e]
  exact (Rows.read a.r a.l h).trans (Rows.decidePath d)

theorem respond (s : Fin n) (r l : Word) (pos : 0 < m) (tr : Beacon.Trace m x y)
    (u : At rows (.run (child (before (Cycle.scan p s r l (file p M))) i)) y) :
    Response p M (Cycle.config s r l) i x := by
  unfold Response
  change (match M i s (Tape.top r) with
    | none => Pending x (Cycle.result (Cycle.config s r l))
    | some (a,b,d) => ∃ y, Path x y ∧ Node p M (Tape.move (Cycle.config s r l) a b d) y)
  cases e : M i s (Tape.top r) with
  | none =>
    obtain ⟨b,v,halt,out⟩ := Cycle.stop p s M [] r l i e
    obtain ⟨k,_,f,z⟩ := Simulation.walk Result.verified u (read v)
    have h : (Rows.embed b).pc = .stop := by change Rows.label b.p = _;rw [halt];rfl
    obtain ⟨j,l',notes,endAt⟩ := Simulation.stop Result.verified z h
    change Beacon.Notes l' b.out at notes
    rw [out] at notes
    exact ⟨m+(k+j),l',by omega,notes,tr.comp (f.comp endAt)⟩
  | some a =>
    obtain ⟨a,b,d⟩ := a
    have v := Cycle.step p s a M [] r l i b d e
    obtain ⟨_,_,f,z⟩ := Simulation.walk Result.verified u (read v)
    exact ⟨_,Divide.path (tr.comp f),_,⟨a,Decision.newR b d r l,Decision.newL b d l,
      (Cycle.effect s a r l b d).symm,rfl⟩,z⟩

theorem divide (g : Node p M c x) :
    ∃ (br : Bool → Tree) (r : List Tree), Path x (duo (br false) (br true) r) ∧
      ∀ i, Response p M c i (br i) := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,_,d⟩ := Canopy.scanStep p s r l (file p M)
  obtain ⟨_,_,_,tr,a⟩ := Simulation.oldStep Result.verified k h
  obtain ⟨br,tail,v,t⟩ := Divide.branch Result.verified a d rfl
  refine ⟨br,tail,(Divide.path tr).trans v,?_⟩
  intro i
  obtain ⟨_,_,pos,f,w⟩ := t i
  exact respond s r l pos f w

def extra (w : Word) :=
  [BinaryShell.residue controller (Safety.body w),Boot.pad (Safety.body w)]

theorem launch (p : Fin n) (M : ROM.Machine n) (z : Word) :
    ∃ x, Path (atInput p M z) (chain x (extra (channel (file p M) z))) ∧
      Node p M (Contract.input p z) x := by
  let w := channel (file p M) z
  let d := Safety.body w
  have boot : Path (atInput p M z) (chain (Safety.core w) (extra w)) :=
    .more (headStep (b:=app (BinaryShell.seed controller d) (Boot.pad d)) rfl)
    (.more (headStep (b:=app (BinaryShell.mid controller d) (Boot.pad d)) rfl)
    (.more (headStep rfl) (.nil _)))
  obtain ⟨_,_,_,e,k⟩ := Simulation.charged Result.verified (file p M) z
  exact ⟨_,boot.trans (Free.under (Divide.path e) (Free.same _)),_,Cycle.init p M [] z,k⟩

theorem last (e : Beacon.Trace m x y) (pos : 0<m) :
    ∃ t, Path x t ∧ ¬Beacon.On t ∧ Step t y := by
  induction e with
  | nil => contradiction
  | @step n s t u k h p ih =>
    cases n with
    | zero =>
      cases p
      exact ⟨_,.nil _,k.2.2,LeftmostH.sound h⟩
    | succ n =>
      obtain ⟨_,d,g,v⟩ := ih (by omega)
      exact ⟨_,.more (LeftmostH.sound h) d,g,v⟩

theorem terminal (k : Pending x w) :
    ∃ t u, Path x t ∧ ¬Beacon.On t ∧ Step t u ∧ Live u ∧
      ∀ y, Path u y → Beacon.On y ∧ Durable.read y=w := by
  obtain ⟨m,l,pos,notes,e⟩ := k
  obtain ⟨t,p,off,s⟩ := last e pos
  let u := chain J (Beacon.flag::l)
  have live : Live u := by
    intro k
    induction k with
    | zero => exact ⟨_,rfl⟩
    | succ k ih =>
      obtain ⟨z,h⟩ := ih
      have b : Beacon.On z := Beacon.remain (Free.path h)
      obtain ⟨v,f,_⟩ := LeftmostH.active z (Beacon.high b)
      exact ⟨v,by rw [orbit,h];exact f⟩
  exact ⟨_,_,p,off,s,live,fun _ d => ⟨Beacon.remain d,Durable.forever (Beacon.marked notes) d⟩⟩

#print axioms Fixed50.Subtree.read
#print axioms Fixed50.Subtree.respond
#print axioms Fixed50.Subtree.divide
#print axioms Fixed50.Subtree.launch
#print axioms Fixed50.Subtree.last
#print axioms Fixed50.Subtree.terminal
end Fixed50.Subtree
