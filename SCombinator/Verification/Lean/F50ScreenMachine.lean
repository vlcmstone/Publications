import F50Track
import F50Result

/- Occurrence.physical serves both projections of every certified cut. We
   still need the history of the exact bank for each physical reader. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical Boundaries
open Relay.Occurrence (Stack Pass Runs Moves move7 move8 move31 forward physical)
open Debris (Cargo cargo bySnap bret bk bb bottom)
open Relay.Engine (Y ret t bridge)
open Relay.SignalPath (ten)
open Relay.Occurrence (saved dispatch returned)
open Relay.Fresh (Level atLevel Cut)
open Relay.Ledger (response rhs)
open Relay.Early (Tour)
open Contract (chain)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def body (t : List Line) (z : Tree) := program t ⊛ Start.request z
def gate (u : Config) (i : Line) (r : List Line) (z x : Tree) :=
  stamp i (pen i) ⊛ Trial.carrier u i r z x
def Memory (u : Config) (z : Tree) :=
  ∃ l, History u l ∧ Occurrence.Stack .right (Orientation.bottom controller) l z

def At (t : List Line) (u : Config) (ids : List Nat) (x : Level) :=
  ∃ z l, Memory u z ∧ Front (body t z) l ids u.out ∧ x=(body t z,l)

theorem loaded (p z : Word) : Memory (start p z) (Safety.firstArg (channel p z)) := by
  let w := channel p z
  have b := Safety.prog rows
  have m : Occurrence.Stack .right (Orientation.bottom controller) (data w) (Safety.body w) :=
    Occurrence.load (bottom b) (Safety.large w)
  have f : Cargo (Safety.firstArg w) :=
    cargo (Safety.head w) (by intro h;cases h) (by intro h;cases h)
  have k : Cargo controller := ⟨b,⟨(by intro j e;cases e),(by intro j e;cases e)⟩⟩
  exact ⟨_,.init w (positive p z),m.shift f
    ⟨fun _ h => ⟨_,move7 k m.size h⟩,fun _ h => ⟨_,move8 k m.size h⟩⟩⟩

theorem beginAt (p z : Word) :
    ∃ x, Tour [] [] (Safety.core (channel p z)) (atLevel x) ∧
      Cut (Safety.core (channel p z)) (atLevel x) ∧
      orbit (Safety.core (channel p z)) 10=some (atLevel x) ∧ At rows (start p z) [] x := by
  let w := channel p z
  let d := Safety.body w
  have c := (shell w).2
  have s := Detach.under (extra w) (clean w)
  have f : Front (Safety.core w) [] [] [] :=
    ⟨c,s,Safety.valid w,⟨.nil,.nil⟩,by simp⟩
  obtain ⟨q,a⟩ := noNews f (ten controller d)
  have k : Markers.safe (chain (app controller (Start.request (Safety.firstArg w)))
      (Start.waste controller d)) := a.2.1
  have r := Safety.loaded w
  exact ⟨(body rows (Safety.firstArg w),Start.waste controller d),q,
    cutSteps f (ten controller d),Fresh.concrete (ten controller d),_,_,loaded p z,⟨under (Start.waste controller d) a.1,k,a.2.2.1,
    ⟨Service.silentList (Service.plainWaste controller d) (Debris.fields k),
    Start.quiet controller d (Safety.compiled rows) r.1 r.2⟩,by simp⟩,rfl⟩

variable {u : Config} {i : Line} {z x q h : Tree} {y : Level}
  {l r : List Tree} {a rest : List Line} {ids : List Nat}

theorem Memory.size (k : Memory u z) : Cargo z := by
  obtain ⟨_,_,w⟩ := k
  exact w.size

theorem read (law : Reads) (d : rows = a ++ i::rest) (hist : History u r)
    (old : Stack .right (Orientation.bottom controller) r z) (k : Cargo x)
    (f : Pass .right x z) :
    ∃ y, Cargo y ∧ Runs (question i (address rest) ⊛ x)
      (x ⊛ response controller y (enabled i u)) := by
  by_cases g : i.probe = 0
  · obtain ⟨out,c⟩ := law hist d g
    have e := physical (Safety.prog rows) c (.nil k (.refl _ _)) (old.shift k f)
    cases j : enabled i u with
    | false =>
      rw [j] at e
      obtain ⟨y,h,t⟩ := e
      exact ⟨y,h.size,t⟩
    | true =>
      rw [j] at e
      obtain ⟨_,y,h,t⟩ := e
      exact ⟨y,h,t⟩
  · have off := Trial.probeOff (u:=u) g
    rw [off,question,ite_eq_right g]
    exact forward _ k

theorem resolve (law : Reads) (d : rows = a ++ i::rest) (m : Memory u z) :
    ∃ n x, 0 < n ∧ Cargo x ∧ Moves n (body (i::rest) z) (gate u i rest z x) := by
  obtain ⟨r,correct,old⟩ := m
  have b := old.size
  have p := Safety.prog rows
  have q := Safety.prog rest
  have h := Safety.broad i
  have f := bySnap q b
  have j := move31 b q h (Safety.query i (address rest))
  obtain ⟨x,g,k⟩ := read law d correct old (bk h f) (saved b q h)
  obtain ⟨m,c⟩ := k.trans (dispatch (enabled i u) h g f p)
  exact ⟨10+m,x,by omega,g,j.thenDo c⟩

theorem guardPass (d : rows = a ++ i::rest) (m : Memory u z)
    (g : Front (body (i::rest) z) l ids u.out) :
    ∃ n x, 0 < n ∧ Cargo x ∧
      Passage ids u.out (body (i::rest) z) (gate u i rest z x) l n := by
  obtain ⟨n,x,h,b,k⟩ := resolve Result.verified.reads d m
  exact ⟨n,x,h,b,passage g k⟩

theorem gateAt (law : Reads) (d : rows = a ++ i::rest) (g : At (i::rest) u ids y) :
    ∃ x z l, Cargo x ∧ Memory u z ∧ Front (gate u i rest z x) l ids u.out ∧
      Track ids ids y (gate u i rest z x,l) := by
  obtain ⟨z,l,m,o,rfl⟩ := g
  obtain ⟨_,x,_,b,k⟩ := resolve law d m
  obtain ⟨r,t,p⟩ := visited o k
  exact ⟨x,z,r,b,m,p,t⟩

def ready (rest : List Line) (z x : Tree) (b : Bool) :=
  ret (Y (program rest) z) (response controller x b)

theorem execute (h : Tree) (ed : List Tree) (ev : Machine.Eval h [] [] false ed)
    (rest : List Line) (b : Bool)
    (old : Stack .right (Orientation.bottom controller) r z) (g : Cargo x) :
    ∃ y, Stack .right (Orientation.bottom controller) (ed ++ r) y ∧
      Runs (h ⊛ ready rest z x b) (ready rest z x b ⊛ t y) := by
  have p := Safety.prog rows
  have q := Safety.prog rest
  have f := bret (bySnap q old.size) (rhs g.1 p b)
  exact Occurrence.physical p (Machine.frame ev r) (.nil f (.refl _ _))
    (old.shift f (returned old.size q g p b))

#print axioms Fixed50.Screen.loaded
#print axioms Fixed50.Screen.beginAt
#print axioms Fixed50.Screen.Memory.size
#print axioms Fixed50.Screen.read
#print axioms Fixed50.Screen.resolve
#print axioms Fixed50.Screen.guardPass
#print axioms Fixed50.Screen.gateAt
#print axioms Fixed50.Screen.execute
end Fixed50.Screen
