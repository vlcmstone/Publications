import RelayConsult
import RelayAlternate

/- Invariant after either writer. No inductive restriction to histories
   using the first action. Correct and Store are properties of the actual
   list now present in the right projection. -/
namespace Relay.Service
open Bare Bare.Tree Compile Rows Debris
open Bank (Writes addition)
open Engine (t d e K Y ret bridge)
open Stacks (prog)
open Layers (Correct Layer)
open _root_.Relay.Ledger (selected response word broadStamp rhs)
open _root_.Relay.Route (broadQ carrier)
open Blocks (Version)
open Growth (LargePath)
open Contract (chain)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {u : State} {i : Row} {z x y q h : Tree}
  {l r : List Tree} {a rest : List Row} {ids : List Nat}

structure Laws (v : Version) : Prop where
  start : Layers.Initial v
  next : Layers.Finite v
  writes : Bank.Writes v
  alternate : Alternate.Valid v

def Memory (v : Version) (u : State) (z : Tree) :=
  ∃ r, Access.Store v u r ∧ Correct u r ∧ Stack .right (Orientation.bottom (controller v)) r z

def At (v : Version) (rest : List Row) (u : State) (ids : List Nat) (x : Tree) :=
  ∃ z l, Memory v u z ∧ Detach.Both l ids u.out ∧ Markers.safe x ∧
    x = Start.cursor v rest z l

theorem Memory.size (k : Memory v u z) : Cargo z := by
  obtain ⟨_,_,_,w⟩ := k
  exact w.size

theorem read (d : rows = a ++ i::rest) (hist : Correct u r)
    (old : Stack .right (Orientation.bottom (controller v)) r z) (k : Cargo x)
    (f : Pass .right x z) :
    ∃ y, Cargo y ∧ Runs (question i (address rest) ⊛ x)
      (x ⊛ response (controller v) y (enabled i u)) := by
  by_cases g : i.probe = 0
  · obtain ⟨out,c⟩ := hist d g
    have e := physical (prog v rows) c (.nil k (.refl _ _)) (old.shift k f)
    cases j : enabled i u with
    | false =>
      rw [j] at e
      obtain ⟨y,h,t⟩ := e
      exact ⟨y,h.size,t⟩
    | true =>
      rw [j] at e
      obtain ⟨_,y,h,t⟩ := e
      exact ⟨y,h,t⟩
  · have off : enabled i u = false := by simp [enabled,g]
    rw [off,question,ite_eq_right g]
    exact forward _ k


theorem resolve (d : rows = a ++ i::rest) (m : Memory v u z) :
    ∃ n x, 0 < n ∧ Cargo x ∧ Moves n (Ordinary.body v (i::rest) z) (gate v u i rest z x) := by
  obtain ⟨r,_,correct,old⟩ := m
  have b := old.size
  have p := prog v rows
  have q := prog v rest
  have h := broadStamp v i
  have f := bySnap q b
  have j := move31 b q h (broadQ i (address rest))
  obtain ⟨x,g,k⟩ := read d correct old (bk h f) (saved b q h)
  obtain ⟨m,c⟩ := k.trans (dispatch (enabled i u) h g f p)
  exact ⟨10+m,x,by omega,g,j.thenDo c⟩

theorem gateAt (d : rows = a ++ i::rest) (g : At v (i::rest) u ids y) :
    ∃ n x z l, 0 < n ∧ Cargo x ∧ Memory v u z ∧ Detach.Both l ids u.out ∧
      Markers.safe (chain (gate v u i rest z x) l) ∧
      LargePath 2 n y (chain (gate v u i rest z x) l) := by
  obtain ⟨z,l,m,o,s,rfl⟩ := g
  obtain ⟨n,x,h,b,k⟩ := resolve d m
  obtain ⟨r,t,p,f⟩ := k.applyTo o s
  exact ⟨n,x,z,r,h,b,m,t,f,p⟩

def ready (v : Version) (rest : List Row) (z x : Tree) (b : Bool) :=
  ret (Y (program v rest) z) (response (controller v) x b)

def arm (v : Version) (i : Row) (rest : List Row) (z x : Tree) (b : Bool) :=
  selected v i ⊛ ready v rest z x b

def Writer (v : Version) (i : Row) :=
  Machine.Eval (selected v i) [] [] false (addition v i)

theorem execute (k : Writer v i) (rest : List Row) (b : Bool)
    (old : Stack .right (Orientation.bottom (controller v)) r z) (g : Cargo x) :
    ∃ y, Stack .right (Orientation.bottom (controller v)) (addition v i ++ r) y ∧
      Runs (arm v i rest z x b) (ready v rest z x b ⊛ t y) := by
  have p := prog v rows
  have q := prog v rest
  have f := bret (bySnap q old.size) (rhs g.1 p b)
  exact physical p (Machine.frame k r) (.nil f (.refl _ _))
    (old.shift f (returned old.size q g p b))

theorem miss (k : Writer v i) (m : Memory v u z) (g : Cargo x)
    (o : Detach.Both l ids u.out) (s : Markers.safe (chain (arm v i rest z x false) l)) :
    ∃ n y, 0 < n ∧ LargePath 2 n (chain (arm v i rest z x false) l) y ∧ At v rest u ids y := by
  obtain ⟨r,h,c,b⟩ := m
  obtain ⟨y,a,n,j⟩ := execute k rest false b g
  have p := prog v rest
  have d := (move25 g (bySnap p b.size) a.size).thenDo (move35 b.size a.size p)
  obtain ⟨l',oo,run,f⟩ := (j.thenDo d).applyTo o s
  have tag := bb b.size a.size
  have mem : Memory v u (bridge z y) :=
    ⟨r,h,c,b.shift tag ⟨fun _ h => ⟨_,move38 b.size h a.size⟩,
      fun _ h => ⟨_,move39 b.size h a.size⟩⟩⟩
  exact ⟨n+(9+13),_,by omega,run,_,l',mem,oo,f,rfl⟩

theorem hit {j : Action} (k : Writer v i) (f : Layer v i j)
    (onRow : enabled i u = true) (ok : allowed j u = true)
    (m : Memory v u z) (g : Cargo x) (o : Detach.Both l ids (update i j u).out)
    (s : Markers.safe (chain (arm v i rest z x true) l)) :
    ∃ n y, 0 < n ∧ LargePath 2 n (chain (arm v i rest z x true) l) y ∧
      At v rows (update i j u) ids y := by
  obtain ⟨r,h,_,b⟩ := m
  obtain ⟨y,a,n,t⟩ := execute k rest true b g
  have d := move28 g (bySnap (prog v rest) b.size) a.size (prog v rows)
  obtain ⟨l',oo,run,bound⟩ := (t.thenDo d).applyTo o s
  obtain ⟨store,c⟩ := Layers.propagate h onRow ok f
  exact ⟨n+16,_,by omega,run,y,l',⟨_,store,c,a⟩,oo,bound,rfl⟩

#print axioms Relay.Service.read
#print axioms Relay.Service.resolve
#print axioms Relay.Service.gateAt
#print axioms Relay.Service.execute
#print axioms Relay.Service.miss
#print axioms Relay.Service.hit
end Relay.Service
