import RelayOccurrencePrinting

/- The memory witness now carries access to both stacks with projection. -/
/- Specialization of RelayRadiusService to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Fresh (Level atLevel Develop Rim Cut cutSteps firstCut crossing)
open Bare Bare.Tree Compile Rows
open SignalPath (Front)
open Debris (Cargo bySnap bret bk bb gate)
open Drive (Big)
open Service (ready arm Writer)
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

theorem snap (b : Cargo z) (f : Big q) : Pass .right (Y q z) z :=
  ⟨fun _ j => ⟨_,move21 b j f⟩,fun _ j => ⟨_,move22 b j f⟩⟩
theorem saved (b : Cargo z) (f : Big q) (g : Big h) :
    Pass .right (K h (Y q z)) z := by
  have d := bySnap f b
  have r : Pass .right (K h (Y q z)) (Y q z) :=
    ⟨fun _ j => ⟨_,move23 d j g⟩,fun _ j => ⟨_,move24 d j g⟩⟩
  exact r.trans (snap b f)
theorem returned (b : Cargo z) (f : Big q) (g : Cargo x) {p} (k : Big p) (bit : Bool) :
    Pass .right (ret (Y q z) (response p x bit)) z := by
  have d := bySnap f b
  have r : Pass .right (ret (Y q z) (response p x bit)) (Y q z) := by
    cases bit
    · exact ⟨fun _ j => ⟨_,move26 g d j⟩,fun _ j => ⟨_,move27 g d j⟩⟩
    · exact ⟨fun _ j => ⟨_,move29 g d j k⟩,fun _ j => ⟨_,move30 g d j k⟩⟩
  exact r.trans (snap b f)

theorem dispatch (bit : Bool) (g : Big h) (f : Cargo x) (c : Cargo y) {p} (k : Big p) :
    Runs (K h y ⊛ response p x bit) (h ⊛ ret y (response p x bit)) := by
  cases bit
  · exact ⟨_,move33 c f g⟩
  · exact ⟨_,move34 c f k g⟩

def Storage (v : Version) (u : State) (z : Tree) :=
  ∃ r, Access.Store v u r ∧ Correct u r ∧ Stack .right (Orientation.bottom (controller v)) r z

def At (v : Version) (rest : List Row) (u : State) (ids : List Nat) (x : Level) :=
  ∃ z l, Storage v u z ∧ Front v (Ordinary.body v rest z) l ids u.out ∧
    x = (Ordinary.body v rest z,l)

theorem Storage.size (k : Storage v u z) : Cargo z := by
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


theorem resolve (d : rows = a ++ i::rest) (m : Storage v u z) :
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

theorem gateAt (d : rows = a ++ i::rest) {y : Level} (g : At v (i::rest) u ids y) :
    ∃ x z l, Cargo x ∧ Storage v u z ∧ Front v (gate v u i rest z x) l ids u.out ∧
      Trip ids ids y ((gate v u i rest z x),l) := by
  obtain ⟨z,l,m,o,rfl⟩ := g
  obtain ⟨_,x,_,b,k⟩ := resolve d m
  obtain ⟨r,t,p⟩ := serve o k
  exact ⟨x,z,r,b,m,p,t⟩

theorem execute (k : Writer v i) (rest : List Row) (b : Bool)
    (old : Stack .right (Orientation.bottom (controller v)) r z) (g : Cargo x) :
    ∃ y, Stack .right (Orientation.bottom (controller v)) (addition v i ++ r) y ∧
      Runs (arm v i rest z x b) (ready v rest z x b ⊛ t y) := by
  have p := prog v rows
  have q := prog v rest
  have f := bret (bySnap q old.size) (rhs g.1 p b)
  exact physical p (Machine.frame k r) (.nil f (.refl _ _))
    (old.shift f (returned old.size q g p b))

theorem miss (k : Writer v i) (m : Storage v u z) (g : Cargo x)
    (o : Front v (arm v i rest z x false) l ids u.out) :
    ∃ y, Trip ids ids ((arm v i rest z x false),l) y ∧ At v rest u ids y := by
  obtain ⟨r,h,c,b⟩ := m
  obtain ⟨y,a,n,j⟩ := execute k rest false b g
  have p := prog v rest
  have d := (move25 g (bySnap p b.size) a.size).thenDo (move35 b.size a.size p)
  obtain ⟨l',run,f⟩ := serve o (j.thenDo d)
  have tag := bb b.size a.size
  have mem : Storage v u (bridge z y) :=
    ⟨r,h,c,b.shift tag ⟨fun _ h => ⟨_,move38 b.size h a.size⟩,
      fun _ h => ⟨_,move39 b.size h a.size⟩⟩⟩
  exact ⟨_,run,_,l',mem,f,rfl⟩

theorem hit {j : Action} (k : Writer v i) (f : Layer v i j)
    (onRow : enabled i u = true) (ok : allowed j u = true)
    (m : Storage v u z) (g : Cargo x) (o : Front v (arm v i rest z x true) l ids (update i j u).out) :
    ∃ y, Trip ids ids ((arm v i rest z x true),l) y ∧
      At v rows (update i j u) ids y := by
  obtain ⟨r,h,_,b⟩ := m
  obtain ⟨y,a,n,t⟩ := execute k rest true b g
  have d := move28 g (bySnap (prog v rest) b.size) a.size (prog v rows)
  obtain ⟨l',run,bound⟩ := serve o (t.thenDo d)
  obtain ⟨store,c⟩ := Layers.propagate h onRow ok f
  exact ⟨_,run,y,l',⟨_,store,c,a⟩,bound,rfl⟩

#print axioms Relay.Occurrence.read
#print axioms Relay.Occurrence.resolve
#print axioms Relay.Occurrence.gateAt
#print axioms Relay.Occurrence.execute
#print axioms Relay.Occurrence.miss
#print axioms Relay.Occurrence.hit
end Relay.Occurrence
