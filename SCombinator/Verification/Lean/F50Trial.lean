import F50Safety
import RelayRoute

namespace Fixed50.Trial
open Bare Bare.Tree Relay Physical Boundaries Engine Drive Stacks
open _root_.Relay.Ledger (response rhs)
open Growth (LargePath)
open Contract (chain)
open Safety (metadata cursor)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Memory (s : Config) (z : Tree) :=
  ∃ l, History s l ∧ Stack .right (Orientation.bottom controller) l z

theorem init (p z : Word) : Memory (start p z) (Safety.firstArg (channel p z)) := by
  let w := channel p z
  have b := Safety.prog rows
  have g := Safety.loaded w
  have k := Safety.head w
  have m : Stack .right (Orientation.bottom controller) (data w) (Safety.body w) :=
    Machine.load (Stacks.bottom b) (Safety.large w)
  exact ⟨_,.init w (positive p z),m.shift k
    ⟨fun _ h => ⟨_,move7 b g h⟩,fun _ h => ⟨_,move8 b g h⟩⟩⟩

variable {u : Config} {i : Line} {z x y q h : Tree}
  {l r : List Tree} {a rest : List Line}
theorem renew (m : Memory u z) (d : Big x) : Memory u (bridge z x) := by
  obtain ⟨r,h,w⟩ := m
  have k := w.size
  exact ⟨r,h,w.shift (Stacks.bb k d)
    ⟨fun _ b => ⟨_,move38 k b d⟩,fun _ b => ⟨_,move39 k b d⟩⟩⟩

def selected (i : Line) :=
  match i.edges with
  | [] => Input.A
  | e::_ => writer i.phase e
def issued (i : Line) :=
  match i.edges with
  | [] => []
  | e::_ => addition i.phase e
theorem splitPen (i : Line) (k : Big x) : Runs (pen i ⊛ x) (selected i ⊛ x) := by
  unfold pen selected
  cases i.edges with
  | nil => exact .refl _
  | cons u us =>
    cases us with
    | nil => exact .refl _
    | cons j js => exact Ledger.detach _ _ k (Safety.write i.phase j).1

theorem route (i : Line) (b : Bool) (c : Big y) (a : Big x) {p} (k : Big p)
    {w} (g : Beacon.Notes l w) :
    ∃ n r, Beacon.Notes r (Ledger.word (metadata i) b w) ∧
      LargePath 2 n (chain (stamp i (pen i) ⊛ ret y (response p x b)) l)
        (chain (selected i ⊛ ret y (response p x b)) r) := by
  have f := bret c (rhs a k b)
  obtain ⟨_,_,u,t⟩ := Ledger.note (metadata i) b (pen i) y p x f g
  obtain ⟨_,j⟩ := (Ledger.marker (metadata i) (pen i) f).trans (splitPen i f)
  obtain ⟨r,o,z⟩ := j.applyTo u
  exact ⟨_,r,o,Drive.comp t z⟩

theorem probeOff (f : i.probe ≠ 0) : enabled i u = false := by
  cases i with
  | old k =>
    have g : k.probe ≠ 0 := f
    cases u <;> simp [enabled,Rows.enabled,g]
  | separate | take => exact (f rfl).elim
theorem read (law : Reads) (d : rows = a ++ i::rest) (hist : History u r)
    (old : Stack .right (Orientation.bottom controller) r z) (k : Big x)
    (f : Pass .right x z) :
    ∃ y, Big y ∧ Runs (question i (address rest) ⊛ x)
      (x ⊛ response controller y (enabled i u)) := by
  by_cases g : i.probe = 0
  · obtain ⟨out,c⟩ := law hist d g
    have e := Machine.physical (Safety.prog rows) c (.nil k (.refl _ _)) (old.shift k f)
    cases j : enabled i u with
    | false =>
      rw [j] at e
      obtain ⟨y,h,t⟩ := e
      exact ⟨y,h.size,t⟩
    | true =>
      rw [j] at e
      obtain ⟨_,y,h,t⟩ := e
      exact ⟨y,h,t⟩
  · rw [probeOff g,question,ite_eq_right g]
    exact Machine.forward _ k

theorem writes (law : Writes) (j : i ∈ rows) :
    Machine.Eval (selected i) [] [] false (issued i) := by
  unfold selected issued
  cases h : i.edges with
  | nil => exact .miss []
  | cons e t => exact law i j e (by rw [h]; simp)
theorem write (law : Writes) (j : i ∈ rows)
    (old : Stack .right (Orientation.bottom controller) r z) (k : Big x) (f : Pass .right x z) :
    ∃ y, Stack .right (Orientation.bottom controller) (issued i ++ r) y ∧
      Runs (selected i ⊛ x) (x ⊛ t y) := by
  have g := Machine.frame (writes law j) r
  exact Machine.physical (Safety.prog rows) g (.nil k (.refl _ _)) (old.shift k f)

def carrier (u : Config) (i : Line) (rest : List Line) (z x : Tree) :=
  ret (Y (program rest) z) (response controller x (enabled i u))
theorem trial (query : Reads) (edit : Writes) (d : rows = a ++ i::rest)
    (hist : History u r) (old : Stack .right (Orientation.bottom controller) r z)
    (log : Beacon.Notes l u.out) :
    ∃ n l' x y, 0 < n ∧ Big x ∧
      Stack .right (Orientation.bottom controller) (issued i ++ r) y ∧
      Beacon.Notes l' (Ledger.word (metadata i) (enabled i u) u.out) ∧
      LargePath 2 n (cursor (i::rest) z l)
        (chain (carrier u i rest z x ⊛ t y) l') := by
  have b := old.size
  have p := Safety.prog rows
  have q := Safety.prog rest
  have h := Safety.broad i
  have f := bySnap q b
  have j := move31 b q h (Safety.query i (address rest))
  obtain ⟨x,g,k⟩ := read query d hist old (bk h f) (Route.saved b q h)
  obtain ⟨m,c⟩ := k.trans (Route.dispatch (enabled i u) h g f p)
  obtain ⟨l₁,o₁,t₁⟩ := (j.thenDo c).applyTo log
  obtain ⟨n,l₂,o₂,t₂⟩ := route i (enabled i u) f g p o₁
  have w : i ∈ rows := by rw [d]; simp
  have e := bret f (rhs g p (enabled i u))
  obtain ⟨y,s,k',out⟩ := write edit w old e (Route.returned b q g p (enabled i u))
  obtain ⟨l₃,o₃,t₃⟩ := out.applyTo o₂
  exact ⟨10+m+(n+k'),l₃,x,y,by omega,g,s,o₃,Drive.comp t₁ (Drive.comp t₂ t₃)⟩

theorem miss (r : Reads) (w : Writes) (d : rows = a ++ i::rest)
    (mem : Memory u z) (log : Beacon.Notes l u.out) (f : enabled i u = false) :
    ∃ k z' l', Memory u z' ∧ Beacon.Notes l' u.out ∧
      LargePath 2 k (cursor (i::rest) z l) (cursor rest z' l') := by
  obtain ⟨words,h,g⟩ := mem
  obtain ⟨n,l',x,y,_,bx,stack,note,path⟩ := trial r w d h g log
  unfold carrier at path
  rw [f] at path note
  have b := g.size
  have q := Safety.prog rest
  have byCarrier := stack.size
  have reset := (move25 bx (bySnap q b) byCarrier).thenDo (move35 b byCarrier q)
  obtain ⟨out,c,j⟩ := reset.applyTo note
  exact ⟨_,bridge z y,out,renew ⟨words,h,g⟩ byCarrier,c,Drive.comp path j⟩

theorem output {e : Action} {es} (h : i.edges = e::es) (a : allowed e u = true) :
    Ledger.word (metadata i) true u.out = (update i e u).out := by
  have m : e ∈ i.edges := by rw [h]; simp
  cases i with
  | old k =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    cases u with
    | load => contradiction
    | run s => rfl
  | separate =>
    have f : e = .separate := List.mem_singleton.mp m
    subst e
    cases u <;> rfl
  | take c =>
    have f : e = .take c := List.mem_singleton.mp m
    subst e
    cases u <;> rfl

theorem hit (r : Reads) (w : Writes) (d : rows = a ++ i::rest)
    (mem : Memory u z) (log : Beacon.Notes l u.out) (f : enabled i u = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e u = true) :
    ∃ k z' l', 0 < k ∧ Memory (update i e u) z' ∧ Beacon.Notes l' (update i e u).out ∧
      LargePath 2 k (cursor (i::rest) z l) (cursor rows z' l') := by
  obtain ⟨words,h,g⟩ := mem
  obtain ⟨n,l',x,y,positive,bx,stack,note,path⟩ := trial r w d h g log
  unfold carrier at path
  rw [f] at path note
  rw [output edge ok] at note
  rw [issued,edge] at stack
  have reset := move28 bx (bySnap (Safety.prog rest) g.size) stack.size (Safety.prog rows)
  obtain ⟨out,c,j⟩ := reset.applyTo note
  have pos : i ∈ rows := by rw [d]; simp
  exact ⟨n+16,y,out,by omega,⟨_,.write h pos f (by rw [edge]; simp) ok,stack⟩,c,Drive.comp path j⟩

#print axioms Fixed50.Trial.init
#print axioms Fixed50.Trial.renew
#print axioms Fixed50.Trial.read
#print axioms Fixed50.Trial.route
#print axioms Fixed50.Trial.writes
#print axioms Fixed50.Trial.trial
#print axioms Fixed50.Trial.miss
#print axioms Fixed50.Trial.output
#print axioms Fixed50.Trial.hit
end Fixed50.Trial
