import F50Retain
import F50ExactMemory

/- The note in the right argument can be proved by inspecting the route
   of the writer, independently of the shape of the external log. -/
namespace Fixed50.Logbook
open Bare Bare.Tree Relay Physical Boundaries Engine Drive Stacks Trial
open _root_.Relay.Ledger (response rhs)
open Growth (LargePath)
open Contract (chain)
open Safety (metadata cursor)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def archive (w : Word) (js : List Nat) := ExactMemory.after (data w) js

def At (w : Word) (js : List Nat) (d : List Line) (s : Config) (x : Tree) :=
  ∃ z l, History s (archive w js) ∧
    Stack .right (Orientation.bottom controller) (archive w js) z ∧ Beacon.Notes l s.out ∧ Clean.Good x ∧
    Votes.Seen z (Safety.body w) js d s.out ∧ x = cursor d z l

variable {u : Config} {i : Line} {z x : Tree} {w : Word} {js : List Nat}
  {l r : List Tree} {a rest : List Line}

theorem forget (h : At w js rest u x) : Simulation.At rest u x := by
  obtain ⟨z,l,m,a,j,g,_,v⟩ := h
  exact ⟨z,l,⟨_,m,a⟩,j,g,v⟩

theorem shot (query : Reads) (edit : Writes) (d : rows = a ++ i::rest)
    (hist : History u r) (old : Stack .right (Orientation.bottom controller) r z)
    (log : Beacon.Notes l u.out) :
    ∃ n l' x y, 0 < n ∧ Big x ∧
      Stack .right (Orientation.bottom controller) (issued i ++ r) y ∧
      Votes.pair y = Votes.pair (carrier u i rest z x) ∧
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
  obtain ⟨y,s,bill,k',out⟩ := Retain.writer edit w old e (Route.returned b q g p (enabled i u))
  obtain ⟨l₃,o₃,t₃⟩ := out.applyTo o₂
  exact ⟨10+m+(n+k'),l₃,x,y,by omega,g,s,bill,o₃,Drive.comp t₁ (Drive.comp t₂ t₃)⟩


theorem missStep (p : Simulation.Laws) (d : rows = a ++ i::rest)
    (h : At w js (i::rest) u x) (f : enabled i u = false) :
    ∃ k y, 0 < k ∧ Beacon.Trace k x y ∧ At w js rest u y := by
  obtain ⟨z,l,hist,g,log,clean,bill,rfl⟩ := h
  obtain ⟨n,l',x,y,pos,bx,stack,_,note,path⟩ := shot p.reads p.writes d hist g log
  unfold carrier at path
  rw [f] at path note
  have b := g.size
  have q := Safety.prog rest
  have reset := (move25 bx (bySnap q b) stack.size).thenDo (move35 b stack.size q)
  obtain ⟨out,c,j⟩ := reset.applyTo note
  obtain ⟨t,v⟩ := Clean.trace clean (Drive.comp path j)
  exact ⟨_,_,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),t,bridge z y,out,
    hist,g.shift (bb b stack.size)
      ⟨fun _ a => ⟨_,move38 b a stack.size⟩,fun _ a => ⟨_,move39 b a stack.size⟩⟩,
    c,v,Votes.miss d bill y,rfl⟩

theorem winStep (p : Simulation.Laws) (d : rows = a ++ i::rest)
    (h : At w js (i::rest) u x) (f : enabled i u = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e u = true) :
    ∃ k y, 0 < k ∧ Beacon.Trace k x y ∧
      At w (js++[i.tag]) rows (update i e u) y := by
  obtain ⟨z,l,hist,g,log,clean,bill,rfl⟩ := h
  obtain ⟨n,l',x,y,pos,bx,stack,paid,note,path⟩ := shot p.reads p.writes d hist g log
  unfold carrier at path paid
  rw [f] at path paid note
  rw [Trial.output edge ok] at note
  rw [issued,edge] at stack
  have reset := move28 bx (bySnap (Safety.prog rest) g.size) stack.size (Safety.prog rows)
  obtain ⟨out,c,j⟩ := reset.applyTo note
  have seen : i ∈ rows := by rw [d];simp
  have row : archive w (js++[i.tag]) = addition i.phase e ++ archive w js := by
    unfold archive
    rw [ExactMemory.concat]
    change ExactMemory.push i.tag _ = _
    rw [ExactMemory.push,ExactMemory.unique seen inventory.2.1,issued,edge]
  obtain ⟨t,v⟩ := Clean.trace clean (Drive.comp path j)
  refine ⟨n+16,_,by omega,t,y,out,?_,?_,c,v,?_,rfl⟩
  · rw [row]
    exact .write hist seen f (by rw [edge];simp) ok
  · rw [row]
    exact stack
  have seenNext := Votes.transport paid (Votes.win d bill x)
  rw [Trial.output edge ok] at seenNext
  exact seenNext

#print axioms Fixed50.Logbook.forget
#print axioms Fixed50.Logbook.shot
#print axioms Fixed50.Logbook.missStep
#print axioms Fixed50.Logbook.winStep
end Fixed50.Logbook
