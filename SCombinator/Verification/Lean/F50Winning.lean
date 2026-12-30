import F50Price
import F50Simulation

/- Carry the right list itself through each failed trial. Its length
   alone does not suffice to instantiate the next physical question. -/
namespace Fixed50.Price
open Bare Bare.Tree Relay Physical Boundaries Engine Drive Stacks
open Relay.Ledger (response rhs)
open Growth (LargePath)
open Contract (chain)
open Safety (metadata cursor)
open Trial (selected issued carrier)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {u : Config} {i : Line} {z x : Tree} {l r : List Tree} {a rest : List Line}
theorem payment (law : Reads) (d : rows = a ++ i::rest) (hist : History u r)
    (old : Stack .right (Orientation.bottom controller) r z) (k : Big x)
    (f : Pass .right x z) (h : enabled i u = true) :
    ∃ y, Big y ∧ Spent (28*r.length) (question i (address rest) ⊛ x)
      (x ⊛ response controller y (enabled i u)) := by
  have off : i.probe = 0 := by
    by_contra g
    have e := Trial.probeOff (u:=u) g
    rw [h] at e
    contradiction
  obtain ⟨o,c⟩ := law hist d off
  rw [h] at c ⊢
  obtain ⟨_,y,b,v⟩ := physical (Safety.prog rows) c (.nil k (.refl _ _)) (old.shift k f)
  exact ⟨y,b,v⟩

theorem win (p : Simulation.Laws) (d : rows = a ++ i::rest)
    (hist : History u r) (old : Stack .right (Orientation.bottom controller) r z)
    (log : Beacon.Notes l u.out) (h : enabled i u = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e u = true) :
    ∃ n y l', 26 + 28*r.length ≤ n ∧
      History (update i e u) (issued i ++ r) ∧
      Stack .right (Orientation.bottom controller) (issued i ++ r) y ∧
      Beacon.Notes l' (update i e u).out ∧
      LargePath 2 n (cursor (i::rest) z l) (cursor rows y l') := by
  have b := old.size
  have bp := Safety.prog rows
  have q := Safety.prog rest
  have j := Safety.broad i
  have f := bySnap q b
  have t₀ := move31 b q j (Safety.query i (address rest))
  obtain ⟨x,g,k⟩ := payment p.reads d hist old (bk j f) (Route.saved b q j) h
  obtain ⟨m,pay,c⟩ := k.add (someRun (Route.dispatch (enabled i u) j g f bp))
  obtain ⟨l₁,o₁,t₁⟩ := (t₀.thenDo c).applyTo log
  obtain ⟨n,l₂,o₂,t₂⟩ := Trial.route i (enabled i u) f g bp o₁
  have w : i ∈ rows := by rw [d]; simp
  have f' := bret f (rhs g bp (enabled i u))
  obtain ⟨y,s,k',out⟩ := Trial.write p.writes w old f' (Route.returned b q g bp (enabled i u))
  obtain ⟨l₃,o₃,t₃⟩ := out.applyTo o₂
  have path := Drive.comp t₁ (Drive.comp t₂ t₃)
  rw [h] at path o₃
  rw [Trial.output edge ok] at o₃
  have reset := move28 g f s.size bp
  obtain ⟨last,note,endPath⟩ := reset.applyTo o₃
  refine ⟨10+m+(n+k')+16,y,last,by omega,?_,s,note,Drive.comp path endPath⟩
  rw [issued,edge]
  exact .write hist w h (by rw [edge]; simp) ok

def At (t : List Line) (s : Config) (r : List Tree) (x : Tree) :=
  ∃ z l, History s r ∧ Stack .right (Orientation.bottom controller) r z ∧
    Beacon.Notes l s.out ∧ Clean.Good x ∧ x=cursor t z l

theorem At.forget {s r t x} (h : At t s r x) : Simulation.At t s x := by
  obtain ⟨z,l,u,v,w,g,e⟩ := h
  exact ⟨z,l,⟨r,u,v⟩,w,g,e⟩

theorem skip (p : Simulation.Laws) (d : rows = a ++ i::rest)
    (t : At (i::rest) u r x) (h : enabled i u = false) :
    ∃ k y, Beacon.Trace k x y ∧ At rest u r y := by
  obtain ⟨z,l,hist,g,log,c,rfl⟩ := t
  obtain ⟨n,l',x,y,_,bx,stack,note,path⟩ := Trial.trial p.reads p.writes d hist g log
  unfold carrier at path
  rw [h] at path note
  have b := g.size
  have q := Safety.prog rest
  have v := stack.size
  have reset := (move25 bx (bySnap q b) v).thenDo (move35 b v q)
  obtain ⟨out,note',j⟩ := reset.applyTo note
  obtain ⟨tr,c'⟩ := Clean.trace c (Drive.comp path j)
  have old := g.shift (Stacks.bb b v)
    ⟨fun _ a => ⟨_,move38 b a v⟩,fun _ a => ⟨_,move39 b a v⟩⟩
  exact ⟨_,_,tr,bridge z y,out,hist,old,note',c',rfl⟩

theorem bypass (p : Simulation.Laws) {b} (cut : rows = a ++ b ++ rest)
    (f : ∀ i ∈ b, enabled i u = false) (t : At (b++rest) u r x) :
    ∃ k y, Beacon.Trace k x y ∧ At rest u r y := by
  induction b generalizing a x with
  | nil => exact ⟨0,x,.nil _,t⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++rest) := by simpa [List.append_assoc] using cut
    obtain ⟨n,y,g,z⟩ := skip p pos t (f i (by simp))
    have next : rows = (a++[i]) ++ b ++ rest := by simpa [List.append_assoc] using pos
    obtain ⟨m,v,j,k⟩ := ih next (fun i a => f i (List.mem_cons_of_mem _ a)) z
    exact ⟨n+m,v,g.comp j,k⟩

#print axioms Fixed50.Price.payment
#print axioms Fixed50.Price.win
#print axioms Fixed50.Price.At.forget
#print axioms Fixed50.Price.skip
#print axioms Fixed50.Price.bypass
end Fixed50.Price
