import F50Future
import F50Potential

/- Every assumption on the initial list is forward-looking. The controller
   uses no proof of its provenance or of any unrequested guard. -/
namespace Fixed50.Protocol
open Bare Bare.Tree Relay Physical Engine Drive Stacks
open Relay.Ledger (response rhs)
open Fixed50.Future (Ready Silent)
open Safety (cursor)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def At (t : List Line) (s : Config) (r : List Tree) (x : Tree) :=
  ∃ z l, Ready s r ∧ Stack .right (Orientation.bottom controller) r z ∧
    Beacon.Notes l s.out ∧ Clean.Good x ∧ x = cursor t z l

inductive Outcome (s : Config) (i : Line) (t : List Line) (r : List Tree) :
    List Line → Config → List Tree → Nat → Prop where
  | miss : enabled i s = false → Outcome s i t r t s r (Potential.miss i)
  | hit {e es} : enabled i s = true → i.edges = e::es → allowed e s = true →
      Outcome s i t r rows (update i e s) (Trial.issued i ++ r)
        (26+28*r.length+Potential.extra i)

variable {s u : Config} {i : Line} {a b d t : List Line} {x y z : Tree} {r : List Tree}

theorem ask (row : rows = a ++ i::t) (f : Silent s a)
    (g : Ready s r) (old : Stack .right (Orientation.bottom controller) r z)
    (k : Big x) (h : Pass .right x z) :
    ∃ v, Big v ∧ Price.Spent (Potential.query (enabled i s) r) (question i (address t) ⊛ x)
      (x ⊛ response controller v (enabled i s)) := by
  by_cases e : i.probe = 0
  · obtain ⟨_,q⟩ := (Future.closed g).1 row f e
    exact Potential.answer (Safety.prog rows) q (old.shift k h)
  · rw [Trial.probeOff e,question,ite_eq_right e]
    exact Potential.probe _ k

/-- Each action, including the second writer of 8, may be installed on a
    carrier implementing the same right projection. This is a local call
    to the specified writer. The H scan itself always takes the first. -/
theorem edit {e : Action} (g : Ready s r)
    (old : Stack .right (Orientation.bottom controller) r z)
    (k : Big x) (h : Pass .right x z) (v : Future.Choice s i e) :
    Ready (update i e s) (addition i.phase e ++ r) ∧
    ∃ y, Stack .right (Orientation.bottom controller) (addition i.phase e ++ r) y ∧
      Runs (writer i.phase e ⊛ x) (x ⊛ Engine.t y) := by
  obtain ⟨a,t,d,_⟩ := v.reached
  have j : i ∈ rows := by rw [d];simp
  have w := Machine.frame (Future.writers i j e v.edge) r
  exact ⟨(Future.closed g).2 v, Machine.physical (Safety.prog rows) w
    (.nil k (.refl _ _)) (old.shift k h)⟩

theorem line {w : List Tree} {cost : Nat} (row : rows = a ++ i::t)
    (prior : Silent s a) (h : At (i::t) s r x) (result : Outcome s i t r d u w cost) :
    ∃ n y, cost ≤ n ∧ Beacon.Trace n x y ∧ At d u w y := by
  obtain ⟨z,l,inv,old,log,clean,rfl⟩ := h
  have b := old.size
  have p := Safety.prog rows
  have q := Safety.prog t
  have h := Safety.broad i
  have f := bySnap q b
  have j := move31 b q h (Safety.query i (address t))
  obtain ⟨v,g,k⟩ := ask row prior inv old (bk h f) (Route.saved b q h)
  obtain ⟨m,pay,c⟩ := k.add (Potential.send (enabled i s) h g f p)
  obtain ⟨l₁,o₁,t₁⟩ := (j.thenDo c).applyTo log
  obtain ⟨n,l₂,o₂,t₂⟩ := Trial.route i (enabled i s) f g p o₁
  have mem : i ∈ rows := by rw [row];simp
  have retBig := bret f (rhs g p (enabled i s))
  obtain ⟨y,stack,k',mark,out⟩ := Potential.write Future.writers mem old retBig
    (Route.returned b q g p (enabled i s))
  obtain ⟨l₃,o₃,t₃⟩ := out.applyTo o₂
  have path := Drive.comp t₁ (Drive.comp t₂ t₃)
  have byWriter := stack.size
  cases result with
  | miss off =>
    rw [off] at path o₃ pay
    change 3+11 ≤ m at pay
    unfold Potential.ink at mark
    unfold Potential.miss
    have reset := (move25 g f byWriter).thenDo (move35 b byWriter q)
    obtain ⟨last,note,endPath⟩ := reset.applyTo o₃
    have saved := old.shift (Stacks.bb b byWriter)
      ⟨fun _ h => ⟨_,move38 b h byWriter⟩,fun _ h => ⟨_,move39 b h byWriter⟩⟩
    obtain ⟨tr,c'⟩ := Clean.trace clean (Drive.comp path endPath)
    exact ⟨10+m+(n+k')+22,_,by omega,tr,bridge z y,last,inv,saved,note,c',rfl⟩
  | @hit e es onRow edge ok =>
    rw [onRow] at path o₃ pay
    change 39 + 28*r.length + 13 ≤ m at pay
    unfold Potential.ink at mark
    unfold Potential.extra
    rw [Trial.output edge ok] at o₃
    have reset := move28 g f byWriter p
    obtain ⟨last,note,endPath⟩ := reset.applyTo o₃
    obtain ⟨tr,c'⟩ := Clean.trace clean (Drive.comp path endPath)
    have chosen : Ready (update i e s) (Trial.issued i ++ r) := by
      rw [Trial.issued,edge]
      intro u w d
      exact Future.branch row prior onRow (e:=e) (by rw [edge];simp) ok inv d
    exact ⟨10+m+(n+k')+16,_,by omega,tr,y,last,chosen,stack,note,c',rfl⟩

theorem startAt (p z : Word) :
    ∃ x, Beacon.Trace 10 (Safety.core (channel p z)) x ∧ At rows (start p z) (data (channel p z)) x := by
  let w := channel p z
  have b := Safety.prog rows
  have g := Safety.loaded w
  have k := Safety.head w
  have m : Stack .right (Orientation.bottom controller) (data w) (Safety.body w) :=
    Machine.load (Stacks.bottom b) (Safety.large w)
  obtain ⟨l,c,t,h⟩ := Safety.beginAt w
  exact ⟨_,t,_,l,Future.initial p z,m.shift k
    ⟨fun _ a => ⟨_,move7 b g a⟩,fun _ a => ⟨_,move8 b g a⟩⟩,c,h,rfl⟩

theorem active (h : At t s r x) : 3 ≤ LeftmostH.ar x := by
  obtain ⟨z,l,_,_,_,_,rfl⟩ := h
  rw [cursor,LeftmostH.width]
  exact Nat.le_trans (Physical.active t _) (Nat.le_add_right _ _)

#print axioms Fixed50.Protocol.ask
#print axioms Fixed50.Protocol.edit
#print axioms Fixed50.Protocol.line
#print axioms Fixed50.Protocol.startAt
#print axioms Fixed50.Protocol.active
end Fixed50.Protocol
