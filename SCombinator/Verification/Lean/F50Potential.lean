import F50Price

/- Price both consumption and production in the unshared list semantics.
   Every installation pushes on both sides. Every left word must be
   consumed. The growth estimate is on contraction counts, not bytes. -/
namespace Fixed50.Potential
open Bare Bare.Tree Relay Input Engine Drive Stacks Physical
open Fixed50.Price (Spent EndAt lower before someRun)
open Relay.Ledger (response)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

variable {a h x y p q : Tree} {l r o : List Tree} {b : Bool}

def fee (b : Bool) (l r o : List Tree) :=
  (bif b then 39 else 3) + 6*l.length + 28*(r.length-o.length) + 12*(o.length-r.length)

theorem left (u : Stack .left p (h::l) x) (v : Stack .right q r x) :
    ∃ z, Stack .left p l z ∧ Stack .right q r z ∧ Spent 6 (A ⊛ x) (h ⊛ z) := by
  cases u with
  | cons c f d e =>
    have g := d.size
    have i := bv g (bt c)
    exact ⟨_,d.shift i ⟨fun _ j => ⟨_,move9 g c j⟩,fun _ _ m j => ⟨_,move10 g c j m⟩⟩,
      v.shift i ⟨fun _ j => ⟨_,move11 g c j⟩,fun _ j => ⟨_,move12 g c j⟩⟩,
      ((lower (move2 c)).add (someRun (e.1 _ c))).add (lower (move5 g (bt c) f))⟩

theorem put (h : Tree) : fee b l r o ≤ 6 + fee b (h::l) (h::r) o := by
  simp only [fee,List.length_cons]
  omega
theorem pop (h : Tree) : fee b l (h::r) o ≤ 28 + fee b l r o := by
  simp only [fee,List.length_cons]
  omega
theorem consume (h : Tree) : fee b (h::l) r o ≤ 6 + fee b l r o := by
  simp only [fee,List.length_cons]
  omega

theorem physical (bp : Big p) (e : Machine.Eval a l r b o)
    (u : Stack .left q l x) (v : Stack .right (Orientation.bottom p) r x) :
    EndAt (fee b l r o) p q b o (a ⊛ x) := by
  induction e generalizing x with
  | put h f _ ih =>
    exact before (lower (move1 u.size h f)) (ih (u.push h) (v.push h)) (put _)
  | left _ ih =>
    obtain ⟨_,d,g,c⟩ := left u v
    exact before c (ih d g) (consume _)
  | right _ ih =>
    obtain ⟨_,d,g,c⟩ := Price.take u v
    exact before c (ih d g) (pop _)
  | peek _ ih =>
    obtain ⟨_,d,g,c⟩ := Stacks.peek u v
    exact before (someRun c) (ih d g) (by omega)
  | miss r =>
    have j := (lower (move2 u.size)).add (someRun (u.empty.1 x u.size))
    exact ⟨x,v,j.weaken (by simp [fee])⟩
  | hit =>
    have g := (lower (move3 u.size)).add (someRun (v.empty.1 x u.size))
    have j := (g.add (lower (move32 u.size bp))).add (someRun (u.empty.2 p x bp u.size))
    exact ⟨rfl,x,u.size,j⟩

def query (b : Bool) (r : List Tree) := bif b then 39 + 28*r.length else 3
def dispatch (b : Bool) := bif b then 13 else 11
def ink (i : Line) := 3+12*(Trial.issued i).length
def miss (i : Line) := 49+12*(Trial.issued i).length
def extra (i : Line) := 55+12*(Trial.issued i).length

theorem answer (bp : Big p) (e : Machine.Eval a [] r b o)
    (v : Stack .right (Orientation.bottom p) r x) :
    ∃ y, Big y ∧ Spent (query b r) (a ⊛ x) (x ⊛ response p y b) := by
  have j := physical bp e (.nil v.size (.refl _ _)) v
  cases b with
  | false =>
    obtain ⟨y,d,g⟩ := j
    exact ⟨y,d.size,g.weaken (by simp [fee,query]; omega)⟩
  | true =>
    obtain ⟨rfl,y,f,g⟩ := j
    exact ⟨y,f,g.weaken (by simp [fee,query])⟩

theorem send (b : Bool) (g : Big h) (f : Big x) (c : Big y) (k : Big p) :
    Spent (dispatch b) (K h y ⊛ response p x b) (h ⊛ ret y (response p x b)) := by
  cases b
  · exact lower (move33 c f g)
  · exact lower (move34 c f k g)

theorem probe (w : Word) (a : Big x) :
    ∃ z, Big z ∧ Spent 3 (Compile.probe w ⊛ x) (x ⊛ t z) := by
  induction w generalizing x with
  | nil => exact ⟨x,a,lower (move2 a)⟩
  | cons b w ih =>
    have k : Big (Compile.probe w) := by
      refine ⟨Fabric.probeOK w,?_⟩
      cases w with
      | nil => exact Engine.base.2
      | cons c w => cases c <;> intro e <;> cases e
    cases b
    · obtain ⟨z,g,h⟩ := ih a
      exact ⟨z,g,((lower (move41 a k)).add h).weaken (by decide)⟩
    · obtain ⟨z,g,h⟩ := ih (extend Well.eff a)
      have e := ((lower (move42 a k)).add h).add (lower (move43 a (bt g)))
      exact ⟨z,g,e.weaken (by decide)⟩

theorem write {i : Line} (law : Boundaries.Writes) (j : i ∈ rows) {z : Tree}
    (old : Stack .right (Orientation.bottom controller) r z) (k : Big x) (f : Pass .right x z) :
    ∃ y, Stack .right (Orientation.bottom controller) (Trial.issued i ++ r) y ∧
      Spent (ink i) (Trial.selected i ⊛ x) (x ⊛ t y) := by
  have g := Machine.frame (Trial.writes law j) r
  have e := physical (Safety.prog rows) g (.nil k (.refl _ _)) (old.shift k f)
  obtain ⟨y,c,h⟩ := e
  exact ⟨y,c,h.weaken (by simp [fee,ink])⟩

#print axioms Fixed50.Potential.left
#print axioms Fixed50.Potential.put
#print axioms Fixed50.Potential.pop
#print axioms Fixed50.Potential.consume
#print axioms Fixed50.Potential.physical
#print axioms Fixed50.Potential.answer
#print axioms Fixed50.Potential.send
#print axioms Fixed50.Potential.probe
#print axioms Fixed50.Potential.write
end Fixed50.Potential
