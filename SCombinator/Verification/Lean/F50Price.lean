import F50Trial

/- Lower bound for every successful query, with its physical witness.
   Failed queries are included only to make the induction general. -/
namespace Fixed50.Price
open Bare Bare.Tree Relay Input Engine Drive Stacks
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m k : Nat} {x y z p q h a : Tree} {l r o : List Tree} {b : Bool}

def Spent (n : Nat) (x y : Tree) := ∃ k, n ≤ k ∧ Moves k x y
theorem lower (t : Moves n x y) : Spent n x y := ⟨_,Nat.le_refl _,t⟩
theorem someRun (t : Runs x y) : Spent 0 x y := by
  obtain ⟨n,d⟩ := t
  exact ⟨n,Nat.zero_le _,d⟩
theorem Spent.add (t : Spent n x y) (u : Spent m y z) : Spent (n+m) x z := by
  obtain ⟨i,f,g⟩ := t
  obtain ⟨j,h,e⟩ := u
  exact ⟨i+j,Nat.add_le_add f h,g.thenDo e⟩
theorem Spent.weaken (t : Spent n x y) (e : m ≤ n) : Spent m x y := by
  obtain ⟨i,f,g⟩ := t
  exact ⟨i,Nat.le_trans e f,g⟩

/-- B uses 25 contractions. Unwrapping the right cell adds three more.
    The two blocks are disjoint, even if the transfer between them is empty. -/
theorem take (u : Stack .left p l x) (v : Stack .right q (h::r) x) :
    ∃ z, Stack .left p l z ∧ Stack .right q r z ∧ Spent 28 (B ⊛ x) (h ⊛ z) := by
  cases v with
  | cons c f d e =>
    have g := d.size
    have i := bv g (bd c)
    exact ⟨_,u.shift i ⟨fun _ j => ⟨_,move13 g c j⟩,fun _ _ m j => ⟨_,move14 g c j m⟩⟩,
      d.shift i ⟨fun _ j => ⟨_,move15 g c j⟩,fun _ j => ⟨_,move16 g c j⟩⟩,
      ((lower (move3 c)).add (someRun (e.1 _ c))).add (lower (move5 g (bd c) f))⟩

def EndAt (k : Nat) (p q : Tree) (b : Bool) (o : List Tree) (s : Tree) : Prop :=
  bif b then o=[] ∧ ∃ x, Big x ∧ Spent k s (q ⊛ rho p x)
  else ∃ x, Stack .right (Orientation.bottom p) o x ∧ Spent k s (q ⊛ t x)
theorem before (c : Spent n x y) (d : EndAt m p q b o y) (e : k≤n+m) :
    EndAt k p q b o x := by
  cases b
  · obtain ⟨a,g,f⟩ := d
    exact ⟨a,g,(c.add f).weaken e⟩
  · obtain ⟨j,a,g,f⟩ := d
    exact ⟨j,a,g,(c.add f).weaken e⟩

def minimum (b : Bool) (r : List Tree) := bif b then 28*r.length else 0

theorem pushBound (b : Bool) (h : Tree) (r : List Tree) :
    minimum b r ≤ 6+minimum b (h::r) := by
  cases b <;> simp [minimum]; omega
theorem popBound (b : Bool) (h : Tree) (r : List Tree) :
    minimum b (h::r) ≤ 28+minimum b r := by
  cases b <;> simp [minimum]; omega

theorem physical (bp : Big p) (e : Machine.Eval a l r b o)
    (u : Stack .left q l x) (v : Stack .right (Orientation.bottom p) r x) :
    EndAt (minimum b r) p q b o (a ⊛ x) := by
  induction e generalizing x with
  | put h f _ ih =>
    refine before (lower (move1 u.size h f)) (ih (u.push h) (v.push h)) ?_
    exact pushBound _ _ _
  | left _ ih =>
    obtain ⟨_,d,g,c⟩ := takeLeft u v
    exact before (someRun c) (ih d g) (by omega)
  | right _ ih =>
    obtain ⟨_,d,g,c⟩ := take u v
    refine before c (ih d g) ?_
    exact popBound _ _ _
  | peek _ ih =>
    obtain ⟨_,d,g,c⟩ := Stacks.peek u v
    exact before (someRun c) (ih d g) (by omega)
  | miss =>
    exact ⟨x,v,someRun (Runs.trans ⟨_,move2 u.size⟩ (u.empty.1 x u.size))⟩
  | hit =>
    have g := Runs.trans ⟨_,move3 u.size⟩ (v.empty.1 x u.size)
    have j := g.trans ⟨_,move32 u.size bp⟩
    exact ⟨rfl,x,u.size,someRun (j.trans (u.empty.2 p x bp u.size))⟩

#print axioms Fixed50.Price.lower
#print axioms Fixed50.Price.someRun
#print axioms Fixed50.Price.Spent.add
#print axioms Fixed50.Price.Spent.weaken
#print axioms Fixed50.Price.take
#print axioms Fixed50.Price.before
#print axioms Fixed50.Price.physical
end Fixed50.Price
