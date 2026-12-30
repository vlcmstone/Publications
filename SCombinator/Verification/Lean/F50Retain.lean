import F50Votes

/- The operational content of RelayStacks, retaining the specific carrier.
   The existential Stack projection by itself would forget this datum. -/
namespace Fixed50.Retain
open Bare Bare.Tree Relay Physical Engine Drive Input Stacks
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {x y z p q h k : Tree} {l r o : List Tree} {b : Bool}

theorem throughLeft (u : Stack .left p (h::l) x) (v : Stack .right q r x) :
    ∃ z, Stack .left p l z ∧ Stack .right q r z ∧ Votes.pair z = Votes.pair x ∧ Runs (A ⊛ x) (h ⊛ z) := by
  cases u with
  | cons a f b c =>
    have g := b.size
    have i := bv g (bt a)
    exact ⟨_,b.shift i ⟨fun _ j => ⟨_,move9 g a j⟩,fun _ _ m j => ⟨_,move10 g a j m⟩⟩,
      v.shift i ⟨fun _ j => ⟨_,move11 g a j⟩,fun _ j => ⟨_,move12 g a j⟩⟩,
      rfl,(Runs.trans ⟨_,move2 a⟩ (c.1 _ a)).trans ⟨_,move5 g (bt a) f⟩⟩
theorem throughRight (u : Stack .left p l x) (v : Stack .right q (h::r) x) :
    ∃ z, Stack .left p l z ∧ Stack .right q r z ∧ Votes.pair z = Votes.pair x ∧ Runs (B ⊛ x) (h ⊛ z) := by
  cases v with
  | cons a f b c =>
    have g := b.size
    have i := bv g (bd a)
    exact ⟨_,u.shift i ⟨fun _ j => ⟨_,move13 g a j⟩,fun _ _ m j => ⟨_,move14 g a j m⟩⟩,
      b.shift i ⟨fun _ j => ⟨_,move15 g a j⟩,fun _ j => ⟨_,move16 g a j⟩⟩,
      rfl,(Runs.trans ⟨_,move3 a⟩ (c.1 _ a)).trans ⟨_,move5 g (bd a) f⟩⟩
theorem throughPeek (u : Stack .left p l x) (v : Stack .right q (h::r) x) :
    ∃ z, Stack .left p l z ∧ Stack .right q (h::r) z ∧ Votes.pair z = Votes.pair x ∧ Runs (G ⊛ x) (h ⊛ z) := by
  have old := v
  cases v with
  | cons a f b c =>
    have g := b.size
    have i := bv g (be a)
    exact ⟨_,u.shift i ⟨fun _ j => ⟨_,move17 g a j⟩,fun _ _ m j => ⟨_,move18 g a j m⟩⟩,
      old.shift i ⟨fun _ j => ⟨_,move19 g a j⟩,fun _ j => ⟨_,move20 g a j⟩⟩,
      rfl,(Runs.trans ⟨_,move4 a⟩ (c.2 _ a)).trans ⟨_,move5 g (be a) f⟩⟩


/-- On a left exit the right bottom is never opened. The result
    therefore holds for any choice of q. -/
theorem physical (g : Machine.Eval k l r b o) (hb : b = false)
    (u : Stack .left p l x) (v : Stack .right q r x) :
    ∃ z, Stack .right q o z ∧ Votes.pair z = Votes.pair x ∧
      Runs (k ⊛ x) (p ⊛ t z) := by
  induction g generalizing x with
  | put a f _ ih =>
    obtain ⟨z,s,j,d⟩ := ih hb (u.push a) (v.push a)
    exact ⟨z,s,j,Runs.trans ⟨_,move1 u.size a f⟩ d⟩
  | left _ ih =>
    obtain ⟨_,a,f,j,c⟩ := throughLeft u v
    obtain ⟨z,s,i,d⟩ := ih hb a f
    exact ⟨z,s,i.trans j,c.trans d⟩
  | right _ ih =>
    obtain ⟨_,a,f,j,c⟩ := throughRight u v
    obtain ⟨z,s,i,d⟩ := ih hb a f
    exact ⟨z,s,i.trans j,c.trans d⟩
  | peek _ ih =>
    obtain ⟨_,a,f,j,c⟩ := throughPeek u v
    obtain ⟨z,s,i,d⟩ := ih hb a f
    exact ⟨z,s,i.trans j,c.trans d⟩
  | miss => exact ⟨x,v,rfl,Runs.trans ⟨_,move2 u.size⟩ (u.empty.1 x u.size)⟩
  | hit => cases hb

theorem writer {i : Line} (law : Boundaries.Writes) (j : i ∈ rows)
    (old : Stack .right (Orientation.bottom controller) r z) (a : Big x) (f : Pass .right x z) :
    ∃ y, Stack .right (Orientation.bottom controller) (Trial.issued i ++ r) y ∧
      Votes.pair y = Votes.pair x ∧ Runs (Trial.selected i ⊛ x) (x ⊛ t y) :=
  physical (Machine.frame (Trial.writes law j) r) rfl
    (.nil a (.refl _ _)) (old.shift a f)

#print axioms Fixed50.Retain.throughLeft
#print axioms Fixed50.Retain.throughRight
#print axioms Fixed50.Retain.throughPeek
#print axioms Fixed50.Retain.physical
#print axioms Fixed50.Retain.writer
end Fixed50.Retain
