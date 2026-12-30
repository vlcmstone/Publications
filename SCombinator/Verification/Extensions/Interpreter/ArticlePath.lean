import ArticleLane
import ArticleShadow

namespace ArticlePath
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

def Path (c t : C) := ∃ n, Walk c n t
variable {c t u : C} {n : Nat}
theorem walk (w : Walk c n t) : Path c t := ⟨_,w⟩
theorem Path.trans (a : Path c t) (b : Path t u) : Path c u := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,g⟩ := b
  exact walk (concat h g)
theorem Path.refl (c : C) : Path c c := walk (.done c)
theorem Path.prepend (q : Label) (w d : Bool)
    (a : ArticleTable.slotMatches c.q.val c.a.toNat w.toNat d.toNat q.val=true)
    (b : Path (Tape.move c q w d) t) : Path c t := by
  obtain ⟨_,h⟩ := b
  exact walk (single q w d a h)

def gap : Option Bool → Label
  | none => 322
  | some false => 306
  | some true => 369

def space : Option Bool → Label
  | none => 292
  | some false => 339
  | some true => 401

def trail : Word → Word → Word
  | [],r => true::false::r
  | b::w,r => false::true::true::b::(z 4++trail w r)

def stage (k : Nat) (u l r : Word) : C :=
  position 193 (true::l) (z k++trail u r)

theorem shift (k : Nat) (r : Word) : false::(z k++r)=z (k+1)++r := by
  rw [z,z,List.replicate_succ];rfl

theorem joinZeros (i k : Nat) (r : Word) :
    z i++(z k++r)=z (i+k)++r := by
  simp only [← List.append_assoc,z,List.replicate_add]

theorem finishPop (k : Nat) (l r : Word) :
    Path (stage k [] l r) (face (gap none) (true::l) (z (k+2)++r)) := by
  refine (walk (ArticleShadow.along 193 k (true::l) (false::r) (by decide +kernel))).trans ?_
  refine Path.prepend 675 false true (show ArticleTable.slotMatches 193 1 0 1 675=true by decide +kernel) ?_
  refine Path.prepend 322 false false (show ArticleTable.slotMatches 675 0 0 0 322=true by decide +kernel) ?_
  change Path (face 322 (false::(z k++true::l)) (false::r)) _
  rw [shift,← ArticleShadow.zeros (k+1)]
  exact walk (ArticleShadow.across 322 (k+1) l (false::r) (by decide +kernel))

theorem pop (k : Nat) (b : Bool) (u l r : Word) :
    Path (stage k (b::u) l r)
      (face (gap (some b)) (true::l) (z (k+8)++trail u r)) := by
  unfold stage
  rw [trail,ArticleShadow.zeros]
  refine (walk (ArticleShadow.along 193 (k+1) (true::l) (true::b::(z 4++trail u r))
    (by decide +kernel))).trans ?_
  refine Path.prepend 675 false true (show ArticleTable.slotMatches 193 1 0 1 675=true by decide +kernel) ?_
  refine Path.prepend 692 false true (show ArticleTable.slotMatches 675 1 0 1 692=true by decide +kernel) ?_
  refine Path.prepend (gap (some b)) false false
    (show ArticleTable.slotMatches 692 b.toNat 0 0 (gap (some b)).val=true by
      cases b <;> decide +kernel) ?_
  change Path (face (gap (some b)) (false::false::(z (k+1)++true::l)) (false::(z 4++trail u r))) _
  rw [shift,shift,show k+8=k+3+5 by omega,← joinZeros (k+3) 5]
  exact walk (ArticleShadow.across (gap (some b)) (k+3) l (z 5++trail u r) (by cases b <;> decide +kernel))

end
end ArticlePath
#print axioms ArticlePath.finishPop
#print axioms ArticlePath.pop
