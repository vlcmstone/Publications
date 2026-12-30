import ArticleBoot

/- Consumption of an unbounded unary field by the published binary
   machine.  J entries occur six cells left of the origin and then
   eight cells apart. The unrepresented portion is truly empty. -/
namespace ArticleCounter
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot
open ArticlePhysical (machine)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

def z (n : Nat) : Word := List.replicate n false

def marks : Nat → Word
  | 0 => []
  | 1 => [true]
  | k+2 => true :: (z 7 ++ marks (k+1))

def store : Nat → Word
  | 0 => []
  | k+1 => z 5 ++ marks (k+1)

def scanJ (k : Nat) (r : Word) : C :=
  ⟨25,Tape.top (marks k),(marks k).tail,z 5 ++ r⟩

theorem single {c y : C} {n : Nat} (q : Fin 828) (w d : Bool)
    (a : ArticleTable.slotMatches c.q.val c.a.toNat w.toNat d.toNat q.val=true)
    (b : Walk (Tape.move c q w d) n y) : Walk c (n+1) y :=
  .next (ArticlePhysical.read c.q q c.a w d a) b

theorem seek (k : Nat) (r : Word) :
    Walk (position 5 (store k) (true::r)) 6 (scanJ k (true::r)) := by
  cases k <;>
    refine single 14 true false (show ArticleTable.slotMatches 5 1 1 0 14=true from by decide +kernel) ?_ <;>
    refine single 28 false false (show ArticleTable.slotMatches 14 0 0 0 28=true from by decide +kernel) ?_ <;>
    refine single 27 false false (show ArticleTable.slotMatches 28 0 0 0 27=true from by decide +kernel) ?_ <;>
    refine single 24 false false (show ArticleTable.slotMatches 27 0 0 0 24=true from by decide +kernel) ?_ <;>
    refine single 26 false false (show ArticleTable.slotMatches 24 0 0 0 26=true from by decide +kernel) ?_ <;>
    refine single 25 false false (show ArticleTable.slotMatches 26 0 0 0 25=true from by decide +kernel) ?_ <;>
    exact .done _

theorem descend (k : Nat) (r : Word) :
    Walk (scanJ (k+1) r) 8 (scanJ k (false::false::true::(z 5 ++ r))) := by
  cases k <;>
    refine single 32 true false (show ArticleTable.slotMatches 25 1 1 0 32=true from by decide +kernel) ?_ <;>
    refine single 17 false false (show ArticleTable.slotMatches 32 0 0 0 17=true from by decide +kernel) ?_ <;>
    refine single 14 false false (show ArticleTable.slotMatches 17 0 0 0 14=true from by decide +kernel) ?_ <;>
    refine single 28 false false (show ArticleTable.slotMatches 14 0 0 0 28=true from by decide +kernel) ?_ <;>
    refine single 27 false false (show ArticleTable.slotMatches 28 0 0 0 27=true from by decide +kernel) ?_ <;>
    refine single 24 false false (show ArticleTable.slotMatches 27 0 0 0 24=true from by decide +kernel) ?_ <;>
    refine single 26 false false (show ArticleTable.slotMatches 24 0 0 0 26=true from by decide +kernel) ?_ <;>
    refine single 25 false false (show ArticleTable.slotMatches 26 0 0 0 25=true from by decide +kernel) ?_ <;>
    exact .done _

theorem innermost (r : Word) :
    Walk (scanJ 0 r) 6 (position 36 (store 1) r) := by
  exact right 25 (z 6) (true::z 5) [15,19,18,20,21,36] 36
    (by decide +kernel) [] r

theorem rewind (k : Nat) (r : Word) :
    Walk (position 36 (store (k+1)) (false::false::true::(z 5 ++ r))) 8
      (position 36 (store (k+2)) r) := by
  exact right 36 (false::false::true::z 5) (false::false::true::z 5) [34,37,15,19,18,20,21,36] 36
    (by decide +kernel) (store (k+1)) r

theorem extend (k : Nat) (r : Word) :
    Walk (scanJ k r) (16*k+6) (position 36 (store (k+1)) r) := by
  induction k generalizing r with
  | zero => exact innermost r
  | succ k ih =>
    rw [show 16*(k+1)+6 = 8+(16*k+6)+8 by omega]
    exact concat (concat (descend k r) (ih _)) (rewind k r)

theorem roundTrip (k : Nat) (r : Word) :
    Walk (position 5 (store k) (true::r)) (16*k+13)
      (position 7 (true::store (k+1)) r) := by
  rw [show 16*k+13=6+(16*k+6)+1 by omega]
  exact concat (concat (seek k r) (extend k (true::r)))
    (single 7 true true (show ArticleTable.slotMatches 36 1 1 1 7=true from by decide +kernel) (.done _))
end
end ArticleCounter
#print axioms ArticleCounter.seek
#print axioms ArticleCounter.descend
#print axioms ArticleCounter.extend
#print axioms ArticleCounter.roundTrip
