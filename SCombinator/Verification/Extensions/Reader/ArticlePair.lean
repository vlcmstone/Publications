import ArticleTracks
/- The input cursor can outgrow the program interval. After that point
   the implicit blank beyond the current head must remain implicit until
   it is actually read. The two terminal shapes with no program bits
   remaining require different left extents. -/
namespace ArticlePair
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleTracks
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

def seekH (b : Bool) : Fin 828 := if b then 599 else 455
def firstT (b : Bool) : Fin 828 := if b then 671 else 621
def nextT (b : Bool) : Fin 828 := if b then 626 else 605
def spare (v : Word) := (cols v ++ z 6).drop 2
def Valid (v l : Word) := l=spare v ∨ (v=[] ∧ l=[])
def saved (v : Word) (b : Bool) : List PairBits :=
  [(true,Tape.top v),(b,Tape.top v.tail)]

theorem unset (b : Bool) (l r : Word) :
    Walk (hand (seekH b) (true::l) r) 1
      (face (firstT b) l (false::false::r)) := by
  cases b
  · exact single 621 false false
      (show ArticleTable.slotMatches 455 1 0 0 621=true from by decide +kernel) (.done _)
  · exact single 671 false false
      (show ArticleTable.slotMatches 599 1 0 0 671=true from by decide +kernel) (.done _)

theorem write (b : Bool) (v l r : Word) (h : Valid v l) :
    Valid v.tail.tail (l.drop 16) ∧
    Walk (hand (seekH b) (true::l) r) 18
      (position 303 (false::true::l.drop 16) ((grid (saved v b)).reverse ++ r)) := by
  have t1 : ArticleTable.check ⟨(firstT b).val,0,1,0,8,250,(nextT b).val⟩=true := by
    cases b <;> decide +kernel
  have t2 : ArticleTable.check ⟨(nextT b).val,0,b.toNat,0,7,122,524⟩=true := by
    cases b <;> decide +kernel
  constructor
  · rcases h with rfl|⟨rfl,rfl⟩
    · cases v with
      | nil => exact Or.inr ⟨rfl,rfl⟩
      | cons a t =>
        cases t with
        | nil => exact Or.inr ⟨rfl,rfl⟩
        | cons j u =>
          cases u <;> exact Or.inl rfl
    · exact Or.inr ⟨rfl,rfl⟩
  · refine concat (m:=17) (unset b l r) ?_
    have shapes : (v=[] ∧ l=[]) ∨ (v=[] ∧ l=z 4) ∨
        (∃ p, v=[p] ∧ l=spare [p]) ∨ (∃ p q u, v=p::q::u ∧ l=spare (p::q::u)) := by
      rcases h with rfl|g
      · cases v with
        | nil => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        | cons a t =>
          cases t with
          | nil => exact Or.inr (Or.inr (Or.inl ⟨a,rfl,rfl⟩))
          | cons j u => exact Or.inr (Or.inr (Or.inr ⟨a,j,u,rfl,rfl⟩))
      · exact Or.inl g
    -- The last masked read lies in the third column or the zero margin.
    rcases shapes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨p,rfl,rfl⟩|⟨p,q,u,rfl,rfl⟩
    all_goals try cases u
    all_goals
      refine ArticleMotion.suffix (n:=9) _ (nextT b) true false 7 125 t1
        (by exact ⟨fun _ => rfl,(fun h => nomatch h),fun _ => rfl,fun _ => rfl,
          fun _ => rfl,fun _ => rfl,fun _ => rfl,trivial⟩) ?_
      refine ArticleMotion.suffix (n:=2) _ 524 b false 6 61 t2
        (by exact ⟨fun _ => rfl,(fun h => nomatch h),fun _ => rfl,
          fun _ => rfl,fun _ => rfl,fun _ => rfl,trivial⟩) ?_
      exact ArticleMotion.checked _ 303 true true 1 1
        (show ArticleTable.check ⟨524,0,1,1,2,2,303⟩=true from by decide +kernel)
        (by exact ⟨fun _ => rfl,trivial⟩)

end
end ArticlePair
#print axioms ArticlePair.unset
#print axioms ArticlePair.write
