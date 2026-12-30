import ArticleInitialize

/- Exact physical extent and recovery at entry. The left boundary
   depends on which of the two cursors goes furthest. -/
namespace ArticleLayout
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleTracks ArticlePair ArticleInput ArticleInitialize
set_option maxHeartbeats 1300000
noncomputable section

theorem unpad (v : Word) (k : Nat) :
    (pad v k ++ v.drop k).take v.length = v := by
  induction k generalizing v with
  | zero => simp [pad]
  | succ k ih =>
    cases v with
    | nil => rfl
    | cons b v => exact congrArg (List.cons b) (ih v)

theorem both (v x : Word) :
    LogProof.readTape ((paint v x).map Prod.fst) = x ∧
    ((paint v x).map Prod.snd ++ v.drop (2*x.length)).take v.length = v :=
  ⟨reversible v x, by rw [(content v x).2.1,unpad]⟩

theorem columns (v : Word) : (cols v).length = 8*v.length := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    rw [show cols (j::v) = cell j ++ cols v by rfl,List.length_append,ih,
      show (cell j).length=8 by rfl,List.length_cons]
    omega

theorem tracks (xs : List PairBits) : (grid xs).length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show grid (x::xs) = row x ++ grid xs by rfl,List.length_append,ih,
      show (row x).length=8 by rfl,List.length_cons]
    omega

theorem extent (v x : Word) :
    (atHead v x).left.length + 2 = max (8*v.length+6) (16*x.length+2) := by
  change (((grid (paint v x) ++ false::false::((spare v).drop (16*x.length))).drop 2).length
    + 2 = _)
  simp only [spare,z,List.length_drop,List.length_append,List.length_cons,
    List.length_replicate,columns,tracks,(content v x).2.2]
  omega

theorem state (v x : Word) :
    (atHead v x).q = 96 ∧ (atHead v x).a = true ∧
    (atHead v x).right = true::true::(z (52*v.length+26*x.length+78) ++ [true,true]) := by
  rw [show 52*v.length+26*x.length+78 = 52*v.length+59+26*x.length+19 by omega]
  exact ⟨rfl,rfl,rfl⟩
end
end ArticleLayout
#print axioms ArticleLayout.both
#print axioms ArticleLayout.extent
#print axioms ArticleLayout.state
