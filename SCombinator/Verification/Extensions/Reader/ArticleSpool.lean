import ArticleColumns
/- Move the program cursor one column after consuming the next mark.
   Beyond the last mark the machine touches new implicit zeros. Their
   final explicit extent is retained. -/
namespace ArticleSpool
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleCounter ArticleLength
open ArticleMotion ArticleStream ArticleColumns
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section

def base (v : Word) (r : Word) := (cols v).reverse ++ true::r

theorem reach (b : Bool) (v : Word) (n : Nat) (r : Word) :
    Walk (position (prog b) (cols v ++ live n) (true::r)) (1+8*v.length+5)
      (face 192 (marks (n+1)) (b::(z 4 ++ base v r))) := by
  have a : Walk (position (prog b) (cols v ++ live n) (true::r)) 1
      (face (seekC b) (cols v ++ live n) (true::r)) := by
    cases b
    · exact single 124 true false
        (show ArticleTable.slotMatches 6 1 1 0 124=true from by decide +kernel) (.done _)
    · exact single 63 true false
        (show ArticleTable.slotMatches 4 1 1 0 63=true from by decide +kernel) (.done _)
  exact concat (concat a (seekAll b v (live n) (true::r))) (install b n (base v r))

theorem more (n : Nat) (b : Bool) (r : Word) :
    Walk (face 192 (marks (n+2)) (b::(z 4 ++ r))) 14
      (position 13 (live n) ((cell b).reverse ++ r)) := by
  refine ArticleMotion.suffix (n:=6) _ 151 false false 7 63
    (show ArticleTable.check ⟨192,1,0,0,8,126,151⟩=true from by decide +kernel)
    (by exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,(fun h => nomatch h),trivial⟩) ?_
  cases n <;>
    refine ArticleMotion.suffix (n:=1) _ 216 true true 4 0
      (show ArticleTable.check ⟨151,1,1,1,5,0,216⟩=true from by decide +kernel)
      (by simp [ArticleWalk.allowed]) ?_ <;>
    exact single 13 true true
      (show ArticleTable.slotMatches 216 0 1 1 13=true from by decide +kernel) (.done _)

theorem finalMark (b : Bool) (r : Word) :
    Walk (face 192 (marks 1) (b::(z 4 ++ r))) 14
      (position 242 (z 6) ((cell b).reverse ++ r)) := by
  refine ArticleMotion.suffix (n:=6) _ 151 false false 7 63
    (show ArticleTable.check ⟨192,1,0,0,8,126,151⟩=true from by decide +kernel)
    (by exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,(fun h => nomatch h),trivial⟩) ?_
  exact ArticleMotion.checked _ 242 false true 5 0
    (show ArticleTable.check ⟨151,0,0,1,6,0,242⟩=true from by decide +kernel)
    (by simp [ArticleWalk.allowed])

theorem order (b : Bool) (v r : Word) :
    (cell b).reverse ++ base v r = base (v++[b]) r := by
  simp [base,cols,List.reverse_append,List.append_assoc]

theorem reload (v : Word) (n : Nat) (r : Word) :
    Walk (position 13 (live n) (base v r)) (8*v.length+1)
      (position 1 (true::(cols v ++ live n)) r) := by
  refine concat (returnAll 13 (Or.inl rfl) v (live n) (true::r)) ?_
  exact single 1 true true
    (show ArticleTable.slotMatches 13 1 1 1 1=true from by decide +kernel) (.done _)

def booked (v : Word) := false::true::((cols v ++ z 6).drop 2)

theorem raiseH (l r : Word) :
    Walk (position 242 (false::false::l) (true::r)) 5
      (position 8 (true::false::true::l) r) := by
  refine ArticleMotion.suffix (n:=3) _ 524 true false 1 1
    (show ArticleTable.check ⟨242,1,1,0,2,2,524⟩=true from by decide +kernel)
    (by exact ⟨fun _ => rfl,trivial⟩) ?_
  refine ArticleMotion.suffix (n:=1) _ 303 true true 1 1
    (show ArticleTable.check ⟨524,0,1,1,2,2,303⟩=true from by decide +kernel)
    (by exact ⟨fun _ => rfl,trivial⟩) ?_
  exact single 8 true true
    (show ArticleTable.slotMatches 303 1 1 1 8=true from by decide +kernel) (.done _)

theorem intoInput (v r : Word) :
    Walk (position 242 (z 6) (base v r)) (8*v.length+5)
      (position 8 (true::booked v) r) := by
  refine concat (returnAll 242 (Or.inr rfl) v (z 6) (true::r)) ?_
  cases v with
  | nil => exact raiseH (z 4) r
  | cons j u => exact raiseH ((cols (j::u) ++ z 6).drop 2) r

theorem keepLoading (v : Word) (n i : Nat) (b : Bool) (u : Word) :
    Walk (startP v (n+1) i (b::u)) (2*i+16*v.length+80)
      (startP (v++[b]) n (i+26) u) := by
  let r := z (i+26) ++ data u
  have a := program b (cols v ++ live (n+1)) i u
  have g := concat (concat a (reach b v (n+1) r)) (more n b (base v r))
  rw [order] at g
  have l := concat g (reload (v++[b]) n r)
  rw [List.length_append,List.length_singleton,
    show 2*i+51+(1+8*v.length+5)+14+(8*(v.length+1)+1) =
      2*i+16*v.length+80 by omega] at l
  exact l

theorem last (v : Word) (i : Nat) (b : Bool) (x : Word) :
    Walk (startP v 0 i (b::x)) (2*i+16*v.length+84)
      (ArticleStream.channel 8 (booked (v++[b])) (i+26) x) := by
  let r := z (i+26) ++ data x
  have a := program b (cols v ++ live 0) i x
  have g := concat (concat a (reach b v 0 r)) (finalMark b (base v r))
  rw [order] at g
  have l := concat g (intoInput (v++[b]) r)
  rw [List.length_append,List.length_singleton,
    show 2*i+51+(1+8*v.length+5)+14+(8*(v.length+1)+5) =
      2*i+16*v.length+84 by omega] at l
  exact l

end
end ArticleSpool
#print axioms ArticleSpool.reach
#print axioms ArticleSpool.more
#print axioms ArticleSpool.finalMark
#print axioms ArticleSpool.keepLoading
#print axioms ArticleSpool.last
