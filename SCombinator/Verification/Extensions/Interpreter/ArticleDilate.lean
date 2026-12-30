import ArticleEnter

/- One source step consumes at least the unconditional tag move.
   A step beyond the left boundary inserts a new blank cell without
   changing the previously represented interval. The unrepresented
   part of the right ray always consists of implicit zeros. -/
namespace ArticleDilate
open ArticleNamed Fixed50 Relay ArticleControl ArticleSlide ArticleEnter
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
noncomputable section
variable {n : Nat} (T : Tape.TM n) (q : Fin n)
def virtual (p : Fin n) (l r : Word) : Tape.Cfg n := ⟨p,Tape.top r,l,r.tail⟩
def actual (p : Fin n) (l r : Word) : Pos (Key n) :=
  ⟨.tag p,rim l.reverse,Input.raw r,[]⟩
def inspect (p : Fin n) (l r : Word) : Pos (Key n) :=
  ⟨.value p,true::rim l.reverse,(Input.raw r).tail,[]⟩

theorem top (x : Word) : Tape.top (Input.raw x).tail = Tape.top x := by
  cases x <;> rfl
theorem tail (x : Word) : (Input.raw x).tail.tail = Input.raw x.tail := by
  cases x <;> rfl

theorem beginStep (p : Fin n) (l r : Word) :
    get (table T q) (actual p l r) = some ⟨.value p,true,true,none⟩ := rfl
theorem act (p : Fin n) (l r : Word) :
    move (actual p l r) ⟨.value p,true,true,none⟩ = inspect p l r := rfl

theorem grow (b : Bool) (x : Word) :
    rim (b::x).reverse = b::true::rim x.reverse := by
  rw [List.reverse_cons,rim,rawJoin,List.reverse_append,List.append_assoc];rfl

theorem leftward (t : Fin n) (l r : Word) (b : Bool) :
    Path (table T q) ⟨.left t,rim l.reverse,Input.raw (b::r),[]⟩
      (actual t l.tail (Tape.top l::b::r)) := by
  cases l with
  | nil =>
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    exact many T q (.extend t) [false,false] 1 (by decide)
      (by change 1 ≤ [false].length;decide) (b::r)
  | cons a l =>
    rw [grow]
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    exact .done

theorem simulate (p : Fin n) (l r : Word) (t : Fin n) (b d : Bool)
    (h : T p (Tape.top r)=some (t,b,d)) :
    ∃ l' r', Tape.move (virtual p l r) t b d=virtual t l' r' ∧
      Path (table T q) (inspect p l r) (actual t l' r') := by
  cases d
  · refine ⟨l.tail,Tape.top l::b::r.tail,rfl,?_⟩
    refine .next (a:=⟨.left t,b,false,none⟩) ?_ ?_
    · simp [ArticleNamed.get,inspect,table,top,h,send]
    · change Path (table T q) ⟨.left t,rim l.reverse,true::b::(Input.raw r).tail.tail,[]⟩ _
      rw [tail];exact leftward T q t l r.tail b
  · refine ⟨b::l,r.tail,rfl,?_⟩
    refine .next (a:=⟨.tag t,b,true,none⟩) ?_ ?_
    · simp [ArticleNamed.get,inspect,table,top,h,send]
    · change Path (table T q) ⟨.tag t,b::true::rim l.reverse,(Input.raw r).tail.tail,[]⟩ _
      rw [tail,actual,grow];exact .done

theorem finish (p : Fin n) (l r : Word) (h : T p (Tape.top r)=none) :
    Path (table T q) (inspect p l r)
      ⟨.out 29,rim l.reverse,Input.raw (Tape.top r::r.tail),[]⟩ := by
  refine .next (a:=⟨.out 29,Tape.top r,false,none⟩) ?_ ?_
  · simp [ArticleNamed.get,inspect,table,top,h,send]
  · change Path (table T q) ⟨.out 29,rim l.reverse,true::Tape.top r::(Input.raw r).tail.tail,[]⟩ _
    rw [tail];exact .done

end
end ArticleDilate
#print axioms ArticleDilate.simulate
#print axioms ArticleDilate.finish
