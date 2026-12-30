import ArticleControl

/- A subroutine that inserts a word at the head, leaving the entire
   region to the left exactly as it was. It handles a final explicit
   zero and an implicit blank in the same way. -/
namespace ArticleSlide
open ArticleNamed Fixed50 Relay ArticleControl
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
noncomputable section
variable {n : Nat} (T : Tape.TM n) (q : Fin n)
abbrev Slide (p : Key n) (l r : Word) (t : Key n) (u v : Word) :=
  Path (table T q) ⟨p,l,r,[]⟩ ⟨t,u,v,[]⟩

variable (s : Job n) (i : Fin 53) (l : Word)
def digit := (bits s).getD i.val false
def leftward (b : Bool) (x l : Word) := x.flatMap (fun a => [a,true]) ++ b::false::l

theorem rewind (x r : Word) :
    Slide T q (.put s i 6 false) (leftward (digit s i) x l) (true::r)
      (ArticleControl.place q s i.val) l
      (true::digit s i::(Input.raw x.reverse ++ true::r)) := by
  induction x generalizing r with
  | nil =>
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    exact .done
  | cons a x ih =>
    rw [List.reverse_cons,Input.raw,List.flatMap_append,List.append_assoc]
    refine .next rfl ?_
    refine .next rfl ?_
    exact ih (a::true::r)

theorem fill (x rest : Word) (a : Bool) (tail : Word) (endMark : tail=[] ∨ tail=[false]) :
    Slide T q (.put s i 3 a) (leftward (digit s i) x l) (Input.raw rest ++ tail)
      (ArticleControl.place q s i.val) l (Input.raw (digit s i::(x.reverse ++ a::rest))) := by
  induction rest generalizing x a with
  | nil =>
    change Slide _ _ _ _ _ _ _ (true::digit s i::Input.raw (x.reverse ++ [a]))
    rw [show Input.raw (x.reverse ++ [a]) = Input.raw x.reverse ++ Input.raw [a] from List.flatMap_append]
    rcases endMark with rfl|rfl <;> refine .next rfl ?_ <;> refine .next rfl ?_ <;>
      exact rewind T q s i l x [a]
  | cons d rest ih =>
    have u := ih (a::x) d
    rw [List.reverse_cons,List.append_assoc] at u
    refine .next rfl ?_
    refine .next rfl ?_
    exact u

theorem one (x tail : Word) (endMark : tail=[] ∨ tail=[false]) :
    Slide T q (.put s i 0 false) l (Input.raw x ++ tail)
      (ArticleControl.place q s i.val) l (Input.raw (digit s i::x)) := by
  cases x with
  | nil =>
    rcases endMark with rfl|rfl <;> refine .next rfl ?_ <;> refine .next rfl ?_ <;> exact .done
  | cons d x =>
    refine .next rfl ?_
    refine .next rfl ?_
    exact fill T q s i l [] x d tail endMark

theorem many (k : Nat) (h : k < 53) (m : k ≤ (bits s).length) (x : Word) :
    Slide T q (ArticleControl.place q s k) l (Input.raw x)
      (jump q s) l (Input.raw (((bits s).take k) ++ x)) := by
  induction k generalizing x with
  | zero => simp only [List.take_zero,List.nil_append];exact .done
  | succ k ih =>
    let j : Fin 53 := ⟨k%53,Nat.mod_lt _ (by decide)⟩
    have e : j.val=k := Nat.mod_eq_of_lt (by omega)
    have lt : k < (bits s).length := by omega
    have f : digit s j=(bits s)[k] := by simp [digit,e,List.getD,lt]
    have u := ih (by omega) (by omega) (digit s j::x)
    rw [List.take_succ_eq_append_getElem (by omega),List.append_assoc,List.singleton_append]
    rw [f] at u
    have a := one T q s j l x [] (.inl rfl)
    rw [List.append_nil] at a
    refine a.trans ?_
    rw [e,f];exact u

theorem padded (k : Nat) (h : k+1 < 53) (m : k+1 ≤ (bits s).length) (x : Word) :
    Slide T q (ArticleControl.place q s (k+1)) l (Input.raw x ++ [false])
      (jump q s) l (Input.raw (((bits s).take (k+1)) ++ x)) := by
  let j : Fin 53 := ⟨k%53,Nat.mod_lt _ (by decide)⟩
  have e : j.val=k := Nat.mod_eq_of_lt (by omega)
  have lt : k < (bits s).length := by omega
  have f : digit s j=(bits s)[k] := by simp [digit,e,List.getD,lt]
  refine (one T q s j l x [false] (.inr rfl)).trans ?_
  rw [e,List.take_succ_eq_append_getElem lt,List.append_assoc,List.singleton_append,f]
  exact many T q s l k (by omega) (by omega) _

end
end ArticleSlide
#print axioms ArticleSlide.rewind
#print axioms ArticleSlide.one
#print axioms ArticleSlide.many
#print axioms ArticleSlide.padded
