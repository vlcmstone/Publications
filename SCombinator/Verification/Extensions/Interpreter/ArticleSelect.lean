import ArticleLookup

/- Look past one complete instruction on a read of one. The distance
   is the length of the actual record in P, and the other tracks are
   preserved literally. The omitted record may be a stop. -/
namespace ArticleSelect
open Relay Fixed50 ArticleWalk ArticleDispatch ArticleColumns
open ArticleProducer ArticleLookup
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192
noncomputable section

/- A span starts at P. J and V belong to this column, H and T to the next.
   O, C and U are absent between consecutive P positions at this phase. -/
structure Span where
  p : Bool
  j : Bool
  v : Bool
  h : Bool
  t : Bool

def row (x : Span) : Word :=
  [x.p,x.j,x.v,false,false,x.h,x.t,false]

def rows (xs : List Span) := xs.flatMap row
def aim (p : Bool) : Fin 828 := if p then 523 else 285

theorem one (q : Fin 828) (x : Span) (b : Bool) (l r : Word)
    (ok : q=523 ∨ q=387 ∧ x.p=false) :
    Walk (face q (row x ++ b::l) r) 8
      (face (aim x.p) (b::l) ((row x).reverse ++ r)) := by
  have v : ArticleTable.check ⟨q.val,x.p.toNat,x.p.toNat,0,8,152,(aim x.p).val⟩=true := by
    rcases ok with rfl|⟨rfl,e⟩
    · cases x.p <;> decide +kernel
    · rw [e]; decide +kernel
  exact ArticleMotion.checked _ (aim x.p) x.p false 7 76 v
    (by exact ⟨(fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,trivial⟩)

theorem five (a b c d e : Span) (p : Bool) (l r : Word) (yes : a.p=true) :
    let block := rows [a,b,c,d,e]
    Walk (face 387 (block ++ p::l) r) 40
      (face 523 (p::l) (block.reverse ++ r)) := by
  cases a with
  | mk bit j v h t =>
    change bit=true at yes
    subst bit
    exact ArticleMotion.checked _ 523 true false 39 327697583180
      (show ArticleTable.check ⟨387,1,1,0,40,655395166360,523⟩=true from by decide +kernel)
      (by exact ⟨(fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,(fun h => nomatch h),
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,(fun h => nomatch h),
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,(fun h => nomatch h),
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,(fun h => nomatch h),
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,trivial⟩)

theorem unary (k : Nat) (xs : List Span) (p : Bool) (l r : Word)
    (shape : xs.map Span.p=List.replicate k true ++ [false]) :
    Walk (face 523 (rows xs ++ p::l) r) (8*xs.length)
      (face 285 (p::l) ((rows xs).reverse ++ r)) := by
  induction k generalizing xs r with
  | zero =>
    cases xs with
    | nil => simp at shape
    | cons x xs =>
      simp only [List.map_cons,List.replicate_zero,List.nil_append,List.cons.injEq,
        List.map_eq_nil_iff] at shape
      obtain ⟨e,rfl⟩ := shape
      have t := one 523 x p l r (Or.inl rfl)
      rw [e] at t
      exact t
  | succ k ih =>
    cases xs with
    | nil => simp [List.replicate_succ] at shape
    | cons x xs =>
      simp only [List.map_cons,List.replicate_succ,List.cons_append,List.cons.injEq] at shape
      obtain ⟨e,h⟩ := shape
      have step : Walk (face 523 (row x ++ (rows xs ++ p::l)) r) 8
          (face 523 (rows xs ++ p::l) ((row x).reverse ++ r)) := by
        cases u : (rows xs ++ p::l) with
        | nil => simp at u
        | cons a t =>
          have f := one 523 x a t r (Or.inl rfl)
          rw [e] at f
          exact f
      rw [show rows (x::xs)=row x ++ rows xs from rfl,List.append_assoc,
        List.reverse_append,List.append_assoc,List.length_cons,
        show 8*(xs.length+1)=8+8*xs.length by omega]
      exact concat step (ih xs _ h)

theorem bypass {n : Nat} (op : Option (Action n)) (xs : List Span) (p : Bool) (l r : Word)
    (shape : xs.map Span.p=record op) :
    Walk (face 387 (rows xs ++ p::l) r) (8*(record op).length)
      (face 285 (p::l) ((rows xs).reverse ++ r)) := by
  cases op with
  | none =>
    cases xs with
    | nil => simp [record] at shape
    | cons x xs =>
      simp only [record,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at shape
      obtain ⟨e,rfl⟩ := shape
      have t := one 387 x p l r (Or.inr ⟨rfl,e⟩)
      rw [e] at t
      exact t
  | some op =>
    have size := congrArg List.length shape
    simp only [List.length_map] at size
    rw [← size]
    cases xs with
    | nil => simp [record] at shape
    | cons a xs =>
    cases xs with
    | nil => simp [record] at shape
    | cons b xs =>
    cases xs with
    | nil => simp [record] at shape
    | cons c xs =>
    cases xs with
    | nil => simp [record] at shape
    | cons d xs =>
    cases xs with
    | nil => simp [record] at shape
    | cons e xs =>
    simp only [record,List.map_cons,List.cons_append,List.nil_append,List.cons.injEq] at shape
    obtain ⟨ha,_,_,_,_,u⟩ := shape
    let block := rows [a,b,c,d,e]
    have step : Walk (face 387 (block ++ (rows xs ++ p::l)) r) 40
        (face 523 (rows xs ++ p::l) (block.reverse ++ r)) := by
      cases z : (rows xs ++ p::l) with
      | nil => simp at z
      | cons f t => exact five a b c d e f t r ha
    have parts : rows (a::b::c::d::e::xs)=block ++ rows xs := rfl
    rw [parts,List.append_assoc,List.reverse_append,List.append_assoc]
    simp only [List.length_cons]
    rw [show 8*(xs.length+1+1+1+1+1)=40+8*xs.length by omega]
    exact concat step (unary op.dest.val xs p l _ u)

end
end ArticleSelect
#print axioms ArticleSelect.one
#print axioms ArticleSelect.five
#print axioms ArticleSelect.unary
#print axioms ArticleSelect.bypass
