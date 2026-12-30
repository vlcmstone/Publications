import ArticleSlide

/- Initialisation of the producer for the word convention.
   The source's fixed 26-bit header becomes 52 virtual bits.
   Each 13-bit block becomes 26 virtual bits. A tag and data bit
   represent every virtual bit on the actual one-ended tape. -/
namespace ArticleEnter
open ArticleNamed Fixed50 Relay ArticleControl ArticleSlide
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section
variable {n : Nat} (T : Tape.TM n) (q : Fin n)
def rim (x : Word) : Word := (Input.raw x).reverse ++ [false,false]
def body (x : Word) : Word := x.flatMap chunk

theorem rawJoin (x y : Word) : Input.raw (x++y) = Input.raw x ++ Input.raw y :=
  List.flatMap_append

theorem across (u l r : Word) (h : u.length ≤ 52) :
    Slide T q (skipTo u.length) l (u++r) .scan (u.reverse++l) r := by
  induction u generalizing l with
  | nil => exact .done
  | cons a u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    have b : (u.length+1)%53=u.length+1 := Nat.mod_eq_of_lt (by simp at h;omega)
    refine .next (a:=⟨skipTo u.length,a,true,none⟩) ?_ ?_
    · change send (n:=n) (skipTo ((u.length+1)%53-1)) a true=_
      rw [b];rfl
    · exact ih (a::l) (by simp at h;omega)

theorem restore (x r : Word) :
    Slide T q .back ((rim x.reverse).tail) (Tape.top (rim x.reverse)::r)
      (ArticleControl.place q .header 52) [false,false] (Input.raw x.reverse ++ r) := by
  induction x generalizing r with
  | nil =>
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    exact .done
  | cons a x ih =>
    have e : rim (a::x).reverse = a::true::rim x.reverse := by
      rw [List.reverse_cons,rim,rawJoin,List.reverse_append,List.append_assoc];rfl
    rw [e,List.reverse_cons,rawJoin,List.append_assoc]
    refine .next rfl ?_
    refine .next rfl ?_
    have v := ih (true::a::r)
    cases g : rim x.reverse with
    | nil => simp [rim] at g
    | cons b y => rw [g] at v;exact v

theorem final (x : Word) :
    Slide T q .scan (rim x) [] (.tag q) [false,false] (Input.raw (header ++ x)) := by
  have a := restore T q x.reverse [false]
  rw [List.reverse_reverse] at a
  have b := padded T q (.header : Job n) [false,false] 51 (by decide)
    (by change 52 ≤ header.length;rw [(lengths true).2]) x
  rw [show bits (.header : Job n)=header from rfl,
    List.take_of_length_le (by rw [(lengths true).2])] at b
  have v := a.trans b
  refine .next rfl ?_
  cases g : rim x with
  | nil => simp [rim] at g
  | cons b y => rw [g] at v;exact v

theorem letter (b : Bool) (x l : Word) :
    Slide T q .scan l (Input.raw (b::x)) .scan
      ((Input.raw (chunk b)).reverse++l) (Input.raw x) := by
  let last := (chunk b).getD 25 false
  have h := (lengths b).1
  have lt : 25 < (chunk b).length := by omega
  have d : (chunk b).take 25 ++ [last] = chunk b := by
    have e : last=(chunk b)[25] := by simp [last,lt]
    rw [e,List.take_append_getElem lt]
    exact List.take_of_length_le (by omega)
  have a := many T q (.chunk b) l 25 (by decide)
    (by simp [bits,h]) (last::x)
  have e : (bits (.chunk b : Job n)).take 25 ++ last::x = chunk b ++ x := by
    rw [bits,List.take_take,show min 25 25=25 by rfl,← List.singleton_append,
      ← List.append_assoc,d]
  rw [e,rawJoin] at a
  have u : (Input.raw (chunk b)).length=52 := by
    cases b <;> decide
  have z := across T q (Input.raw (chunk b)) l (Input.raw x) (by omega)
  rw [u] at z
  refine .next rfl ?_
  refine .next rfl ?_
  exact a.trans z

theorem sweep (x t : Word) :
    Slide T q .scan (rim t) (Input.raw x) (.tag q) [false,false]
      (Input.raw (header ++ (t ++ body x))) := by
  induction x generalizing t with
  | nil => simp only [body,List.flatMap_nil,List.append_nil];exact final T q t
  | cons a x ih =>
    have v := ih (t ++ chunk a)
    have e : rim (t++chunk a)=(Input.raw (chunk a)).reverse++rim t := by
      rw [rim,rawJoin,List.reverse_append,List.append_assoc];rfl
    rw [e,List.append_assoc t] at v
    exact (letter T q a x (rim t)).trans v

theorem input (x : Word) : Standard.input x = header ++ body x := by
  change Input.raw (LinearBridge.introBits ++ x.flatMap LinearBridge.block)=_
  rw [rawJoin]
  congr 1
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.flatMap_cons,rawJoin,ih];rfl

theorem ready (x : Word) :
    Slide T q (start q) [] (Input.raw x) (.tag q) [false,false]
      (Input.raw (Standard.input x)) := by
  rw [input]
  refine (many T q (.init : Job n) [] 1 (by decide) (by exact le_rfl) x).trans ?_
  refine .next rfl ?_
  refine .next rfl ?_
  exact sweep T q x []

end
end ArticleEnter
#print axioms ArticleEnter.letter
#print axioms ArticleEnter.input
#print axioms ArticleEnter.ready
