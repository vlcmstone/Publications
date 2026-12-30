import ArticleLane

namespace ArticleStroke
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

/-- n = 0 leaves the whole old area arbitrary. n = 2 requires only
    the unused control of the next pair to be zero. -/
def check : Nat → Label → Word → List Label → Label → Bool
  | _,q,[],[],s => decide (q=s)
  | n,q,b::bs,t::ts,s =>
    ArticleTable.slotMatches q.val 0 b.toNat 0 t.val &&
    (decide (n=1) || ArticleTable.slotMatches q.val 1 b.toNat 0 t.val) &&
    check (n-1) t bs ts s
  | _,_,_,_,_ => false

def Clear (n : Nat) (l : Word) := ∀ i, i+1=n → Tape.top (l.drop i)=false

theorem draw (n : Nat) (q : Label) (w : Word) (qs : List Label) (last : Label)
    (test : check n q w qs last=true) (l r : Word) (zero : Clear n l) :
    Walk (face q l r) w.length (face last (l.drop w.length) (w.reverse++r)) := by
  induction w generalizing q qs n l r with
  | nil =>
    cases qs <;> simp [check] at test
    subst q
    exact .done _
  | cons a w ih =>
    cases qs with
    | nil => simp [check] at test
    | cons t qs =>
      simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
      have h : ArticleTable.slotMatches q.val (Tape.top l).toNat a.toNat 0 t.val=true := by
        cases e : Tape.top l with
        | false => exact test.1.1
        | true =>
          rcases test.1.2 with z|u
          · have := zero 0 z.symm
            rw [List.drop_zero,e] at this
            contradiction
          · exact u
      have new : Clear (n-1) l.tail := by
        intro i u
        rw [← List.drop_one,List.drop_drop]
        exact zero _ (by omega)
      have k := ih (n-1) t qs test.2 l.tail (a::r) new
      rw [← List.drop_one,List.drop_drop,Nat.add_comm 1,List.drop_one] at k
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      exact single t a false h k

theorem free (q : Label) (w : Word) (qs : List Label) (last : Label)
    (test : check 0 q w qs last=true) (l r : Word) :
    Walk (face q l r) w.length (face last (l.drop w.length) (w.reverse++r)) :=
  draw 0 q w qs last test l r (by intro i h;omega)

def pair (x : Word) := Input.raw x
def block (b : Bool) := pair (LinearBridge.block b)
def header := pair LinearBridge.introBits
def encoded (v : Word) := pair (v.flatMap LinearBridge.block)
def first (b : Bool) : Label := if b then 731 else 709
def sequence (b : Bool) : List Label :=
  if b then [503,813,741,743,745,747,749,751,753,755,757,759,761,763,765,767,769,
    736,510,702,696,701,700,699,697,698]
  else [491,728,724,729,726,727,725,721,712,713,714,715,716,717,718,719,720,
    711,510,702,696,701,700,699,697,698]

def routeH : List Label :=
  [448,812,739,740,742,744,746,748,750,752,754,756,758,760,762,764,766,768,
    770,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,
    789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804]

theorem write (b e : Bool) (l r : Word) :
    Walk (face (first b) (e::false::l) r) (block b).length
      (face 698 ((e::false::l).drop (block b).length) (block b++r)) := by
  have t := draw 2 (first b) (block b).reverse (sequence b) 698
    (by cases b <;> decide +kernel) (e::false::l) r (by
      intro i h
      rw [show i=1 by omega];rfl)
  rw [List.reverse_reverse,List.length_reverse] at t
  exact t

theorem introWord (e : Bool) (l r : Word) :
    Walk (face 733 (e::false::l) r) header.length
      (face 804 ((e::false::l).drop header.length) (header++r)) := by
  have t := draw 2 733 header.reverse routeH 804 (by decide +kernel) (e::false::l) r (by
    intro i h
    rw [show i=1 by omega];rfl)
  rw [List.reverse_reverse,List.length_reverse] at t
  exact t

end
end ArticleStroke
#print axioms ArticleStroke.draw
#print axioms ArticleStroke.write
#print axioms ArticleStroke.introWord
