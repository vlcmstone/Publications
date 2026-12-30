import ArticleInitialize

/- Read the tape at H, return to O and locate the program cursor C.
   The two distances can be unrelated. No assumption on the untouched
   log or on the words outside the consulted interval. -/
namespace ArticleLookup
open Relay Fixed50 ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleTracks ArticlePair ArticleInput ArticleInitialize
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

def backQ (t : Bool) : Fin 828 := if t then 332 else 113
def pcQ (t : Bool) : Fin 828 := if t then 183 else 253
def readQ (t : Bool) : Fin 828 := if t then 387 else 285

/- The interval starts at H and ends just before the next H.
   O is zero there, whereas the next C is unconstrained. -/
structure Gap where
  t : Bool
  p : Bool
  j : Bool
  v : Bool
  nextC : Bool

def hrow (x : Gap) : Word :=
  [false,x.t,false,x.p,x.j,x.v,false,x.nextC]

def layer (xs : List Gap) := xs.flatMap hrow

def firstH (xs : List Gap) (t : Bool) (l : Word) (o c : Bool) (r : Word) :=
  face 96 (layer xs ++ true::t::l) (c::o::r)

def fromO (xs : List Gap) (t : Bool) (l : Word) (o c : Bool) (r : Word) :=
  position (backQ t) (c::(layer xs ++ true::t::l)) (o::r)

def rem (g : Gap) (c o : Bool) (r : Word) : Word :=
  g.v::g.j::g.p::false::g.t::false::c::o::r

theorem beyond (g : Gap) (xs : List Gap) (t : Bool) (l : Word) (o c : Bool) (r : Word) :
    Walk (firstH (g::xs) t l o c r) 8
      (firstH xs t l false g.nextC (rem g c o r)) := by
  cases xs <;> exact ArticleMotion.checked _ 96 false false 7 34
    (show ArticleTable.check ⟨96,0,0,0,8,68,96⟩=true from by decide +kernel)
    (by exact ⟨(fun h => nomatch h),fun _ => rfl,(fun h => nomatch h),
      (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,(fun h => nomatch h),trivial⟩)

theorem towards (g : Gap) (xs : List Gap) (t : Bool) (l : Word) (o c : Bool) (r : Word) :
    Walk (fromO xs t l false g.nextC (rem g c o r)) 8
      (fromO (g::xs) t l o c r) := by
  have v : ArticleTable.check ⟨(backQ t).val,0,0,1,8,16,(backQ t).val⟩=true := by
    cases t <;> decide +kernel
  exact ArticleMotion.checked _ (backQ t) false true 7 8 v
    (by exact ⟨(fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),
      fun _ => rfl,(fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),trivial⟩)

theorem roundTrip (xs : List Gap) (t : Bool) (l : Word) (o c : Bool) (r : Word) :
    Walk (firstH xs t l o c r) (16*xs.length+4) (fromO xs t l o c r) := by
  induction xs generalizing c o r with
  | nil =>
    have v : ArticleTable.check ⟨279,t.toNat,t.toNat,1,3,0,(backQ t).val⟩=true := by
      cases t <;> decide +kernel
    refine single 279 true false
      (show ArticleTable.slotMatches 96 1 1 0 279=true from by decide +kernel) ?_
    exact ArticleMotion.checked _ (backQ t) t true 2 0 v (by simp [ArticleWalk.allowed])
  | cons g xs ih =>
    rw [List.length_cons,show 16*(xs.length+1)+4=8+(16*xs.length+4)+8 by omega]
    exact concat (concat (beyond g xs t l o c r) (ih false g.nextC (rem g c o r)))
      (towards g xs t l o c r)

/- A second decomposition of the very same tape now starts at C.
   H may be set inside this interval, at its end, or beyond. -/
structure Lane where
  h : Bool
  t : Bool
  p : Bool
  j : Bool
  v : Bool

def crow (y : Lane) : Word :=
  [false,y.h,y.t,false,y.p,y.j,y.v,false]

def lanes (ys : List Lane) := ys.flatMap crow

theorem seek (t : Bool) (ys : List Lane) (h a b : Bool) (l r : Word) :
    Walk (face (pcQ t) (lanes ys ++ true::h::a::false::b::l) r)
      (8*ys.length+4)
      (face (readQ t) (b::l) (false::a::h::false::((lanes ys).reverse ++ r))) := by
  induction ys generalizing r with
  | nil =>
    have v : ArticleTable.check ⟨(pcQ t).val,1,0,0,4,8,(readQ t).val⟩=true := by
      cases t <;> decide +kernel
    exact ArticleMotion.checked _ (readQ t) false false 3 4 v
      (by exact ⟨(fun u => nomatch u),(fun u => nomatch u),fun _ => rfl,trivial⟩)
  | cons g ys ih =>
    have v : ArticleTable.check ⟨(pcQ t).val,0,0,0,8,136,(pcQ t).val⟩=true := by
      cases t <;> decide +kernel
    have step : Walk
        (face (pcQ t) (lanes (g::ys) ++ true::h::a::false::b::l) r) 8
        (face (pcQ t) (lanes ys ++ true::h::a::false::b::l) ((crow g).reverse ++ r)) := by
      cases ys <;> exact ArticleMotion.checked _ (pcQ t) false false 7 68 v
        (by exact ⟨(fun u => nomatch u),(fun u => nomatch u),fun _ => rfl,
          (fun u => nomatch u),(fun u => nomatch u),(fun u => nomatch u),fun _ => rfl,trivial⟩)
    have z := concat step (ih ((crow g).reverse ++ r))
    rw [show lanes (g::ys)=crow g ++ lanes ys from rfl, List.reverse_append,
      List.append_assoc (lanes ys).reverse, List.length_cons,
      show 8*(ys.length+1)+4=8+(8*ys.length+4) by omega]
    exact z

theorem locate (xs : List Gap) (ys : List Lane) (t c h a b : Bool) (l u r : Word)
    (same : c::(layer xs ++ true::t::l) = lanes ys ++ true::h::a::false::b::u) :
    Walk (firstH xs t l true c r) (16*xs.length+8*ys.length+9)
      (face (readQ t) (b::u) (false::a::h::false::((lanes ys).reverse ++ true::r))) := by
  have v : ArticleTable.slotMatches (backQ t).val 1 1 0 (pcQ t).val=true := by
    cases t <;> decide +kernel
  rw [show 16*xs.length+8*ys.length+9=16*xs.length+4+((8*ys.length+4)+1) by omega]
  refine concat (roundTrip xs t l true c r) ?_
  refine single (pcQ t) true false v ?_
  change Walk (face (pcQ t) (c::(layer xs ++ true::t::l)) (true::r)) _ _
  rw [same]
  exact seek t ys h a b u (true::r)

theorem start (b : Bool) (v x : Word) :
    ∃ l r, Walk (atHead (b::v) x) 9
      (face (readQ (Tape.top (Input.raw x))) (b::l)
        (false::Tape.top (Input.raw x)::true::false::true::r)) := by
  have init (t : Bool) (l r : Word) := locate [] [] t true true t b
    (false::b::l) l r rfl
  let tail := z (52*(b::v).length+59+26*x.length+19) ++ [true,true]
  have equal : ∃ l, atHead (b::v) x =
      firstH [] (Tape.top (Input.raw x)) (false::b::l) true true tail := by
    cases x with
    | nil => exact ⟨(spare (b::v)).drop 3,rfl⟩
    | cons j xs =>
      exact ⟨((grid (paint (b::v) (j::xs)) ++
        false::false::(spare (b::v)).drop (16*(j::xs).length)).drop 5),rfl⟩
  obtain ⟨l,h⟩ := equal
  exact ⟨l,tail,h.symm ▸ init _ l tail⟩

end
end ArticleLookup
#print axioms ArticleLookup.roundTrip
#print axioms ArticleLookup.seek
#print axioms ArticleLookup.locate
#print axioms ArticleLookup.start
