import ArticleCounter
/- Exact cost of extracting the unary length. The prefix of each field is
   consumed in situ. The quantifiers on the remaining data are unrestricted. -/
namespace ArticleLength
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleCounter
open ArticlePhysical (machine)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section

theorem zeros (n : Nat) (r : Word) :
    z (n+1) ++ r = z n ++ false::r := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons false) ih

theorem leftward (q : Fin 828) (h : machine q false=some (q,false,false))
    (n : Nat) (l r : Word) :
    Walk (position q (z n ++ true::l) (false::r)) (n+1)
      (position q l (true::(z (n+1) ++ r))) := by
  induction n generalizing r with
  | zero => exact .next h (.done _)
  | succ n ih =>
    rw [zeros (n+1) r]
    exact .next h (ih (false::r))

theorem rightward (n : Nat) (l r : Word) :
    Walk (position 7 l (z n ++ r)) n (position 7 (z n ++ l) r) := by
  have act : machine 7 false = some (7,false,true) :=
    ArticlePhysical.read _ _ _ _ _ (by decide +kernel)
  induction n generalizing l with
  | zero => exact .done _
  | succ n ih =>
    rw [zeros n l]
    exact .next act (ih (false::l))

def data (u : Word) : Word :=
  Input.raw (z 9 ++ u.flatMap Observable.block) ++ [false,true,true]
def head25 := Input.raw (z 9 ++ [false,true,true]) ++ [true]
def path : List (Fin 828) := [235,234,150,83,89,92,156,203,204,206,154,147,
  153,219,152,218,155,202,157,158,148,205,207,173,266]
theorem peel (b : Bool) (u : Word) : data (b::u) = head25 ++ b::data u := by
  rfl

theorem lead (b : Bool) (u l : Word) :
    Walk (position 7 l (data (b::u))) 25
      (position 266 (z 25 ++ l) (b::data u)) := by
  rw [peel]
  exact right 7 head25 (z 25) path 266 (by decide +kernel) l (b::data u)

def stage (k : Nat) (u : Word) : C :=
  position 7 (z (26*k+33) ++ true::store k) (data u)
def home (k : Nat) (q : Fin 828) (u : Word) : C :=
  position q (store k) (true::(z (26*k+59) ++ data u))

theorem fetch (k : Nat) (b : Bool) (u : Word) (q : Fin 828)
    (a : machine 266 b=some (q,false,false))
    (h : machine q false=some (q,false,false)) :
    Walk (stage k (b::u)) (26*k+84) (home k q u) := by
  rw [show 26*k+84=25+((26*k+57+1)+1) by omega]
  unfold stage home
  refine concat (lead b u _) ?_
  rw [zeros (26*k+58) (data u)]
  exact .next a (leftward q h (26*k+57) (store k) (false::data u))

theorem advance (k : Nat) (u : Word) :
    Walk (stage k (false::u)) (68*k+156) (stage (k+1) u) := by
  have a : machine 266 false=some (5,false,false) :=
    ArticlePhysical.read _ _ _ _ _ (by decide +kernel)
  have h : machine 5 false=some (5,false,false) :=
    ArticlePhysical.read _ _ _ _ _ (by decide +kernel)
  have b := fetch k false u 5 a h
  have e := concat b (roundTrip k (z (26*k+59) ++ data u))
  have g := concat e (rightward (26*k+59) (true::store (k+1)) (data u))
  rw [show 26*k+84+(16*k+13)+(26*k+59)=68*k+156 by omega] at g
  unfold stage
  rw [show 26*(k+1)+33=26*k+59 by omega]
  exact g

theorem lengthLoop (k n : Nat) (u : Word) :
    Walk (stage k (Halting.unary n ++ u)) (68*k*n+34*n*n+122*n) (stage (k+n) u) := by
  induction n generalizing k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact .done _
  | succ n ih =>
    have q := concat (advance k (Halting.unary n ++ u)) (ih (k+1))
    rw [show k+1+n=k+(n+1) by omega,
      show 68*k+156+(68*(k+1)*n+34*n*n+122*n) =
        68*k*(n+1)+34*(n+1)*(n+1)+122*(n+1) by simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]; omega] at q
    exact q

def afterLength (v x : Word) := home v.length 16 (v++x)

theorem parseLength (v x : Word) :
    Walk (Contract.input 0 (Single.z v x)) (34*v.length*v.length+148*v.length+118)
      (afterLength v x) := by
  have a : machine 266 true=some (16,false,false) :=
    ArticlePhysical.read _ _ _ _ _ (by decide +kernel)
  have h : machine 16 false=some (16,false,false) :=
    ArticlePhysical.read _ _ _ _ _ (by decide +kernel)
  have start : Walk (Contract.input 0 (Single.z v x)) 34
      (stage 0 (Halting.unary v.length ++ true::(v++x))) := thirtyFour v x
  have b := concat start (lengthLoop 0 v.length (true::(v++x)))
  rw [Nat.zero_add] at b
  have r := concat b (fetch v.length true (v++x) 16 a h)
  rw [show 34+(68*0*v.length+34*v.length*v.length+122*v.length)+(26*v.length+84) =
    34*v.length*v.length+148*v.length+118 by omega] at r
  exact r
end
end ArticleLength
#print axioms ArticleLength.lead
#print axioms ArticleLength.advance
#print axioms ArticleLength.lengthLoop
#print axioms ArticleLength.parseLength
