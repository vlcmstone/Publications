import ArticleLength
/- The program and payload have separate control paths. They use the
   same number of movements across any cleared interval. Only the
   payload path accepts the end marker. -/
namespace ArticleStream
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleCounter ArticleLength
open ArticlePhysical (machine)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section

def channel (q : Fin 828) (l : Word) (n : Nat) (u : Word) :=
  position q (true::l) (z n ++ data u)
def returned (q : Fin 828) (l : Word) (n : Nat) (u : Word) :=
  position q l (true::(z n ++ data u))

theorem clear (q : Fin 828) (a : machine q false=some (q,false,true))
    (n : Nat) (l r : Word) :
    Walk (position q l (z n ++ r)) n (position q (z n ++ l) r) := by
  induction n generalizing l with
  | zero => exact .done _
  | succ n ih =>
    rw [zeros n l]
    exact .next a (ih (false::l))

theorem retrieve (q t r : Fin 828) (route : List (Fin 828)) (b : Bool)
    (a : machine q false=some (q,false,true))
    (goodPath : good q head25 (z 25) route t=true)
    (bit : machine t b=some (r,false,false))
    (back : machine r false=some (r,false,false))
    (l : Word) (n : Nat) (u : Word) :
    Walk (channel q l n (b::u)) (2*n+51) (returned r l (n+26) u) := by
  unfold channel returned
  rw [peel,show 2*n+51=n+25+((n+24+1)+1) by omega]
  have front := clear q a n (true::l) (head25 ++ b::data u)
  have f := right q head25 (z 25) route t goodPath (z n ++ true::l) (b::data u)
  refine concat (concat front f) ?_
  rw [zeros (n+25) (data u)]
  exact .next bit (leftward r back (n+24) l (false::data u))

def pTrace : List (Fin 828) := [126,209,172,241,257,178,169,208,166,236,168,
  179,167,212,171,245,258,247,259,238,182,211,210,198,170]
def xTrace : List (Fin 828) := [390,447,325,328,530,391,237,248,529,429,138,
  143,520,123,531,448,532,557,555,491,503,370,504,430,560]

def prog (b : Bool) : Fin 828 := if b then 4 else 6
def payload (b : Bool) : Fin 828 := if b then 12 else 9

theorem program (b : Bool) (l : Word) (n : Nat) (u : Word) :
    Walk (channel 1 l n (b::u)) (2*n+51) (returned (prog b) l (n+26) u) := by
  cases b <;> apply retrieve 1 170 _ pTrace <;>
    first | exact ArticlePhysical.read _ _ _ _ _ (by decide +kernel) | decide +kernel

theorem input (b : Bool) (l : Word) (n : Nat) (u : Word) :
    Walk (channel 8 l n (b::u)) (2*n+51) (returned (payload b) l (n+26) u) := by
  cases b <;> apply retrieve 8 560 _ xTrace <;>
    first | exact ArticlePhysical.read _ _ _ _ _ (by decide +kernel) | decide +kernel

def lastTrace : List (Fin 828) := [390,447,325,328,530,391,237,248,529,429,138,
  143,520,123,531,448,532,557]

theorem ending (l : Word) (n : Nat) :
    Walk (channel 8 l n []) (2*n+37)
      (position 11 l (true::(z (n+19) ++ [true,true]))) := by
  have a : machine 8 false=some (8,false,true) :=
    ArticlePhysical.read _ _ _ _ _ (by decide +kernel)
  have b : machine 11 false=some (11,false,false) :=
    ArticlePhysical.read _ _ _ _ _ (by decide +kernel)
  have last : machine 557 false=some (11,false,false) :=
    ArticlePhysical.read _ _ _ _ _ (by decide +kernel)
  have e : data [] = Input.raw (z 9) ++ [false,true,true] := by rfl
  unfold channel
  rw [e,show 2*n+37=n+18+((n+17+1)+1) by omega]
  have f := right 8 (Input.raw (z 9)) (z 18) lastTrace 557
    (by decide +kernel) (z n ++ true::l) [false,true,true]
  refine concat (concat (clear 8 a n (true::l) _) f) ?_
  rw [zeros (n+18) [true,true]]
  exact .next last (leftward 11 b (n+17) l [false,true,true])

end
end ArticleStream
#print axioms ArticleStream.retrieve
#print axioms ArticleStream.program
#print axioms ArticleStream.input
#print axioms ArticleStream.ending
