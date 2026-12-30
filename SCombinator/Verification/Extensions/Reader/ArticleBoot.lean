import ArticleDispatch

/- Boot never depends on the producer or input. Preserve the entire
   explicit suffix, including every zero. Count the moving instructions
   and the physical orientation of the represented left interval. -/
namespace ArticleBoot
open Relay Fixed50 ArticleDispatch ArticleWalk ArticlePhysical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def position (q : Fin 828) (left rest : Word) : C :=
  ⟨q,Tape.top rest,left,rest.tail⟩

def good : Fin 828 → Word → Word → List (Fin 828) → Fin 828 → Bool
  | q,[],[],[],last => decide (q=last)
  | q,b::bs,w::ws,r::rs,last =>
    ArticleTable.slotMatches q.val b.toNat w.toNat 1 r.val &&
      good r bs ws rs last
  | _,_,_,_,_ => false

theorem right (q : Fin 828) (u w : Word) (qs : List (Fin 828)) (last : Fin 828)
    (test : good q u w qs last=true) (l tail : Word) :
    Walk (position q l (u++tail)) u.length (position last (w.reverse++l) tail) := by
  induction u generalizing q w qs l with
  | nil =>
    cases w <;> cases qs <;> simp [good] at test
    subst q
    exact .done _
  | cons b u ih =>
    cases w with
    | nil => simp [good] at test
    | cons a w =>
      cases qs with
      | nil => simp [good] at test
      | cons t qs =>
        simp only [good,Bool.and_eq_true] at test
        have act := ArticlePhysical.read q t b a true test.1
        have step := ih t w qs test.2 (a::l)
        rw [List.reverse_cons,List.append_assoc,List.singleton_append]
        exact .next act step

def header : Word := [true,true,false,true] ++ List.replicate 9 false ++ [false,true,true,true]
def bootBits : Word := Input.raw header
def writes : Word := true :: List.replicate 33 false
def route : List (Fin 828) := [127,15,254,235,637,354,312,146,622,91,239,216,640,428,
  29,50,353,356,641,411,639,403,398,400,399,402,638,489,499,119,490,506,449,7]

theorem checked : good 0 bootBits writes route 7=true := by decide +kernel

def rest (v x : Word) :=
  Input.raw (List.replicate 9 false ++ (Index.put v x).flatMap Observable.block)
    ++ [false,true,true]

theorem split (v x : Word) : Single.z v x = bootBits ++ rest v x := by
  rw [Single.z,Standard.input,← Observable.frameEq,Observable.frame]
  have e : Observable.header = header ++ List.replicate 9 false := by rfl'
  rw [e,List.append_assoc]
  simp only [bootBits,rest,Input.raw,List.flatMap_append,List.append_assoc]

theorem thirtyFour (v x : Word) :
    Walk (Contract.input 0 (Single.z v x)) 34
      (position 7 (List.replicate 33 false ++ [true]) (rest v x)) := by
  rw [split]
  exact right 0 bootBits writes route 7 checked [] (rest v x)
end
end ArticleBoot
#print axioms ArticleBoot.checked
#print axioms ArticleBoot.split
#print axioms ArticleBoot.thirtyFour
