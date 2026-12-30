import BinaryLift
import Mathlib.Computability.Primrec.List

/- A total interpreter for prefix strings. Only its restriction to code t
   is used. It neither recognizes the compiler image nor runs that compiler. -/
namespace Relay.Syntax
open Bare Bare.Tree
abbrev Bits := List Bool
def pair (x y : Bits) : Bits := true :: (x ++ y)
def code : Tree → Bits
  | S => [false]
  | app f x => pair (code f) (code x)
theorem pairPrim : Primrec₂ pair :=
  Primrec.list_cons.comp (.const true) (Primrec.list_append.comp .fst .snd)

section
variable {α : Type} (z : α) (j : α → α → α)
def op (b : Bool) (l : List α) :=
  bif b then j (l.getD 0 z) (l.getD 1 z) :: l.drop 2 else z :: l
def parse (l : Bits) := (l.foldr (op z j) []).getD 0 z
theorem parsePrim [Primcodable α] (h : Primrec₂ j) : Primrec (parse z j) := by
  have v : Primrec (fun p : Bool × List α => op z j p.1 p.2) :=
    Primrec.cond .fst
      (Primrec.list_cons.comp
        (h.comp ((Primrec.list_getD z).comp .snd (.const 0))
                ((Primrec.list_getD z).comp .snd (.const 1)))
        (Primrec.list_drop.comp (.const 2) .snd))
      (Primrec.list_cons.comp (.const z) .snd)
  exact (Primrec.list_getD z).comp (Primrec.list_foldr
     (h:=fun (_ : Bits) (p : Bool × List α) => op z j p.1 p.2)
     Primrec.id (.const []) (v.comp Primrec.snd).to₂) (.const 0)

def fold : Tree → α
  | S => z
  | app f x => j (fold f) (fold x)
theorem stack (t : Tree) (r : List α) :
    (code t).foldr (op z j) r = fold z j t :: r := by
  induction t generalizing r with
  | S => rfl
  | app f x a b =>
    rw [code,pair,List.foldr_cons,List.foldr_append,b,a]
    rfl
theorem parseCode (t : Tree) : parse z j (code t) = fold z j t := by
  rw [parse,stack]
  rfl
end

theorem recover (t : Tree) : parse S app (code t) = t := by
  rw [parseCode]
  induction t <;> simp [fold, *]
theorem injective : Function.Injective code := by
  intro a b h
  rw [← recover a,← recover b,h]

abbrev View := Bits × List Bits
def node (u v : View) : View := (pair u.1 v.1,u.2 ++ [v.1])
def column (x : Bits) := (parse ([false],[]) node x).2
theorem columnPrim : Primrec column := by
  have n : Primrec₂ node :=
    (pairPrim.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
      (Primrec.list_concat.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd))
  exact Primrec.snd.comp (parsePrim _ _ n)
theorem columnCode (t : Tree) : column (code t) = (args t []).map code := by
  have h : fold ([false],[]) node t = (code t,(args t []).map code) := by
    induction t with
    | S => rfl
    | app f x a b =>
      rw [fold,a,b,code,args]
      have h := BinaryShell.argCat f [] [x]
      simp only [List.nil_append] at h
      rw [h,List.map_append]
      rfl
  rw [column,parseCode,h]

def red (f g x : Bits) := pair (pair f x) (pair g x)
def execute (l : List Bits) : Option Bits :=
  bif (l.drop 2).head?.isSome then
    some ((l.drop 3).foldl pair (red (l.getD 0 []) (l.getD 1 []) (l.getD 2 [])))
  else none
theorem executePrim : Primrec execute := by
  have v (n : ℕ) : Primrec (fun l : List Bits => l.getD n []) :=
    (Primrec.list_getD []).comp Primrec.id (.const n)
  have w : Primrec (fun l : List Bits => red (l.getD 0 []) (l.getD 1 []) (l.getD 2 [])) :=
    pairPrim.comp (pairPrim.comp (v 0) (v 2)) (pairPrim.comp (v 1) (v 2))
  have p : Primrec (fun x : Bits × Bits => pair x.1 x.2) := pairPrim
  exact Primrec.cond (Primrec.option_isSome.comp
    (Primrec.list_head?.comp (Primrec.list_drop.comp (.const 2) Primrec.id)))
    (Primrec.option_some.comp (Primrec.list_foldl
      (h:=fun (_ : List Bits) (x : Bits × Bits) => pair x.1 x.2)
      (Primrec.list_drop.comp (.const 3) Primrec.id) w (p.comp Primrec.snd).to₂))
    (.const none)

def head (x : Bits) := execute (column x)
theorem headPrim : Primrec head := executePrim.comp columnPrim
theorem build (l : List Tree) (t : Tree) :
    (l.map code).foldl pair (code t) = code (Bare.rebuild t l) := by
  induction l generalizing t with
  | nil => rfl
  | cons a r ih => exact ih (app t a)
theorem headCode (t : Tree) : head (code t) = (H t).map code := by
  rw [head,columnCode,H]
  match args t [] with
  | [] | [_] | [_,_] => rfl
  | f::g::x::r =>
    exact congrArg some (build r (app (app f x) (app g x)))

def run (x : Bits) (n : ℕ) :=
  Nat.rec (motive:=fun _ => Option Bits) (some x) (fun _ z => z.bind head) n
theorem runPrim : Primrec₂ run :=
  Primrec.nat_rec (g:=fun (_ : Bits) (p : ℕ × Option Bits) => p.2.bind head)
    Primrec.option_some ((Primrec.option_bind₁ headPrim).comp (Primrec.snd.comp Primrec.snd)).to₂
theorem runCode (t : Tree) (n : ℕ) :
    run (code t) n = (orbit t n).map code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run (code t) n).bind head = _
    rw [ih,orbit]
    cases orbit t n with
    | none => rfl
    | some a => exact headCode a

#print axioms Relay.Syntax.parsePrim
#print axioms Relay.Syntax.stack
#print axioms Relay.Syntax.injective
#print axioms Relay.Syntax.columnCode
#print axioms Relay.Syntax.headPrim
#print axioms Relay.Syntax.headCode
#print axioms Relay.Syntax.runPrim
#print axioms Relay.Syntax.runCode
end Relay.Syntax
