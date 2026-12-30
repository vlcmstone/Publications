import ArticleWalk
/- The one-ended source language of Section 7, with no feedback channel
   from the output to the instruction selector. -/
namespace ArticleProducer
open Relay Fixed50
variable {n : Nat}
structure Action (n : Nat) where
  write : Bool
  right : Bool
  emit : Option Bool
  dest : Fin (n+1)

abbrev Program (n : Nat) := Fin (n+1) → Bool → Option (Action n)

def record : Option (Action n) → Word
 | none => [false]
 | some a => [true,a.write,a.right,a.emit.isSome,a.emit.getD false] ++
    List.replicate a.dest.val true ++ [false]

def code (P : Program n) : Word :=
  (List.finRange (n+1)).flatMap (fun i => record (P i false) ++ record (P i true)) ++ [true]

def Legal (v : Word) : Prop := ∃ n, ∃ P : Program n, code P=v

structure State (n : Nat) where
  q : Fin (n+1)
  a : Bool
  left : Word
  right : Word
  log : Word

def initial (n : Nat) (x : Word) : State n :=
  ⟨0,Tape.top (Input.raw x),[],(Input.raw x).tail,[]⟩

def takeStep (s : State n) (a : Action n) : State n :=
  let v := s.log ++ a.emit.toList
  if a.right then ⟨a.dest,Tape.top s.right,a.write::s.left,s.right.tail,v⟩
  else match s.left with
   | [] => ⟨a.dest,a.write,[],s.right,v⟩
   | b::t => ⟨a.dest,b,t,a.write::s.right,v⟩

theorem update (s : State n) (a : Action n) :
    (takeStep s a).q=a.dest ∧ (takeStep s a).log=s.log ++ a.emit.toList ∧
    (takeStep s a).left.length =
      (if a.right then s.left.length+1 else s.left.length-1) := by
  cases s with
  | mk q b l r w =>
    cases a with
    | mk x d e t => cases l <;> cases d <;> simp [takeStep]

inductive Returns (P : Program n) : State n → Word → Prop
 | stop {s : State n} : P s.q s.a = none → Returns P s s.log
 | more {s : State n} {a : Action n} {w : Word} : P s.q s.a = some a →
     Returns P (takeStep s a) w → Returns P s w

def Halts (v x y : Word) : Prop :=
  ∃ n, ∃ P : Program n, code P=v ∧ Returns P (initial n x) y

theorem unique {P : Program n} {s : State n} {v w : Word}
    (a : Returns P s v) (b : Returns P s w) : v=w := by
  induction a with
  | stop h =>
    cases b with
    | stop => rfl
    | more k => rw [h] at k; contradiction
  | more h _ ih =>
    cases b with
    | stop k => rw [h] at k; contradiction
    | more k r => rw [h] at k; cases k; exact ih r

theorem preserves {P : Program n} {s : State n} {w : Word}
    (a : Returns P s w) : ∃ t, w=s.log ++ t := by
  induction a with
  | stop => exact ⟨[],(List.append_nil _).symm⟩
  | @more s a _ _ _ ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨a.emit.toList ++ t,by rw [h,(update s a).2.1,List.append_assoc]⟩

theorem empty : Halts [false,false,true] [] [] :=
  ⟨0,fun _ _ => none,rfl,.stop rfl⟩
end ArticleProducer
#print axioms ArticleProducer.update
#print axioms ArticleProducer.unique
#print axioms ArticleProducer.preserves
#print axioms ArticleProducer.empty
