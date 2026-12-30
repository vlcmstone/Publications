import ArticleGraph

/- Attach eleven states before a producer. They insert a single digit
   into the paired input, by shifting its digits one pair to the right.
   No test of the left edge, output inspection or new symbol is required. -/
namespace ArticleInsert
open Fixed50 Relay ArticleProducer
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192
noncomputable section
variable {n : Nat}

def cast (q : Fin 12) : Fin (n+11+1) := ⟨q.val,by omega⟩
def old (q : Fin (n+1)) : Fin (n+11+1) := ⟨q.val+11,by omega⟩
def shift (a : Action n) : Action (n+11) := ⟨a.write,a.right,a.emit,old a.dest⟩
def lifted (s : State n) : State (n+11) := ⟨old s.q,s.a,s.left,s.right,s.log⟩
def carry (v : Bool) : Fin 12 := if v then 3 else 2
def act (q : Fin 12) (x d : Bool) : Action (n+11) := ⟨x,d,none,cast q⟩

def row (b : Bool) (i : Nat) (x : Bool) : Action (n+11) :=
  match i with
  | 0 => if x then act 1 false true else act 10 true true
  | 1 => act (carry x) b true
  | 2 => if x then act 7 true true else act 4 true true
  | 3 => if x then act 8 true true else act 5 true true
  | 4 => act 6 false false
  | 5 => act 6 true false
  | 6 => if x then act 9 true false else act 11 true false
  | 7 => act (carry x) false true
  | 8 => act (carry x) true true
  | 9 => act 6 x false
  | _ => act 11 b false

def attach (b : Bool) (P : Program n) : Program (n+11) :=
  fun i x => if h : i.val < 11 then some (row b i.val x)
    else (P ⟨i.val-11,by omega⟩ x).map shift

theorem older (P : Program n) (b : Bool) (q : Fin (n+1)) (x : Bool) :
    attach b P (old q) x = (P q x).map shift := by
  simp [attach,old]

theorem taken (s : State n) (a : Action n) :
    takeStep (lifted s) (shift a) = lifted (takeStep s a) := by
  cases s with
  | mk q b l r w =>
    cases a with
    | mk x d e t => cases d <;> cases l <;> rfl

theorem reflect (P : Program n) (b : Bool) (s : State n) (y : Word) :
    Returns (attach b P) (lifted s) y ↔ Returns P s y := by
  constructor
  · intro h
    generalize u : lifted s = z at h
    induction h generalizing s with
    | stop v =>
      subst_vars
      rw [show (lifted s).q = old s.q from rfl,older] at v
      exact .stop (Option.map_eq_none_iff.mp v)
    | @more z a w v _ ih =>
      subst z
      rw [show (lifted s).q = old s.q from rfl,older] at v
      cases g : P s.q s.a with
      | none =>
        change (P s.q s.a).map shift=some a at v
        rw [g] at v
        contradiction
      | some o =>
        change (P s.q s.a).map shift=some a at v
        rw [g] at v
        obtain rfl : shift o = a := Option.some.inj v
        exact .more g (ih _ (taken s o).symm)
  · intro h
    induction h with
    | @stop s e =>
      apply Returns.stop
      change attach b P (old s.q) s.a=none
      rw [older,e];rfl
    | @more s a y e _ ih =>
      apply Returns.more (a:=shift a)
      · change attach b P (old s.q) s.a=_
        rw [older,e];rfl
      · rw [taken];exact ih

variable (b : Bool) (P : Program n) (y : Word)

def test (i : Fin 12) (x : Bool) (l r : Word) : State (n+11) :=
  ⟨cast i,x,l,r,[]⟩

def seen (i : Fin 12) (x : Bool) (l r : Word) : Prop :=
  Returns (attach b P) (test i x l r) y

theorem advance (i : Fin 12) (lt : i.val < 11) (x : Bool) (l r : Word) :
    seen b P y i x l r ↔ Returns (attach b P) (takeStep (test i x l r) (row b i.val x)) y := by
  have act' : attach b P (cast i) x = some (row b i.val x) := by
    simp [attach,cast,lt]
  constructor
  · intro t
    cases t with
    | stop e =>
      change attach b P (cast i) x = none at e
      rw [act'] at e;contradiction
    | more e g =>
      change attach b P (cast i) x = some _ at e
      rw [act'] at e
      cases e
      exact g
  · exact fun g => .more act' g

def leftBits (b : Bool) (xs : Word) := xs.flatMap (fun a => [a,true]) ++ [b,false]

theorem rewind (xs r : Word) :
    seen b P y 6 true (leftBits b xs) r ↔
      seen b P y 11 true [] (b::(Input.raw xs.reverse ++ true::r)) := by
  induction xs generalizing r with
  | nil =>
    refine (advance b P y 6 (by decide) true _ _).trans ?_
    refine (advance b P y 9 (by decide) b [false] (true::r)).trans ?_
    exact advance b P y 6 (by decide) false [] (b::true::r)
  | cons a xs ih =>
    refine (advance b P y 6 (by decide) true _ _).trans ?_
    refine (advance b P y 9 (by decide) a (true::leftBits b xs) (true::r)).trans ?_
    rw [List.reverse_cons,Input.raw,List.flatMap_append,List.append_assoc]
    exact ih (a::true::r)

def readMore (b : Bool) (P : Program n) (y : Word) (a : Bool) (xs rest : Word) :=
  seen b P y (carry a) (Tape.top (Input.raw rest)) (leftBits b xs) (Input.raw rest).tail

theorem fill (rest xs : Word) (a : Bool) :
    readMore b P y a xs rest ↔
      seen b P y 11 true [] (b::Input.raw (xs.reverse ++ a::rest)) := by
  induction rest generalizing xs a with
  | nil =>
    rw [Input.raw,List.flatMap_append]
    cases a
    · refine (advance b P y 2 (by decide) false (leftBits b xs) []).trans ?_
      refine (advance b P y 4 (by decide) false (true::leftBits b xs) []).trans ?_
      exact rewind b P y xs [false]
    · refine (advance b P y 3 (by decide) false (leftBits b xs) []).trans ?_
      refine (advance b P y 5 (by decide) false (true::leftBits b xs) []).trans ?_
      exact rewind b P y xs [true]
  | cons d rest ih =>
    have t := ih (a::xs) d
    rw [List.reverse_cons,List.append_assoc] at t
    cases a
    · refine (advance b P y 2 (by decide) true (leftBits b xs) (d::Input.raw rest)).trans ?_
      refine (advance b P y 7 (by decide) d (true::leftBits b xs) (Input.raw rest)).trans ?_
      exact t
    · refine (advance b P y 3 (by decide) true (leftBits b xs) (d::Input.raw rest)).trans ?_
      refine (advance b P y 8 (by decide) d (true::leftBits b xs) (Input.raw rest)).trans ?_
      exact t

theorem insert (x : Word) :
    Returns (attach b P) (initial (n+11) x) y ↔ Returns P (initial n (b::x)) y := by
  refine Iff.trans ?_ (reflect P b (initial n (b::x)) y)
  cases x with
  | nil =>
    refine (advance b P y 0 (by decide) false [] []).trans ?_
    exact advance b P y 10 (by decide) false [true] []
  | cons a x =>
    refine (advance b P y 0 (by decide) true [] (a::Input.raw x)).trans ?_
    refine (advance b P y 1 (by decide) a [false] (Input.raw x)).trans ?_
    exact fill b P y x [] a

end
end ArticleInsert
#print axioms ArticleInsert.older
#print axioms ArticleInsert.reflect
#print axioms ArticleInsert.rewind
#print axioms ArticleInsert.fill
#print axioms ArticleInsert.insert
