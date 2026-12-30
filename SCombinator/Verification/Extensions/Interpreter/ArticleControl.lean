import ArticleNamed

/- A table parameterised by a single ordinary two-sided binary machine.
   Each simulated cell has a tag followed by its value. The boundary
   on the left is 00, which is not the encoding of either value. -/
namespace ArticleControl
open ArticleNamed Fixed50 Relay
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
noncomputable section

-- Only finite labels are needed. Keep this construction local to
-- the deriving handlers, without changing any library imports.
local instance sumFinite {α β : Type} [Fintype α] [Fintype β] : Fintype (α ⊕ β) :=
  Fintype.ofInjective (fun x : α ⊕ β => match x with
    | .inl a => (some a, (none : Option β))
    | .inr b => ((none : Option α),some b)) (by
      intro x y e
      cases x <;> cases y <;> simp_all)

local instance pairFinite {α β : Type} [Fintype α] [Fintype β] :
    Fintype ((_ : α) × β) :=
  Fintype.ofInjective (fun x : ((_ : α) × β) => (x.1,x.2)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simp_all)

inductive Job (n : Nat)
 | init
 | chunk (b : Bool)
 | header
 | extend (q : Fin n)
 deriving Fintype

inductive Key (n : Nat)
 | put (s : Job n) (i : Fin 53) (phase : Fin 8) (b : Bool)
 | mark | clear | scan | expand | back | backTag | returnTag
 | skip (i : Fin 53)
 | tag (q : Fin n) | value (q : Fin n)
 | left (q : Fin n) | near (q : Fin n) | check (q : Fin n)
 | stay (q : Fin n) | extend (q : Fin n)
 | out (i : Fin 30) | test (i : Fin 30) | digit (i : Fin 30) | print (i : Fin 30)
 deriving Fintype

variable {n : Nat}
def chunk (b : Bool) : Word := Input.raw (LinearBridge.block b)
def header : Word := Input.raw LinearBridge.introBits
def bits : Job n → Word
 | .init => [false]
 | .chunk b => (chunk b).take 25
 | .header => header
 | .extend _ => [false]

def jump (q : Fin n) : Job n → Key n
 | .init => .mark
 | .chunk _ => .skip 52
 | .header => .tag q
 | .extend p => .tag p

def place (q : Fin n) (s : Job n) : Nat → Key n
 | 0 => jump q s
 | i+1 => .put s ⟨i%53,Nat.mod_lt _ (by decide)⟩ 0 false

def start (q : Fin n) := place q .init 1
def send (p : Key n) (b r : Bool) : Option (Row (Key n)) := some ⟨p,b,r,none⟩
def tick (i : Fin 30) : Fin 30 :=
  if i.val = 0 then 12 else ⟨i.val-1,by omega⟩
def output (i : Fin 30) (b : Bool) : Option Bool := if i.val = 0 then some b else none

def writer (q : Fin n) (s : Job n) (i : Fin 53) (phase : Fin 8)
    (b a : Bool) : Option (Row (Key n)) :=
  let step := Key.put s i
  let z := (bits s).getD i.val false
  let endAt := place q s i.val
  match phase.val with
  | 0 => if a then send (step 1 false) false true else send (step 2 false) true true
  | 1 => send (step 3 a) z true
  | 2 => send endAt z false
  | 3 => if a then send (step 4 b) true true else send (step 5 b) true true
  | 4 => send (step 3 a) b true
  | 5 => send (step 6 false) b false
  | 6 => if a then send (step 7 false) true false else send (step 2 false) true true
  | _ => send (step 6 false) a false

def skipTo : Nat → Key n
 | 0 => .scan
 | i+1 => .skip ⟨(i+1)%53,Nat.mod_lt _ (by decide)⟩

def table (T : Tape.TM n) (q : Fin n) : Table (Key n)
 | .put s i k b, a => writer q s i k b a
 | .mark, _ => send .clear false true
 | .clear, _ => send .scan false true
 | .scan, a => if a then send .expand true true else send .back false false
 | .expand, a => send (place q (.chunk a) 25) ((chunk a).getD 25 false) false
 | .skip i, a => send (skipTo (i.val-1)) a true
 | .back, a => send .backTag a false
 | .backTag, a => if a then send .back true false else send .returnTag false true
 | .returnTag, _ => send (place q .header 52) false true
 | .tag p, _ => send (.value p) true true
 | .value p, a =>
   match T p a with
   | some (t,b,true) => send (.tag t) b true
   | some (t,b,false) => send (.left t) b false
   | none => send (.out 29) a false
 | .left p, _ => send (.near p) true false
 | .near p, a => send (.check p) a false
 | .check p, a => if a then send (.stay p) true true else send (.extend p) false true
 | .stay p, a => send (.tag p) a false
 | .extend p, _ => send (place q (.extend p) 1) false true
 | .out i, _ => send (.test i) true true
 | .test i, a => if a then send (.digit i) true true else none
 | .digit i, _ => send (.print i) true true
 | .print i, a => some ⟨.out (tick i),a,true,output i a⟩

theorem lengths (b : Bool) : (chunk b).length=26 ∧ header.length=52 := by
  cases b <;> decide

end
end ArticleControl
#print axioms ArticleControl.lengths
