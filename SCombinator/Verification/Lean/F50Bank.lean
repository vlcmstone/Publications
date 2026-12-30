import F50Load
import F50Ports

namespace Fixed50.Physical
open Bare Bare.Tree OutputGuard Relay Input
open Packets (Packet a b pack rawPacket)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def pushed : Edit → Bool
  | .old e => Packets.pushed e
  | .two => false
def width (p : Phase) (j : Nat) : Nat :=
  if rows.any (fun i => i.edges.any (fun e => decide (e.dest=p) && pushed (e.edit j)))
    then 7 else 2
def off (p : Phase) (j : Nat) := ((List.range j).map (width p)).sum
def rankOffset (n : Nat) := if n=3 then 7 else Packets.rankOffset n
def pay : Edit → Nat
  | .old .pop => 6
  | .two => 11
  | _ => 1
def emitter : Edit → Tree
  | .old e => Packets.emitter .balanced e
  | .two => Packets.emitter .balanced .keep
def ask (i : Line) (pos gap : Nat) : Packet :=
  let h := rows.length - pos - 1 + off i.phase i.lane
  let r := 1 + rankOffset i.rank
  let g := op B (mass B h ++ [G] ++ b r ++ [G,B])
  ⟨gap,[g],h+1,r+1,0⟩
def guards (p : Phase) (pos gap : Nat) : List Line → List Packet × Nat
  | [] => ([],gap)
  | i::t =>
    if i.phase = p then
      let g := guards p (pos+1) 0 t
      (ask i pos gap :: g.1,g.2)
    else guards p (pos+1) (gap+1) t
def lane (p : Phase) (edit : Edit) (distance gap j : Nat) : Packet :=
  let h := distance - 1
  let r := pay edit
  let s := if pushed edit then 6 else 1
  let g := op B (mass B (h+s+1) ++ [G] ++ b r ++ [emitter edit])
  ⟨if j=0 then gap else 0,g :: b s,h+1,r,width p j - 1 - s⟩
def plan (old : Phase) (e : Action) :=
  let g := guards e.dest 0 0 rows
  g.1 ++ (List.range 5).map (fun j => lane e.dest (e.edit j)
    (rows.length + off e.dest 5 - off e.dest j + off old j) g.2 j)
def parts (p : Phase) (e : Action) := pack true 0 (plan p e)
def writer (p : Phase) (e : Action) := op A ((parts p e).1 ++ (parts p e).2)
def addition (p : Phase) (e : Action) := (parts p e).2
def initial :=
  let g := guards .load 0 0 rows
  (g.1 ++ (List.range 5).map (fun j => lane .load (.old .keep)
    (off .load 5 - off .load j + Packets.displacement j 0) g.2 j)).flatMap rawPacket
def question (i : Line) (pos : Nat) : Tree :=
  if i.probe = 0 then op B (mass B (pos-1) ++ [G,B]) else Compile.probe (Compile.probeBits i.probe)
def pen (i : Line) :=
  match i.edges with
  | [] => A
  | [e] => writer i.phase e
  | e::d::_ => app (app S (writer i.phase e)) (writer i.phase d)
def stamp (i : Line) (h : Tree) :=
  let t := if i.tag ∈ Compile.marks then app (app S h) (Boot.marker i.tag) else h
  match i.note with
  | none => t
  | some bit => app (app S t) (Lock.tag bit)
def address (t : List Line) := rows.length - (t.length + 1)
def program : List Line → Tree
  | [] => app J Beacon.flag
  | i::t => Compile.line (question i (address t)) (stamp i (pen i)) (program t)
def controller := program rows
def front := initial ++ [A] ++ Compile.internal ++ [A] ++ Compile.romEnd 1 ++ [A]
def back := Compile.rear
def digits (w : Word) := w.flatMap (Blocks.digit .balanced)
def data (w : Word) := front ++ digits w ++ back
def Z := load back (Orientation.bottom controller)
def bit (u : Bool) (x : Tree) := load (Blocks.digit .balanced u) x
def outer (x : Tree) := Boot.seed controller (load front x)
def store : Static := ⟨controller,front,Z⟩
def seed (w : Word) := Boot.seed controller (load (data w) (Orientation.bottom controller))
def atInput {n} (q : Fin n) (M : ROM.Machine n) (z : Word) := seed (channel (file q M) z)

theorem position {a t : List Line} {i : Line} (h : rows = a ++ i::t) : address t = a.length := by
  have g := congrArg List.length h
  simp only [List.length_append,List.length_cons] at g
  unfold address
  omega
theorem active (t : List Line) (x : Tree) : 3 ≤ LeftmostH.ar (app (program t) x) := by
  cases t with
  | nil => change 3 ≤ 7; decide
  | cons i t => rw [program,Compile.lineAr]
theorem exactSeed (w : Word) : seed w = Blocks.seed .balanced store w := by
  unfold seed data
  rw [Compile.concat]
  rfl
theorem bitFold (w : Word) (x : Tree) : load (digits w) x = w.foldr bit x := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [digits,List.flatMap_cons,Compile.concat]
    exact congrArg (bit u) ih
theorem fold (w : Word) : seed w = outer (w.foldr bit Z) := by
  unfold seed data
  rw [Compile.concat,Compile.concat,bitFold]
  rfl
theorem substitution (w : Word) :
    Syntax.code (seed w) =
      Input.intro store ++ w.flatMap (Blocks.slice .balanced) ++ Syntax.code Z := by
  rw [exactSeed]
  exact Blocks.substitution .balanced store w
theorem encoder : Primrec (fun w => Syntax.code (seed w)) :=
  (Blocks.encoder .balanced store).of_eq (fun w => congrArg Syntax.code (exactSeed w).symm)
theorem size (w : Word) :
    SizeH.nodes (seed w) = SizeH.nodes (seed []) + 648*w.length := by
  rw [exactSeed,exactSeed]
  exact Blocks.size .balanced store w

#print axioms Fixed50.Physical.position
#print axioms Fixed50.Physical.active
#print axioms Fixed50.Physical.exactSeed
#print axioms Fixed50.Physical.bitFold
#print axioms Fixed50.Physical.fold
#print axioms Fixed50.Physical.substitution
#print axioms Fixed50.Physical.encoder
#print axioms Fixed50.Physical.size
end Fixed50.Physical
