import RelayPackets
import RelayOrientation

namespace Relay.Compile
open Bare Bare.Tree OutputGuard Input Rows
open Blocks (Version digit twin trailer)
open Packets (writer initial)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def probeBits (size : Nat) : List Bool :=
  [false,false,true,true,false,true,true,true,true] ++ (if size=2 then [] else [true])
def probe (w : List Bool) : Tree :=
  w.foldr (fun b t => bif b then app (U (U t)) F else app (app S t) T) A
def question (i : Row) (pos : Nat) : Tree :=
  if i.probe = 0 then op B (mass B (pos-1) ++ [G,B]) else probe (probeBits i.probe)
def pen (v : Version) (i : Row) :=
  match i.edges with
  | [] => A
  | [e] => writer v i.pc e
  | e::d::_ => app (app S (writer v i.pc e)) (writer v i.pc d)
def marks : List Nat := [8,37,38,39,40,47,48,50]
def stamp (i : Row) (h : Tree) :=
  let t := if i.tag ∈ marks then app (app S h) (Boot.marker i.tag) else h
  match i.note with
  | none => t
  | some b => app (app S t) (Lock.tag b)
def save (q : Tree) := app (app S (U T)) (U (U (I q [T])))
def line (ask h q : Tree) := I ask [S,save q,T,S,app Orientation.W (U (U h))]
def address (t : List Row) := rows.length - (t.length + 1)
def program (v : Version) : List Row → Tree
  | [] => app J Beacon.flag
  | i::t => line (question i (address t)) (stamp i (pen v i)) (program v t)
def romEnd (skip : Nat) := tile 1 1 2 ++ tile 2 0 3 ++ tile (2+skip) 2 3
def internal := tile 1 0 2 ++ tile 2 1 3 ++ tile 3 2 3
def front (v : Version) (rom : List Bool) :=
  initial v rom.length ++ [A] ++ internal ++ [A] ++ rom.flatMap (digit v) ++ romEnd 1 ++ [A]
def rear := romEnd 0 ++ [A]
def data (v : Version) (rom x : List Bool) := front v rom ++ x.flatMap (digit v) ++ rear
def controller (v : Version) := program v rows
def store (v : Version) (rom : List Bool) : Static :=
  ⟨controller v,front v rom,load rear (Orientation.bottom (controller v))⟩
def rom {n} (T : Tape.TM n) (q : Fin n) := Cycle.image q (twin T) (trailer q)
def layout (v : Version) (n : Nat) (T : Tape.TM n) (q : Fin n) := store v (rom T q)
def machine (v : Version) (r x : List Bool) :=
  Boot.seed (controller v) (load (data v r x) (Orientation.bottom (controller v)))

theorem concat (l r : List Tree) (x : Tree) : load (l++r) x = load l (load r x) := by
  simp [load,List.foldr_append]
theorem exactSeed (v : Version) (n : Nat) (T : Tape.TM n) (q : Fin n) (x : List Bool) :
    Blocks.seed v (layout v n T q) x = machine v (rom T q) x := by
  unfold machine data
  rw [concat]
  rfl
theorem position {a t : List Row} {i : Row} (h : rows = a ++ i::t) : address t = a.length := by
  have g := congrArg List.length h
  simp only [List.length_append,List.length_cons] at g
  unfold address
  omega
theorem lineAr (Q h q x : Tree) : LeftmostH.ar (app (line Q h q) x) = 3 := rfl
theorem active (v : Version) (t : List Row) (x : Tree) :
    3 ≤ LeftmostH.ar (app (program v t) x) := by
  cases t with
  | nil => change 3 ≤ 7; decide
  | cons i t => rw [program,lineAr]

#print axioms Relay.Compile.concat
#print axioms Relay.Compile.exactSeed
#print axioms Relay.Compile.position
#print axioms Relay.Compile.active
end Relay.Compile
