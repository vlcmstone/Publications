import F50Initial
import RelayExtract

namespace Fixed50.Recall
open Bare Bare.Tree Relay Physical Input
open Relay.Packets (rawPacket)
open Relay.Preserve (Fixed leaf nil cons cat tee eff aa bb gg make copies bsFixed asFixed holdFixed fixedTile)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

attribute [local simp] leaf nil cons cat tee eff aa bb gg
theorem guardsFixed (q : Phase) (pos gap : Nat) (t : List Line) :
    Fixed ((guards q pos gap t).1.flatMap rawPacket) := by
  induction t generalizing pos gap with
  | nil => exact nil
  | cons i t ih =>
    rw [guards]
    split
    · have h : Fixed (ask i pos gap).front := by
        unfold ask
        dsimp only
        exact cons.mpr ⟨make bb (by simp [copies bb,bsFixed]),nil⟩
      change Fixed ((ask i pos gap :: (guards q (pos+1) 0 t).1).flatMap rawPacket)
      rw [List.flatMap_cons]
      exact cat.mpr ⟨by simp [rawPacket,h,asFixed],ih _ _⟩
    · exact ih _ _

theorem fixedInitial : Fixed initial := by
  rw [Initial.layout]
  simp [Initial.headPart,holdFixed,guardsFixed,asFixed]
theorem protectedData (w : Word) : Fixed (data w) := by
  simp [data,front,back,Compile.rear,Compile.romEnd,Compile.internal,
    fixedInitial,digits,Preserve.digits,fixedTile]

def unframe : Word → Option (Word × Word)
  | false::z => some ([],z)
  | true::b::t => (unframe t).map fun p => (b::p.1,p.2)
  | _ => none
theorem split (p z : Word) : unframe (channel p z) = some (p,z) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change unframe (true::b::channel p z) = _
    rw [unframe,ih]
    rfl

def payload (l : List Tree) : Option Word :=
  let s := l.drop front.length
  Parse.tape .balanced (s.length+1) s
theorem readCells (w : Word) (more : List Tree) :
    payload (data w ++ more) = some w := by
  unfold payload data
  simp only [List.append_assoc,List.drop_left]
  change Parse.tape .balanced ((digits w ++ ((Parse.finish ++ [A]) ++ more)).length+1)
    (digits w ++ ((Parse.finish ++ [A]) ++ more)) = some w
  rw [List.append_assoc Parse.finish]
  exact Parse.tapeOK .balanced w ([A]++more) _
    (Nat.lt_succ_of_le (Parse.sufficient .balanced w _))

def readRaw (t : Tree) : Option (Word × Word) :=
  (Extract.memory t).bind fun b => (payload (Extract.cells b)).bind unframe

theorem decoded {p z : Word} {cap t : Tree} (v : Free.Path (Orientation.bottom controller) cap)
    (k : Extract.memory t = some (load (data (channel p z)) cap)) :
    readRaw t = some (p,z) := by
  rw [readRaw,k,Option.bind_some,Extract.cellsLoad _ (Extract.capNe v),readCells,
    Option.bind_some,split]

#print axioms Fixed50.Recall.guardsFixed
#print axioms Fixed50.Recall.fixedInitial
#print axioms Fixed50.Recall.protectedData
#print axioms Fixed50.Recall.split
#print axioms Fixed50.Recall.readCells
#print axioms Fixed50.Recall.decoded
end Fixed50.Recall
