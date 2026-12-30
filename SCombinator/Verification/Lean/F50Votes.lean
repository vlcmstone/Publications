import F50Strip

/- The second path ignores the contents of all saved programs. One bit
   per logical trial suffices. These are structural bits in the carrier,
   not the parity bits of elementary steps. -/
namespace Fixed50.Votes
open Bare Bare.Tree Relay Physical Engine
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def bits : Tree → Word
  | app (app S (app (app S S) z)) (app (app S S) _) => bits z ++ [false]
  | app (app S (app (app S S) (app _ (app S (app (app S S) z))))) _ => bits z ++ [true]
  | app (app S (app S _)) (app _ (app S z)) => bits z
  | app (app S (app (app S (app _ _)) z)) _ => bits z
  | app (app (app S S) z) (app (app (app S S) _) _) => bits z
  | _ => []

structure Scan where
  rest : List Line
  ids : List Nat
  out : Word

/-- Only the suffix is control. The other fields are write-only. -/
def next (s : Scan) (b : Bool) : Scan :=
  match s.rest with
  | [] => s
  | i::d =>
    bif b then ⟨rows,s.ids ++ [i.tag],Ledger.word (Safety.metadata i) true s.out⟩
    else ⟨d,s.ids,s.out⟩
def run (w : Word) : Scan := w.foldl next ⟨rows,[],[]⟩
theorem snoc (w : Word) (b : Bool) : run (w++[b]) = next (run w) b := by
  rw [run,List.foldl_append]; rfl

def pos (j : Nat) := (rows.map Line.tag).idxOf j
def packet (j : Nat) := List.replicate (pos j) false ++ [true]
def pattern (js : List Nat) (d : List Line) :=
  js.flatMap packet ++ List.replicate (rows.length-d.length) false

def pair (z : Tree) := (Strip.read z,bits z)
def Seen (z base : Tree) (js : List Nat) (d : List Line) (o : Word) : Prop :=
  Strip.read z = ⟨base,js,o⟩ ∧ bits z = pattern js d ∧ run (bits z) = ⟨d,js,o⟩

variable {i : Line} {a d : List Line} {z z' base : Tree} {js : List Nat} {o : Word}

theorem locate (h : rows = a ++ i::d) : pos i.tag = a.length := by
  have unique := inventory.2.1
  rw [h,List.map_append,List.map_cons,List.nodup_append] at unique
  have ne : i.tag ∉ a.map Line.tag := fun f => unique.2.2 i.tag f i.tag (.head _) rfl
  rw [pos,h,List.map_append,List.map_cons,List.idxOf_append,ite_eq_right ne,
    List.idxOf_cons_self,List.length_map,Nat.zero_add]

theorem root (w : Word) : Seen (Safety.firstArg w) (Safety.body w) [] rows [] := by
  exact ⟨Strip.root w,by rw [pattern,Nat.sub_self]; rfl,rfl⟩

theorem transport (h : pair z' = pair z) (e : Seen z base js d o) : Seen z' base js d o := by
  have g : bits z' = bits z := congrArg Prod.snd h
  exact ⟨(show Strip.read z' = Strip.read z from congrArg Prod.fst h).trans e.1,
    g.trans e.2.1,(congrArg run g).trans e.2.2⟩

theorem miss (h : rows = a ++ i::d) (e : Seen z base js (i::d) o) (y : Tree) :
    Seen (bridge z y) base js d o := by
  have t := congrArg List.length h
  rw [List.length_append,List.length_cons] at t
  have len : rows.length-d.length = rows.length-(i::d).length+1 := by rw [List.length_cons];omega
  have b : bits (bridge z y) = bits z ++ [false] := rfl
  refine ⟨(Strip.dropped z y).trans e.1,?_,?_⟩
  · rw [b,e.2.1,pattern,pattern,len,List.replicate_succ',List.append_assoc]
  · rw [b,snoc,e.2.2]; rfl

theorem win (h : rows = a ++ i::d) (e : Seen z base js (i::d) o) (x : Tree) :
    Seen (ret (Y (program d) z) (rho controller x)) base (js++[i.tag]) rows
      (Ledger.word (Safety.metadata i) true o) := by
  have t := congrArg List.length h
  rw [List.length_append] at t
  have len : rows.length-(i::d).length = a.length := by omega
  have b : bits (ret (Y (program d) z) (rho controller x)) = bits z ++ [true] := rfl
  refine ⟨?_,?_,?_⟩
  · rw [Strip.paid h,e.1]; rfl
  · rw [b,e.2.1,pattern,pattern,len,Nat.sub_self,List.flatMap_append]
    simp only [List.replicate_zero,List.append_nil,List.flatMap_cons,List.flatMap_nil,
      packet,locate h,List.append_assoc]
  · rw [b,snoc,e.2.2]; rfl

theorem endWord (js : List Nat) :
    pattern js [] = js.flatMap packet ++ List.replicate 50 false := by
  rw [pattern,List.length_nil,Nat.sub_zero,inventory.1]

#print axioms Fixed50.Votes.snoc
#print axioms Fixed50.Votes.locate
#print axioms Fixed50.Votes.root
#print axioms Fixed50.Votes.transport
#print axioms Fixed50.Votes.miss
#print axioms Fixed50.Votes.win
#print axioms Fixed50.Votes.endWord
end Fixed50.Votes
