import RelayCacheResponse
import RelayShortAutomaton

/- Simultaneous correctness for all settings of the control and the
   address machine. No bound on the depth of the requested address. -/
namespace Relay.Cache
open Bare Bare.Tree
open Question (DFA Cube pair nothing compiled found root)
open Tagged (Find)
open Early (Opened Clear Seek Patch Kept)
open Look (scan arms)
open Radius (inspect reader)
open Blocks (Version)
open Column (Recognized)
open Inverse (Regular)
open Search (Bits)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n m : Nat} {x y a b : Tree} {Q : DFA n m} {v : Version}
  {p : Fin n} {M : ROM.Machine n} {u w : Bits}

theorem correct (Q : DFA n m) (law : Service.Laws v) (q : Patch x y)
    (d : Radius.Region (Radius.Offspring v p M u) x)
    (f : Occurrence.Region (Occurrence.Offspring v p M u) x) (keep : Kept v x) :
    Question.kids Q (inspect x) (result Q x) ∧ Question.answers Q x (supply Q 19 x) := by
  induction q with
  | @still x y s e =>
    obtain ⟨r,h⟩ := no Q s e
    have j : Question.kids Q (inspect x) (result Q x) := by
      rw [Radius.stay s e,r]
      exact Question.blank (Early.idle s e)
    refine ⟨j,?_⟩
    have a := Question.combine j
    rw [Radius.stay s e] at a
    rw [h]
    exact a
  | @split x y a b l t r g s m h k left right =>
    have i := Radius.reveal d g s m
    have j := (Tagged.exactSearch f keep g m).mp s
    obtain ⟨q,z⟩ := yes Q j m.read
    obtain ⟨a₁,b₁⟩ := d.branches _ s.path _ _ m.read
    obtain ⟨a₂,b₂⟩ := f.branches _ s.path _ _ m.read
    obtain ⟨a₃,b₃⟩ := m.inside (keep.down s.path)
    have l' := (left (a₁.region law) (a₂.region law) a₃).2
    have r' := (right (b₁.region law) (b₂.region law) b₃).2
    have o : Question.kids Q (inspect x) (result Q x) := by
      rw [i,q]
      exact Question.join m.read l' r'
    refine ⟨o,?_⟩
    rw [z,← i]
    exact Question.combine o

theorem decideOK (Q : DFA n m) (law : Service.Laws v)
    (h : Free.Path (Compile.machine v (Cycle.image p M u) w) x) :
    root Q p (result Q x)=true ↔ found Q Q.start
      (fun s => reader p s (Contract.input p w) (inspect x)) := by
  have keep : Kept v x := ⟨Markers.Guard.physical v _ _ h,
    Birth.map (Origin.physical v _ _ h) (fun _ _ _ => trivial)⟩
  obtain ⟨_,q,_⟩ := Early.original law p M u w h
  have a := (Radius.root law p M u w).down h
  have b := (Occurrence.root law p M u w).down h
  exact Question.rootRead (correct Q law q a b keep).1 rfl

def query (Q : DFA n m) (h : Option (Version × Nat)) (b : State n m 19) :=
  match h with
  | none => false
  | some (_,j) => if g : j<n then root Q ⟨j,g⟩ (kids b) else false

def accepts (Q : DFA n m) (t : Tree) :=
  query Q (ShortHeader.observe n t) (run Q 19 t)

theorem recognized (Q : DFA n m) : Recognized (accepts Q) := by
  have r : Regular (ShortHeader.observe n) :=
    ⟨_,ShortHeader.bounded (ShortHeader.bound n+5),ShortHeader.read n,
      fun t => congrArg (ShortHeader.read n) (ShortHeader.clipFold (ShortHeader.bound n+5) t)⟩
  exact r.apply (regular Q) (query Q)

#print axioms Relay.Cache.correct
#print axioms Relay.Cache.decideOK
#print axioms Relay.Cache.recognized
end Relay.Cache
