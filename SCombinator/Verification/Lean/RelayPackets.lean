import RelayRows
import RelayBlocks

/- All five lane widths refer to incoming pushes. A packet separates its gap,
   leading letters, reserve, payment and trailing literals. -/
namespace Relay.Packets
open Bare Bare.Tree Input Rows
open Blocks (Version digit)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def pushed : Edit → Bool
  | .low | .high => true
  | _ => false
def width (p : Pc) (j : Nat) : Nat :=
  if rows.any (fun i => i.edges.any (fun e => decide (e.dest=p) && pushed (edit e j)))
    then 7 else 2
def off (p : Pc) (j : Nat) := ((List.range j).map (width p)).sum
def rankOffset : Nat → Nat
  | 0 => 0
  | 1 => 2
  | _ => 5
def displacement (j n : Nat) := if j=1 then 18+5*n else if j=4 then 9 else 0
def distance (p old : Pc) (j : Nat) (boot : Option Nat) :=
  match boot with
  | some n => off p 5 - off p j + displacement j n
  | none => rows.length + off p 5 - off p j + off old j
def lead : Version → Bool → List Tree
  | .relay, _ => List.replicate 8 A
  | .balanced, false => [A,op A [A,A]]
  | .balanced, true => [op A [A,A],B,A]
def emitter (v : Version) (x : Edit) :=
  match x with
  | .low => op A (lead v false ++ digit v false)
  | .high => op A (lead v true ++ digit v true)
  | _ => op A [A]

structure Packet where
  gap : Nat
  front : List Tree
  pre : Nat
  post : Nat
  rear : Nat
def a (n : Nat) := List.replicate n A
def b (n : Nat) := List.replicate n B
def ask (i : Row) (pos gap : Nat) : Packet :=
  let h := rows.length - pos - 1 + off i.pc i.lane
  let r := 1 + rankOffset i.rank
  let g := op B (mass B h ++ [G] ++ b r ++ [G,B])
  ⟨gap,[g],h+1,r+1,0⟩
def lane (v : Version) (old : Pc) (e : Action) (boot : Option Nat) (gap j : Nat) : Packet :=
  let h := distance e.dest old j boot - 1
  let r := if edit e j = .pop then 6 else 1
  let s := if pushed (edit e j) then 6 else 1
  let g := op B (mass B (h+s+1) ++ [G] ++ b r ++ [emitter v (edit e j)])
  ⟨if j=0 then gap else 0,g :: b s,h+1,r,width e.dest j - 1 - s⟩

def guards (p : Pc) (pos gap : Nat) : List Row → List Packet × Nat
  | [] => ([],gap)
  | i::t =>
    if i.pc = p then
      let g := guards p (pos+1) 0 t
      (ask i pos gap :: g.1,g.2)
    else guards p (pos+1) (gap+1) t
def plan (v : Version) (old : Pc) (e : Action) (boot : Option Nat) :=
  let g := guards e.dest 0 0 rows
  g.1 ++ (List.range 5).map (lane v old e boot g.2)
def rawPacket (p : Packet) := a p.gap ++ p.front ++ a (p.pre+p.post+p.rear)
def extra (p : Packet) (incoming : Nat) := min (p.gap-1) (p.pre-incoming)
def send (p : Packet) (t : List Packet) :=
  min (p.pre-1) (match t with | [] => 0 | q::_ => q.pre)
def pad (p : Packet) (first : Bool) (incoming : Nat) :=
  let n := p.pre - incoming - extra p incoming
  (bif first then mass A n else a n) ++ a p.post
def adjusted (p : Packet) (incoming outgoing : Nat) :=
  let n := extra p incoming
  let gap := if n=0 then a p.gap else op A (mass A n) :: a (p.gap-n-1)
  gap ++ p.front ++ [op A (mass A outgoing)] ++
    a (p.pre-1-outgoing+p.post+p.rear)
def pack (first : Bool) (incoming : Nat) : List Packet → List Tree × List Tree
  | [] => ([],[])
  | p::t =>
    let f := send p t
    let u := pack false f t
    (pad p first incoming ++ u.1,adjusted p incoming f ++ u.2)
def writer (v : Version) (old : Pc) (e : Action) :=
  let w := pack true 0 (plan v old e none)
  op A (w.1 ++ w.2)
def holds : Action := ⟨.scan,.keep,.keep,.keep,.keep,.keep⟩
def initial (v : Version) (n : Nat) := (plan v .scan holds (some n)).flatMap rawPacket

theorem widthPush (i : Row) (e : Action) (j : Nat) (h : i ∈ rows) (u : e ∈ i.edges)
    (k : pushed (edit e j) = true) : width e.dest j = 7 := by
  have v : rows.any (fun d => d.edges.any
      (fun z => decide (z.dest=e.dest) && pushed (edit z j))) = true :=
    List.any_eq_true.mpr ⟨i,h,List.any_eq_true.mpr ⟨e,u,by simp [k]⟩⟩
  simp only [width,v,ite_true]
theorem reserve (i : Row) (e : Action) (j : Nat) (h : i ∈ rows) (u : e ∈ i.edges) :
    (if pushed (edit e j) then 6 else 1) < width e.dest j := by
  cases k : pushed (edit e j) with
  | true => rw [widthPush i e j h u k]; decide
  | false => simp only [Bool.false_eq_true,ite_false]; unfold width; split <;> decide
theorem supply (p : Packet) (incoming : Nat) (h : incoming ≤ p.pre) :
    incoming + extra p incoming + (p.pre - incoming - extra p incoming) = p.pre ∧
    (extra p incoming ≠ 0 → extra p incoming + 1 ≤ p.gap) := by
  unfold extra
  omega
theorem dispatch (p q : Packet) (t : List Packet) :
    send p (q::t) ≤ p.pre - 1 ∧ send p (q::t) ≤ q.pre :=
  ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩
theorem terminal (p : Packet) : send p [] = 0 := by simp [send]

#print axioms Relay.Packets.widthPush
#print axioms Relay.Packets.reserve
#print axioms Relay.Packets.supply
#print axioms Relay.Packets.dispatch
#print axioms Relay.Packets.terminal
end Relay.Packets
