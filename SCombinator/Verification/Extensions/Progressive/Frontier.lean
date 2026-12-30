import Std
namespace Frontier
inductive Tr where
  | s
  | hole (bit : Bool)
  | ap (p : Bool) (x y : Tr)
  deriving Inhabited
open Tr
def par : Tr → Bool
  | s => true
  | hole p => p
  | ap p _ _ => p
def app (x y : Tr) := ap (par x ^^ par y) x y
def o := app s
def t := o s
def f := app t s
def install (k : Tr) (l : List Tr) := l.foldr (fun b h => app (o (o h)) b) k
def a := app (o f) t
def base := app (o (app (o t) s)) s
def b := install base [o (o t)]
def g := install base [o f]
def op (k : Tr) (l : List Tr) := l.foldl (fun h x => install h [s,t,o (o (o x))]) k
def mass (x : Tr) (n : Nat) : List Tr :=
  if n < 2 then List.replicate n x
  else if n%2 == 0 then mass x (n-1) ++ [x] else [op x (mass x (n/2))]
termination_by n
decreasing_by all_goals omega
def aa (n : Nat) := List.replicate n a
def bb (n : Nat) := List.replicate n b
def zero := [op b [op b [b],g,a]] ++ aa 3 ++ [op a [op a [op b [b]],g,a]] ++ aa 5
def one := [op a [op b [g,b]]] ++ aa 4 ++ [op a [op b [op b [b]],g,op a [a]]] ++ aa 4
def emit (m : Int) := if m == 0 then op a ([a,op a [a,a]] ++ zero) else op a ([op a [a,a],b,a] ++ one)
abbrev Edge := String × List Int
structure Row where
  tag : Nat
  phase : String
  lane : Nat
  edges : List Edge
  rank : Nat
def rows : List Row := [
  ⟨0,"null",0,[],0⟩,
  ⟨64,"load",1,[("restore",[9,-1,9,9,9])],1⟩,
  ⟨66,"load",1,[("load",[0,-2,9,9,9])],3⟩,
  ⟨67,"load",1,[("load",[1,-2,9,9,9])],0⟩,
  ⟨51,"restore",0,[("restore",[-1,9,9,9,0])],1⟩,
  ⟨52,"restore",0,[("restore",[-1,9,9,9,1])],2⟩,
  ⟨11,"dec",3,[("dec",[0,9,9,-1,9])],1⟩,
  ⟨12,"dec",3,[("clear",[9,9,9,-1,9])],2⟩,
  ⟨13,"clear",4,[("undo",[9,9,9,0,9])],0⟩,
  ⟨14,"undo",0,[("undo",[-1,9,9,1,9])],1⟩,
  ⟨15,"undo",0,[("skip",[9,9,9,9,9])],0⟩,
  ⟨20,"skip",4,[("sb",[0,9,9,9,-1])],1⟩,
  ⟨21,"skip",4,[("dec",[1,9,9,9,-1])],0⟩,
  ⟨28,"sb",4,[("skip",[0,9,9,9,-1])],1⟩,
  ⟨29,"sb",4,[("skip",[1,9,9,9,-1])],0⟩,
  ⟨10,"dec",3,[("flush",[9,9,9,9,9])],0⟩,
  ⟨17,"flush",0,[("flush",[-1,9,9,9,9])],1⟩,
  ⟨18,"flush",0,[("choose",[9,9,9,9,9])],0⟩,
  ⟨6,"scan",1,[("fork",[9,9,9,0,9])],1⟩,
  ⟨7,"scan",4,[("fork",[9,9,9,1,9])],0⟩,
  ⟨8,"fork",4,[("dec",[9,9,9,0,9]),("dec",[9,9,9,1,9])],0⟩,
  ⟨30,"choose",4,[("write",[0,9,9,9,-1])],1⟩,
  ⟨31,"choose",4,[("more",[1,9,9,9,-1])],0⟩,
  ⟨32,"drop0",1,[("dir0",[0,-1,9,9,-1])],2⟩,
  ⟨62,"drop1",1,[("dir1",[0,-1,9,9,-1])],2⟩,
  ⟨33,"drop0",1,[("dir0",[0,9,9,9,-1])],0⟩,
  ⟨63,"drop1",1,[("dir1",[0,9,9,9,-1])],0⟩,
  ⟨35,"write",4,[("drop0",[0,9,9,9,-1])],1⟩,
  ⟨36,"write",4,[("drop1",[1,9,9,9,-1])],0⟩,
  ⟨37,"dir0",4,[("prev",[0,0,9,9,-1])],1⟩,
  ⟨38,"dir0",4,[("pairs",[1,9,0,9,-1])],0⟩,
  ⟨39,"dir1",4,[("prev",[0,1,9,9,-1])],1⟩,
  ⟨40,"dir1",4,[("pairs",[1,9,1,9,-1])],0⟩,
  ⟨43,"prev",2,[("pairs",[9,0,-1,9,9])],1⟩,
  ⟨44,"prev",2,[("pairs",[9,1,-1,9,9])],2⟩,
  ⟨42,"prev",2,[("pairs",[9,0,9,9,9])],0⟩,
  ⟨45,"pairs",4,[("bit",[0,9,9,9,-1])],1⟩,
  ⟨46,"pairs",4,[("restore",[1,9,9,9,-1])],0⟩,
  ⟨47,"bit",4,[("pairs",[0,9,9,0,-1])],1⟩,
  ⟨48,"bit",4,[("pairs",[1,9,9,1,-1])],0⟩,
  ⟨50,"restore",0,[("scan",[9,9,9,9,9])],0⟩,
  ⟨53,"more",1,[("end",[9,9,9,9,9])],1⟩,
  ⟨54,"more",4,[("emit",[9,-1,9,9,9])],0⟩,
  ⟨55,"emit",1,[("emit+",[9,9,9,9,9])],2⟩,
  ⟨56,"null",0,[],0⟩,
  ⟨57,"emit",1,[("end",[9,9,9,9,9])],0⟩,
  ⟨58,"emit+",1,[("more",[9,-1,9,9,9])],1⟩,
  ⟨59,"null",0,[],0⟩,
  ⟨60,"emit+",4,[("more",[9,-1,9,9,9])],0⟩,
  ⟨61,"null",0,[],0⟩]
def pushes (m : Int) := m == 0 || m == 1
def off (ph : String) (j : Nat) := (List.range j).foldl (fun n i =>
  n + if rows.any (fun r => r.edges.any fun (q,v) => q == ph && pushes v[i]!) then 7 else 2) 0
structure Packet where
  gap : Nat
  front : List Tr
  pre : Nat
  post : Nat
  rear : Nat
  deriving Inhabited
def writer (ph : String) (edge : Edge) : Tr := Id.run do
  let (q,v) := edge
  let mut ps : Array Packet := #[]
  let mut gap := 0
  for (r,i) in rows.zipIdx do
    if r.phase != q then gap := gap+1
    else
      let h := 49-i+off q r.lane
      let k := [1,3,6,8][r.rank]!
      ps := ps.push ⟨gap,[op b (mass b h ++ [g] ++ bb k ++ [g,b])],h+1,k+1,0⟩
      gap := 0
  for i in [:5] do
    let m := v[i]!
    let u := off q 5 - off q i + 50 + off ph i
    let k := if pushes m then 6 else 1
    let z := if m == -2 then 11 else if m == -1 then 6 else 1
    let lead := op b (mass b (u+k) ++ [g] ++ bb z ++ [if pushes m then emit m else op a [a]])
    ps := ps.push ⟨gap,lead::bb k,u,z,off q (i+1)-off q i-1-k⟩
    gap := 0
  let mut l := []
  let mut r := []
  for i in [:ps.size] do
    let h := ps[i]!
    let u := if i == 0 then 0 else min (ps[i-1]!.pre-1) h.pre
    let d := if i+1 == ps.size then 0 else min (h.pre-1) (ps[i+1]!.pre)
    let e := min (h.gap-1) (h.pre-u)
    let n := h.pre-u-e
    l := l ++ (if i == 0 then mass a n else aa n) ++ aa h.post
    r := r ++ (if e == 0 then aa h.gap else op a (mass a e)::aa (h.gap-1-e)) ++
      h.front ++ [op a (mass a d)] ++ aa (h.pre-1-d+h.post+h.rear)
  return op a (l++r)

def project (h : Tr) (bit : Bool) : Option (List Nat) := Id.run do
  let mut x := h
  let mut q := [hole bit]
  let mut bits : Array Bool := #[]
  for _ in [:600000] do
    match x with
    | hole _ =>
      if bits.size < 53738 then return none
      return some (bits.size :: [1698,8013,49537,51395,53577,53737].map fun i =>
        if bits[bits.size+42-i]! then 1 else 0)
    | ap _ l r => q := r::q; x := l
    | s =>
      match q with
      | u::v::z::rest =>
        bits := bits.push (!par z)
        q := z::app v z::rest
        x := u
      | _ => return none
  return none

abbrev Summary := Nat × Nat × Nat × List Nat
def expected : List Summary := [
  (64,0,0,[89857,0,0,0,0,1,1]),
  (66,0,0,[105478,0,0,0,1,0,1]),
  (67,0,0,[107566,0,0,0,0,0,0]),
  (51,0,0,[98775,0,0,0,0,0,0]),
  (52,0,0,[100863,1,0,0,1,0,0]),
  (11,0,0,[106476,0,0,0,1,0,1]),
  (12,0,0,[72333,0,0,1,0,0,1]),
  (13,0,0,[85467,0,0,0,0,0,0]),
  (14,0,0,[89338,0,0,1,0,0,0]),
  (15,0,0,[79003,0,0,0,0,1,0]),
  (20,0,0,[90364,1,1,1,0,0,1]),
  (21,0,0,[107753,0,0,0,1,0,1]),
  (28,0,0,[91189,1,1,1,0,0,1]),
  (29,0,0,[93277,1,1,0,1,0,0]),
  (10,0,0,[74637,0,0,1,0,0,1]),
  (17,0,0,[71187,1,0,0,0,0,0]),
  (18,0,0,[71133,1,0,0,0,0,0]),
  (6,0,0,[77459,0,0,0,0,0,0]),
  (7,0,0,[79547,0,0,0,0,0,0]),
  (8,0,0,[102160,0,0,1,0,0,0]),
  (8,1,0,[104248,0,0,1,1,1,0]),
  (30,0,0,[81727,1,0,1,0,0,0]),
  (31,0,0,[79392,1,0,0,1,0,1]),
  (32,0,0,[85363,1,1,0,1,0,0]),
  (62,0,0,[84734,1,1,0,1,0,0]),
  (33,0,0,[84353,1,1,1,1,1,1]),
  (63,0,0,[83724,1,1,1,1,1,0]),
  (35,0,0,[84836,1,1,1,0,1,1]),
  (36,0,0,[86652,1,1,0,1,0,0]),
  (37,0,0,[101707,1,1,0,0,1,1]),
  (38,0,0,[106785,0,0,0,1,1,0]),
  (39,0,0,[103795,1,1,0,0,1,1]),
  (40,0,0,[108873,0,0,0,0,1,1]),
  (43,0,0,[98345,1,0,0,0,0,0]),
  (44,0,0,[100433,1,0,0,0,1,0]),
  (42,0,0,[97335,1,0,0,1,1,0]),
  (45,0,0,[87782,0,0,1,0,1,1]),
  (46,0,0,[106168,0,0,0,0,0,0]),
  (47,0,0,[104697,0,0,0,1,1,0]),
  (48,0,0,[108873,0,0,0,1,1,1]),
  (50,0,0,[74769,0,0,1,0,0,0]),
  (53,0,0,[60039,0,0,1,0,1,0]),
  (54,0,0,[68425,0,0,0,0,0,0]),
  (55,0,0,[63306,1,0,0,1,1,1]),
  (57,0,0,[56534,1,0,0,1,1,1]),
  (58,0,0,[68496,1,0,0,0,0,1]),
  (60,0,0,[68496,1,0,0,0,0,1]),
  (64,0,1,[89857,0,1,1,1,0,1]),
  (66,0,1,[105478,1,1,1,0,1,0]),
  (67,0,1,[107566,1,1,1,1,1,1]),
  (51,0,1,[98775,1,1,1,1,1,1]),
  (52,0,1,[100863,0,1,1,0,1,0]),
  (11,0,1,[106476,0,0,1,0,1,0]),
  (12,0,1,[72333,1,0,0,1,0,0]),
  (13,0,1,[85467,1,1,1,1,1,1]),
  (14,0,1,[89338,1,1,0,1,0,0]),
  (15,0,1,[79003,1,1,1,0,0,1]),
  (20,0,1,[90364,0,0,0,1,1,0]),
  (21,0,1,[107753,1,0,1,0,1,1]),
  (28,0,1,[91189,0,0,0,1,1,0]),
  (29,0,1,[93277,0,0,1,0,0,1]),
  (10,0,1,[74637,1,0,0,1,1,0]),
  (17,0,1,[71187,1,1,1,1,1,1]),
  (18,0,1,[71133,1,1,1,1,1,1]),
  (6,0,1,[77459,1,1,1,1,1,1]),
  (7,0,1,[79547,1,1,1,1,1,1]),
  (8,0,1,[102160,1,1,0,1,1,1]),
  (8,1,1,[104248,1,1,1,0,0,1]),
  (30,0,1,[81727,0,1,1,0,0,1]),
  (31,0,1,[79392,0,1,1,0,1,0]),
  (32,0,1,[85363,0,0,1,1,1,1]),
  (62,0,1,[84734,0,0,1,1,1,1]),
  (33,0,1,[84353,0,0,0,0,0,0]),
  (63,0,1,[83724,0,0,0,0,0,1]),
  (35,0,1,[84836,0,0,0,1,0,0]),
  (36,0,1,[86652,0,0,1,0,0,1]),
  (37,0,1,[101707,0,0,0,1,0,0]),
  (38,0,1,[106785,1,0,0,0,0,1]),
  (39,0,1,[103795,0,0,1,0,0,0]),
  (40,0,1,[108873,1,0,1,0,0,0]),
  (43,0,1,[98345,1,1,0,0,0,1]),
  (44,0,1,[100433,1,1,1,0,0,1]),
  (42,0,1,[97335,1,1,1,0,0,1]),
  (45,0,1,[87782,1,0,0,1,0,0]),
  (46,0,1,[106168,1,1,1,1,1,1]),
  (47,0,1,[104697,1,0,0,0,0,1]),
  (48,0,1,[108873,1,0,1,0,0,0]),
  (50,0,1,[74769,1,1,0,1,1,1]),
  (53,0,1,[60039,1,1,1,1,0,0]),
  (54,0,1,[68425,1,1,1,1,1,0]),
  (55,0,1,[63306,1,1,1,0,0,0]),
  (57,0,1,[56534,1,1,1,1,1,1]),
  (58,0,1,[68496,1,1,1,0,1,1]),
  (60,0,1,[68496,1,1,1,0,1,1])]
def generate : List Summary := [0,1].flatMap fun bit => rows.flatMap fun r =>
  r.edges.zipIdx.map fun (e,j) =>
    (r.tag,j,bit,(project (writer r.phase e) (bit == 1)).getD [])
#eval show IO Unit from do
  let output := generate
  if output != expected then throw (IO.userError "projection mismatch")
  IO.println s!"{output.length} writer projections verified"

def valid (v : Summary) : Bool :=
  match v with
  | (tag,_,bit,[n,h,i,j,k,l,m]) =>
    let want := if tag == 33 then 1 else if tag == 63 then 2 else 0
    let u := 1-bit
    let sym := if h == u && j == u && k == u then (if m == u then 1 else 2) else 0
    let old := if bit == 0 && i*k*l == 1 then 2-m else 0
    let short := if bit == 0 && j*k == 1 then 2-m else 0
    let odd := [8,37,39,47,57,58,60].contains tag
    n >= 53695 && sym == want && ((bit == 1) != odd || (old == want && short == want))
  | _ => false
theorem separation : expected.all valid = true := by decide
theorem allEdges : expected.map (fun v => (v.1,v.2.1,v.2.2.1)) =
    [0,1].flatMap (fun bit => rows.flatMap (fun r =>
      (List.range r.edges.length).map fun i => (r.tag,i,bit))) := by decide
theorem disjoint (w : Nat) (long : w % 131072 = 131072 - 1 - 118374 ∨
    w % 131072 = 118374) : w % 2048 ≠ 239 := by omega
theorem appendCut (x y u v : List Bool) (h : x = y) (k : u = v) :
    x ++ u = y ++ v := by rw [h,k]
def pre (u v : List Bool) : Prop := ∃ x, v = u ++ x
theorem cuts (d : Nat → Nat) (src obs : Nat → List Bool)
    (step : ∀ i, d i < d (i+1)) (mono : ∀ i j, i ≤ j → pre (obs i) (obs j))
    (eq : ∀ i, obs (d i) = src i) (w : List Bool) :
    (∃ i, pre w (obs i)) ↔ (∃ i, pre w (src i)) := by
  constructor
  · rintro ⟨i,u,hu⟩
    have hc : ∀ n, n ≤ d n := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.lt_of_le_of_lt ih (step k)
    obtain ⟨v,hv⟩ := mono i (d i) (hc i)
    exact ⟨i,u++v,by rw [← eq, hv, hu,List.append_assoc]⟩
  · rintro ⟨i,h⟩
    exact ⟨d i,by rw [eq]; exact h⟩
#print axioms separation
#print axioms allEdges
#print axioms disjoint
#print axioms cuts
end Frontier
