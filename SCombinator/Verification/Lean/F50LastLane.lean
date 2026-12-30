import F50TurnCost

/- A uniform physical lower bound from the five stack lanes.
   The last one has no successor to which it could lend its reserve.
   This argument does not enumerate the 47 writers. -/
namespace Fixed50.LastLane
open Bare Relay Physical
open Relay.Packets (Packet adjusted send pack)
open Fixed50.Price (added)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

def item (p : Phase) (e : Action) (g j : Nat) :=
  lane e.dest (e.edit j) (rows.length + off e.dest 5 - off e.dest j + off p j) g j

theorem wide (p : Phase) (j : Nat) : 2 ≤ width p j := by
  unfold width
  split <;> decide

theorem nextOffset (p : Phase) (j : Nat) : off p (j+1) = off p j + width p j := by
  simp [off,List.range_succ]

theorem span (p : Phase) (j : Nat) : 2*j ≤ off p j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have := wide p j
    rw [nextOffset]
    omega

theorem base (p : Phase) (e : Action) (g : Nat) :
    60 ≤ (item p e g 4).pre := by
  have a : off e.dest 5 = off e.dest 4 + width e.dest 4 := nextOffset _ _
  have b := wide e.dest 4
  have c := span p 4
  change 60 ≤ (rows.length + off e.dest 5 - off e.dest 4 + off p 4 - 1) + 1
  rw [inventory.1,a]
  omega

theorem fee (e : Edit) : 1 ≤ pay e := by
  cases e with
  | two => decide
  | old a => cases a <;> decide

theorem front (p : Phase) (e : Action) (g j : Nat) :
    2 ≤ (item p e g j).front.length := by
  simp only [item,lane,List.length_cons,Packets.b,List.length_replicate]
  split <;> decide

theorem laneCost (p : Phase) (e : Action) (g j u v : Nat) :
    4 + ((item p e g j).pre - 1 - v) ≤ (adjusted (item p e g j) u v).length := by
  have f := front p e g j
  have a : 1 ≤ (item p e g j).post := fee _
  generalize item p e g j = z at f a ⊢
  simp only [adjusted,List.length_append,Packets.a,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

theorem bottom (p : Phase) (e : Action) (g u : Nat) (f : Bool) :
    63 ≤ (pack f u [item p e g 4]).2.length := by
  have a := base p e g
  have b := laneCost p e g 4 u 0
  have z : send (item p e g 4) [] = 0 := by simp [send]
  rw [pack]
  simp only [z,pack,List.append_nil]
  omega

theorem extend (p : Phase) (e : Action) (g j : Nat) (t : List Packet) {k : Nat}
    (h : ∀ (u : Nat) (f : Bool), k ≤ (pack f u t).2.length) (u : Nat) (f : Bool) :
    k+4 ≤ (pack f u (item p e g j :: t)).2.length := by
  let v := send (item p e g j) t
  have a := laneCost p e g j u v
  have b := h v false
  rw [pack]
  change k+4 ≤ (adjusted (item p e g j) u v ++ (pack false v t).2).length
  rw [List.length_append]
  omega

theorem lanes (p : Phase) (e : Action) (g u : Nat) (f : Bool) :
    79 ≤ (pack f u ((List.range 5).map (item p e g))).2.length := by
  let y := item p e g
  have a := extend p e g 3 [y 4] (k:=63) (bottom p e g)
  have b := extend p e g 2 [y 3,y 4] (k:=67) a
  have c := extend p e g 1 [y 2,y 3,y 4] (k:=71) b
  exact extend p e g 0 [y 1,y 2,y 3,y 4] (k:=75) c u f

theorem suffix (p : Phase) (e : Action) (g : Nat) (t : List Packet) (u : Nat) (f : Bool) :
    79 ≤ (pack f u (t ++ (List.range 5).map (item p e g))).2.length := by
  induction t generalizing u f with
  | nil => exact lanes p e g u f
  | cons i t ih =>
    rw [List.cons_append,pack]
    let v := send i (t ++ (List.range 5).map (item p e g))
    change 79 ≤ (adjusted i u v ++ (pack false v (t ++ (List.range 5).map (item p e g))).2).length
    rw [List.length_append]
    exact Nat.le_trans (ih v false) (Nat.le_add_left _ _)

theorem writerFloor (p : Phase) (e : Action) : 79 ≤ (addition p e).length :=
  suffix p e (guards e.dest 0 0 rows).2 (guards e.dest 0 0 rows).1 0 true

theorem hit {s t : Config} {j : Nat} (h : step s = some (j,t)) :
    79 ≤ added j ∧ 1003 ≤ TurnCost.extra j ∧ t.out.length ≤ s.out.length + 1 := by
  obtain ⟨a,i,b,e,r,d,_,_,edge,ok,rfl,rfl⟩ := Fixed50.first h
  have w : 79 ≤ (Trial.issued i).length := by
    rw [Trial.issued,edge]
    exact writerFloor i.phase e
  have mem : i ∈ rows := by rw [d];simp
  rw [Price.layer mem,TurnCost.found d,Potential.extra,← Trial.output edge ok]
  refine ⟨w,by omega,?_⟩
  change (match i.note with | none => s.out | some j => s.out++[j]).length ≤ _
  cases i.note <;> simp

#print axioms Fixed50.LastLane.wide
#print axioms Fixed50.LastLane.nextOffset
#print axioms Fixed50.LastLane.span
#print axioms Fixed50.LastLane.base
#print axioms Fixed50.LastLane.fee
#print axioms Fixed50.LastLane.front
#print axioms Fixed50.LastLane.laneCost
#print axioms Fixed50.LastLane.bottom
#print axioms Fixed50.LastLane.extend
#print axioms Fixed50.LastLane.lanes
#print axioms Fixed50.LastLane.suffix
#print axioms Fixed50.LastLane.writerFloor
#print axioms Fixed50.LastLane.hit
end Fixed50.LastLane
