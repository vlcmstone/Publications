import F50Initial

namespace Fixed50.Grid
open Bare Bare.Tree Relay Physical Boundaries
open Input (A B G)
open Packets (b)
open _root_.Relay.Grid (MapTo queryWord clock All atIndex)
open _root_.Relay.Boundary (Cut Miss)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def row (j : Nat) := (rows[j]?).getD Line.separate
def query (p : Phase) (w : List Tree) (m : MapTo) (rates : List Nat) (j : Nat) : Prop :=
  let i := row j
  let f := question i j
  if i.probe = 0 then
    if i.phase = p then Cut (clock rates j) f [] w (m i.lane).1 ((m i.lane).2 ++ testAt i)
    else Miss (clock rates j) f w
  else () = ()

theorem questions {p w m rates} (g : All (query p w m rates) 50) :
    Questions p w (queryWord m) := by
  intro a i l d q
  have t : a.length < 50 := by
    have e := inventory.1
    rw [d,List.length_append,List.length_cons] at e
    omega
  have f : row a.length = i := by
    rw [row,d,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have h := atIndex g a.length t
  unfold query at h
  dsimp only at h ⊢
  rw [f,ite_eq_left q] at h
  rw [position d]
  by_cases u : i.phase = p
  · rw [ite_eq_left u] at h ⊢
    rw [queryWord,List.append_assoc]
    exact Relay.Boundary.cut h
  · rw [ite_eq_right u] at h ⊢
    exact Relay.Boundary.miss h

def raw : MapTo := fun j => (off .load j,[G])
def writes (p : Phase) (e : Action) : MapTo :=
  fun j => (rows.length + off p j,[G] ++ changeAt (e.edit j))
theorem target (p : Phase) (e : Action) :
    queryWord (writes p e) = next p e := by
  funext j
  simp only [queryWord,writes,next,addressOf,List.append_assoc]

def laneTest (p : Phase) (e : Action) (rates : List Nat) (j : Nat) :=
  Cut (clock rates j) A (addressOf e.dest j) (addition p e)
    (writes p e j).1 (writes p e j).2

def actions := rows.flatMap (fun i => i.edges.map (fun e => (i.phase,e)))
def entry (k : Nat) := (actions[k]?).getD (Phase.load,Action.separate)
def Bill (k n : Nat) (rates : List Nat) : Prop :=
  let p := (entry k).1
  let e := (entry k).2
  let f := writer p e
  (Invoice.render (Invoice.parse f) = f ∧
    Invoice.run n (Invoice.parse f) [] [] = some (addition p e)) ∧
  All (laneTest p e rates) 5 ∧
  All (query e.dest (addition p e) (writes p e) (rates.drop 5)) 50
def Paid (k : Nat) :=
  let p := (entry k).1
  let e := (entry k).2
  Machine.Eval (writer p e) [] [] false (addition p e) ∧ Layer p e
theorem redeem (k n : Nat) (rates : List Nat) (g : Bill k n rates) : Paid k := by
  obtain ⟨⟨a,b⟩,h,q⟩ := g
  have w := Invoice.sound b
  rw [a] at w
  refine ⟨w,?_⟩
  unfold Layer
  rw [← target]
  exact ⟨fun j t => Relay.Boundary.cut (atIndex h j t),questions q⟩

theorem cover (g : All Paid 47) (i : Line) (h : i ∈ rows) (e : Action) (r : e ∈ i.edges) :
    Machine.Eval (writer i.phase e) [] [] false (addition i.phase e) ∧ Layer i.phase e := by
  have u : (i.phase,e) ∈ actions :=
    List.mem_flatMap.mpr ⟨i,h,List.mem_map.mpr ⟨e,r,rfl⟩⟩
  obtain ⟨j,k,f⟩ := List.getElem_of_mem u
  have b : entry j = (i.phase,e) := by
    simp only [entry,List.getElem?_eq_getElem k,f,Option.getD_some]
  have z : actions.length = 47 := by rfl'
  have a := atIndex g j (by omega)
  unfold Paid at a
  rw [b] at a
  exact a

theorem complete (init : Questions .load Initial.headPart Initial.toLane) (g : All Paid 47) :
    Reads ∧ Writes ∧ Finite := by
  have f : Finite := fun i h e r => (cover g i h e r).2
  exact ⟨reads (Initial.init init) f,fun i h e r => (cover g i h e r).1,f⟩

#print axioms Fixed50.Grid.questions
#print axioms Fixed50.Grid.target
#print axioms Fixed50.Grid.redeem
#print axioms Fixed50.Grid.cover
#print axioms Fixed50.Grid.complete
end Fixed50.Grid
