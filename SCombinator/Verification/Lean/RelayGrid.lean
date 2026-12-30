import RelayBoundary

namespace Relay.Grid
open Bare Bare.Tree Input Packets Rows Access Bank
open Blocks (Version)
open Invoice (row)
open _root_.Relay.Boundary (Cut Miss)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Descending finite conjunction. Each numeral is checked at its own index. -/
def All (P : Nat → Prop) : Nat → Prop
  | 0 => True
  | n+1 => P n ∧ All P n
theorem atIndex {P : Nat → Prop} {n} (g : All P n) (j : Nat) (h : j<n) : P j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : j=n
    · subst j; exact g.1
    · exact ih g.2 (by omega)

abbrev MapTo := Nat → Nat × List Tree
def queryWord (m : MapTo) (j : Nat) := b (m j).1 ++ (m j).2
def clock (rates : List Nat) (j : Nat) := (rates[j]?).getD 0
def query (p : Pc) (w : List Tree) (m : MapTo) (rates : List Nat) (j : Nat) : Prop :=
  let i := row j
  let f := Compile.question i j
  if i.probe = 0 then
    if i.pc = p then Cut (clock rates j) f [] w (m i.lane).1 ((m i.lane).2 ++ testAt i)
    else Miss (clock rates j) f w
  else () = ()

theorem questions {p w m rates} (g : All (query p w m rates) 47) :
    Layers.Questions p w (queryWord m) := by
  intro a i l d q
  have t : a.length < 47 := by
    have e : rows.length = 47 := rfl
    rw [d,List.length_append,List.length_cons] at e
    omega
  have f : row a.length = i := by
    rw [row,d,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have h := atIndex g a.length t
  unfold query at h
  dsimp only at h ⊢
  rw [f,ite_eq_left q] at h
  rw [Compile.position d]
  by_cases u : i.pc = p
  · rw [ite_eq_left u] at h ⊢
    rw [queryWord,List.append_assoc]
    exact Boundary.cut h
  · rw [ite_eq_right u] at h ⊢
    exact Boundary.miss h

def raw : MapTo := fun j => (2*j,[G])
def writes (v : Version) (i : Row) (e : Action) : MapTo :=
  fun j => (cost i.pc j,[G] ++ changes v (edit e j))
theorem target (v : Version) (i : Row) (e : Action) :
    queryWord (writes v i e) = Layers.next v i e := by
  funext j
  simp only [queryWord,writes,Layers.next,address,List.append_assoc]

def laneTest (v : Version) (i : Row) (e : Action) (rates : List Nat) (j : Nat) :=
  Cut (clock rates j) A (address e.dest j) (addition v i)
    (writes v i e j).1 (writes v i e j).2
def Bill (v : Version) (k : Nat) (rates : List Nat) : Prop :=
  let i := row k
  match i.edges with
  | [] => True
  | e::_ => All (laneTest v i e rates) 5 ∧
    All (query e.dest (addition v i) (writes v i e) (rates.drop 5)) 47
def Paid (v : Version) (k : Nat) :=
  ∀ e es, (row k).edges = e::es → Layers.Layer v (row k) e

theorem redeem (v : Version) (k : Nat) (rates : List Nat)
    (g : Bill v k rates) : Paid v k := by
  intro e es u
  unfold Bill at g
  dsimp only at g
  rw [u] at g
  change All (laneTest v (row k) e rates) 5 ∧
    All (query e.dest (addition v (row k)) (writes v (row k) e) (rates.drop 5)) 47 at g
  unfold Layers.Layer
  rw [← target]
  exact ⟨fun j t => Boundary.cut (atIndex g.1 j t),questions g.2⟩

theorem complete {v : Version} (g : All (Paid v) 47) : Layers.Finite v := by
  intro i e
  obtain ⟨j,k,f⟩ := List.getElem_of_mem e
  have b : row j = i := by
    simp only [row,List.getElem?_eq_getElem k,f,Option.getD_some]
  rw [← b]
  exact atIndex g j k

#print axioms Relay.Grid.atIndex
#print axioms Relay.Grid.questions
#print axioms Relay.Grid.target
#print axioms Relay.Grid.redeem
#print axioms Relay.Grid.complete
end Relay.Grid
