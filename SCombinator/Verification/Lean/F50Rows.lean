import RelayController
import RelayCompile

/- Exactly three load rows after the long probe. The 47 old entries are
   imported as data, and every position is recomputed for the new list. -/
namespace Fixed50
open Relay
abbrev Word := List Bool
inductive Phase where
  | load
  | run (pc : Rows.Pc)
  deriving DecidableEq
inductive Config where
  | load (y r : Word)
  | run (s : Rows.State)
def Config.phase : Config → Phase
  | .load _ _ => .load
  | .run s => .run s.pc
def Config.out : Config → Word
  | .load _ _ => []
  | .run s => s.out
def Config.slot : Config → Nat → Word
  | .load y _, 0 => y
  | .load _ r, 1 => r
  | .load _ _, _+2 => []
  | .run s, j => Rows.slot s j
def Config.safe : Config → Prop
  | .load _ r => r ≠ []
  | .run _ => True

inductive Edit where
  | old (e : Rows.Edit)
  | two
  deriving DecidableEq
inductive Action where
  | old (e : Rows.Action)
  | separate
  | take (b : Bool)
def Action.dest : Action → Phase
  | .old e => .run e.dest
  | .separate => .run .restore
  | .take _ => .load
def Action.edit : Action → Nat → Edit
  | .old e,j => .old (Rows.edit e j)
  | .separate,1 => .old .pop
  | .take b,0 => .old (bif b then .high else .low)
  | .take _,1 => .two
  | _,_ => .old .keep
inductive Line where
  | old (i : Rows.Row)
  | separate
  | take (b : Bool)
def Line.phase : Line → Phase
  | .old i => .run i.pc
  | _ => .load
def Line.tag : Line → Nat
  | .old i => i.tag
  | .separate => 64
  | .take b => bif b then 67 else 66
def Line.lane : Line → Nat
  | .old i => i.lane
  | _ => 1
def Line.rank : Line → Nat
  | .old i => i.rank
  | .separate => 1
  | .take b => bif b then 0 else 3
def Line.probe : Line → Nat
  | .old i => i.probe
  | _ => 0
def Line.note : Line → Option Bool
  | .old i => i.note
  | _ => none
def Line.edges : Line → List Action
  | .old i => i.edges.map Action.old
  | .separate => [.separate]
  | .take b => [.take b]
def rows : List Line :=
  (Rows.rows.take 1).map Line.old ++ [.separate,.take false,.take true] ++
    Rows.rows.tail.map Line.old

def enabled : Line → Config → Bool
  | .old i, .run s => Rows.enabled i s
  | .separate, .load _ r => Rows.test 1 r 1
  | .take false, .load _ r => Rows.test 1 r.tail 1
  | .take true, .load _ _ => true
  | _,_ => false
def allowed : Action → Config → Bool
  | .old e, .run s => Rows.allowed e s
  | .separate, .load _ r => !r.isEmpty
  | .take _, .load _ (_::_::_::_) => true
  | _,_ => false
def restore (y r x : Word) : Rows.State := ⟨.restore,y,r,[],[],x,[]⟩
def update (i : Line) : Action → Config → Config
  | .old e, .run s =>
    match i with
    | .old z => .run (Rows.update z e s)
    | _ => .run s
  | .separate, .load y r => .run (restore y r.tail [])
  | .take b, .load y r => .load (b::y) r.tail.tail
  | _, s => s

def select (i : Line) (s : Config) : Option (Nat × Config) :=
  match i.edges with
  | [] => none
  | e::_ => if allowed e s then some (i.tag,update i e s) else none
def stepOn (s : Config) : List Line → Option (Nat × Config)
  | [] => none
  | i::t => if enabled i s then select i s else stepOn s t
def step (s : Config) := stepOn s rows
def includeResult (r : Nat × Rows.State) := (r.1,Config.run r.2)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
theorem inventory : rows.length = 50 ∧ (rows.map Line.tag).Nodup ∧
    ((rows.filter (fun i => i.probe != 0)).map Line.tag = [0,56,59,61]) ∧
    (rows.flatMap Line.edges).length = 47 ∧
    (rows.filter (fun i => i.edges.length == 2)).map Line.tag = [8] ∧
    (rows.filter (fun i => i.probe == 0)).length = 46 ∧
    rows.all (fun i => decide (i.lane < 5 ∧ i.rank ≤ 3) &&
      decide (i.edges.length = (if i.probe = 0 then if i.tag = 8 then 2 else 1 else 0))) = true := by
  decide

theorem suffix (s : Rows.State) (t : List Rows.Row) :
    stepOn (.run s) (t.map Line.old) = (Rows.stepOn s t).map includeResult := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [List.map_cons,stepOn,Rows.stepOn]
    cases h : Rows.enabled i s with
    | false => simpa only [enabled,h,Bool.false_eq_true,ite_false] using ih
    | true =>
      simp only [enabled,h,ite_true,select,Line.edges,Rows.select]
      cases i.edges with
      | nil => rfl
      | cons e l => cases g : Rows.allowed e s <;>
          simp [allowed,g,Line.tag,update,includeResult]

theorem continuation (s : Rows.State) :
    step (.run s) = (Rows.step s).map includeResult := by
  exact suffix s Rows.rows

theorem first {s z : Config} {j} {t : List Line} (h : stepOn s t = some (j,z)) :
    ∃ (a : List Line) (i : Line) (b : List Line) (e : Action) (r : List Action),
      t = a ++ i::b ∧ (∀ k ∈ a, enabled k s = false) ∧ enabled i s = true ∧
      i.edges = e::r ∧ allowed e s = true ∧ j = i.tag ∧ z = update i e s := by
  induction t with
  | nil => contradiction
  | cons i t ih =>
    cases g : enabled i s with
    | false =>
      simp only [stepOn,g,Bool.false_eq_true,ite_false] at h
      obtain ⟨a,k,b,e,r,rfl,f,v⟩ := ih h
      exact ⟨i::a,k,b,e,r,rfl,fun x u => (List.mem_cons.mp u).elim
        (fun p => p.symm ▸ g) (f x),v⟩
    | true =>
      rw [stepOn,ite_eq_left g,select] at h
      cases m : i.edges with
      | nil => rw [m] at h; contradiction
      | cons e r =>
        cases v : allowed e s with
        | false => simp [m,v] at h
        | true =>
          simp only [m,v,ite_true,Option.some.injEq,Prod.mk.injEq] at h
          exact ⟨[],i,t,e,r,rfl,by simp,g,m,v,h.1.symm,h.2.symm⟩

theorem safeUpdate {i : Line} {e : Action} {s : Config}
    (h : allowed e s = true) : (update i e s).safe := by
  cases s with
  | run a =>
    cases e with
    | old z => cases i <;> exact True.intro
    | separate | take => contradiction
  | load y r =>
    cases e with
    | separate => exact True.intro
    | old => contradiction
    | take b =>
      match r with
      | [] | [_] | [_,_] => contradiction
      | _::_::u::w => exact List.cons_ne_nil u w

#print axioms Fixed50.inventory
#print axioms Fixed50.suffix
#print axioms Fixed50.continuation
#print axioms Fixed50.first
#print axioms Fixed50.safeUpdate
end Fixed50
