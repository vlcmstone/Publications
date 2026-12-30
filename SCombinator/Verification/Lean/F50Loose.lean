import F50ExactMemory
import F50Examples

/- At a terminal port, forgetting the journal and the first-guard condition
   admits an unbounded family of fictitious outputs, even on a real run.
   No fictitious note is thereby emitted in the actual S reduction. -/
namespace Fixed50.Loose
open Bare Relay Boundaries
open Input (raw)
open Fixed50.Grid (row)
open Fixed50.Price (Journey)
open Fixed50.ExactMemory (after push)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def table := file 0 (Blocks.twin Examples.retired)
def stage (p : Rows.Pc) (r o : Word) : Config :=
  .run ⟨p,[true,true,true],r,[],[],[true],o⟩
def atBit (u o : Word) := stage .more (raw u) o
def done (o : Word) := stage .stop [] o
def tags : List Nat := [7,8,11,12,13,14,15,21,12,13,15,21,11,11,10,17,17,18,31]
def pre := preamble table ++ tags

def follow : List Nat → Config → Option Config
  | [], s => some s
  | j::js, s =>
    match step s with
    | none => none
    | some (k,u) => if k=j then follow js u else none

variable {s t : Config} {l : List Tree} {u v o : Word} {b c : Bool}

theorem run {js : List Nat} (h : follow js s = some t) : Journey s js t := by
  induction js generalizing s with
  | nil =>
    have e : s=t := Option.some.inj h
    subst t
    exact .nil _
  | cons j js ih =>
    rw [follow] at h
    cases f : step s with
    | none => rw [f] at h; contradiction
    | some m =>
      obtain ⟨k,y⟩ := m
      rw [f] at h
      by_cases e : k=j
      · subst k
        exact .cons f (ih (s:=y) (by simpa using h))
      · simp [e] at h

theorem bytes : table=[true,true,true,true] := by rfl'

theorem arrive (u : Word) (g : u ≠ []) :
    Journey (start table (raw u)) pre (atBit u []) := by
  refine ExactMemory.join (Price.quiet (loading table (raw u)).1) (run ?_)
  rw [bytes]
  cases u with
  | nil => contradiction
  | cons b u => rfl'

def note (b : Bool) := bif b then 60 else 58
def exit : Word → List Nat
  | [] => [53]
  | b::u => 54::55::note b::exit u

theorem selectBit (b : Bool) (u o : Word) :
    step (stage .present (b::raw u) o) = some (note b,atBit u (o++[b])) := by
  cases b <;> rfl'

theorem finish (u o : Word) : Journey (atBit u o) (exit u) (done (o++u)) := by
  induction u generalizing o with
  | nil =>
    rw [List.append_nil]
    exact .cons (i:=53) rfl (.nil _)
  | cons b u ih =>
    refine .cons (i:=54) (u:=stage .emit (b::raw u) o) rfl ?_
    refine .cons (i:=55) (u:=stage .present (b::raw u) o) rfl ?_
    refine .cons (selectBit b u o) ?_
    have h := ih (o++[b])
    rw [List.append_assoc] at h
    exact h

theorem actual (u : Word) (g : u ≠ []) :
    Journey (start table (raw u)) (pre++exit u) (done u) :=
  ExactMemory.join (arrive u g) (finish u [])

def stay (p : Rows.Pc) : Action := .old ⟨p,.keep,.keep,.keep,.keep,.keep⟩
def consume (p : Rows.Pc) : Action := .old ⟨p,.keep,.pop,.keep,.keep,.keep⟩

theorem inRows (k : Nat) (h : k < 50) : row k ∈ rows := by
  have f : k < rows.length := by rw [inventory.1];exact h
  rw [Fixed50.Grid.row,List.getElem?_eq_getElem f]
  exact List.getElem_mem f

theorem twoNotes (u o : Word) :
    let a := stage .present (false::raw u) o
    enabled (row 46) a = true ∧ enabled (row 48) a = true ∧
    Trial.issued (row 46) = Trial.issued (row 48) ∧
    (row 46).note = some false ∧ (row 48).note = some true ∧
    step a = some (58,atBit u (o++[false])) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem last (g : History (atBit [] o) l) : History (done o) (push 53 l) :=
  History.write (e:=stay .stop) g (inRows 41 (by decide)) rfl (.head _) rfl

theorem enter (g : History (atBit (b::u) o) l) :
    History (stage .present (b::raw u) o) (push 55 (push 54 l)) := by
  have h : History (stage .emit (b::raw u) o) (push 54 l) :=
    History.write (e:=consume .emit) g (inRows 42 (by decide)) rfl (.head _) rfl
  exact History.write (e:=stay .present) h (inRows 43 (by decide)) rfl (.head _) rfl

theorem leave (g : History (stage .present (b::raw u) o) l) (h : b=true → c=true) :
    History (atBit u (o++[c])) (push (note b) l) := by
  cases c with
  | false =>
    cases b with
    | true => cases h rfl
    | false =>
      exact History.write (e:=consume .more) g (inRows 46 (by decide)) rfl (.head _) rfl
  | true =>
    have e : push (note b) l = push 60 l := by cases b <;> rfl'
    rw [e]
    exact History.write (e:=consume .more) g (inRows 48 (by decide)) rfl (.head _) rfl

inductive Raises : Word → Word → Prop where
  | nil : Raises [] []
  | cons {b c : Bool} {u v : Word} : (b=true → c=true) → Raises u v → Raises (b::u) (c::v)

theorem inflate (f : Raises u v) (g : History (atBit u o) l) :
    History (done (o++v)) (after l (exit u)) := by
  induction f generalizing o l with
  | nil =>
    rw [List.append_nil]
    exact last g
  | @cons b c u v h _ ih =>
    have k := ih (leave (enter g) h)
    rw [List.append_assoc] at k
    exact k

theorem bottom (v : Word) : Raises (List.replicate v.length false) v := by
  induction v with
  | nil => exact .nil
  | cons b v ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons (by intro h;cases h) ih

theorem real (u : Word) (g : u ≠ []) :
    ∃ k y, Beacon.Trace k (Physical.seed (channel table (raw u)))
        (Price.wrapped (channel table (raw u)) y) ∧
      ∃ z l, y = Safety.cursor rows z l ∧ Beacon.Notes l u ∧ Trial.Memory (done u) z ∧
        ∀ v, Raises u v → Trial.Memory (done v) z := by
  let r := Physical.data (channel table (raw u))
  obtain ⟨n,y,_,path,a⟩ := ExactMemory.realized (actual u g)
  obtain ⟨z,l,hist,stack,o,_,e⟩ := a
  obtain ⟨_,_,_,_,_,_,old,_,_,_,_⟩ := ExactMemory.realized (arrive u g)
  refine ⟨n,y,path,z,l,e,o,⟨_,hist,stack⟩,?_⟩
  intro v h
  have t := inflate h old
  rw [ExactMemory.concat] at stack
  exact ⟨after (after r pre) (exit u),t,stack⟩

theorem anyOutput (n : Nat) (h : 0 < n) :
    ∃ z, ∀ v : Word, v.length=n → Trial.Memory (done v) z := by
  have g : List.replicate n false ≠ [] := by
    intro e
    have d := congrArg List.length e
    simp at d
    omega
  obtain ⟨_,_,_,z,_,_,_,_,all⟩ := real _ g
  refine ⟨z,fun v e => all v ?_⟩
  rw [← e]
  exact bottom v

#print axioms Fixed50.Loose.run
#print axioms Fixed50.Loose.bytes
#print axioms Fixed50.Loose.arrive
#print axioms Fixed50.Loose.selectBit
#print axioms Fixed50.Loose.finish
#print axioms Fixed50.Loose.actual
#print axioms Fixed50.Loose.inRows
#print axioms Fixed50.Loose.twoNotes
#print axioms Fixed50.Loose.last
#print axioms Fixed50.Loose.enter
#print axioms Fixed50.Loose.leave
#print axioms Fixed50.Loose.inflate
#print axioms Fixed50.Loose.bottom
#print axioms Fixed50.Loose.real
#print axioms Fixed50.Loose.anyOutput
end Fixed50.Loose
