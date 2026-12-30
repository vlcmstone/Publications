import F50Rows

/- Paths.js tests a literal 1 for the second guard of Y, L and Q.
   The corresponding physical question asks only for nonemptiness.
   Equality is required at the first successful guard, not at every one. -/
namespace Fixed50.Priority
open Relay
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def special (i : Rows.Row) := decide (i.rank=2 ∧ i.lane≠1 ∧ i.lane≠4)
def narrowed : Line → Config → Bool
  | .old i, .run s => Rows.enabled i s &&
      !(special i && Rows.test i.lane (Rows.slot s i.lane) 1)
  | i,s => enabled i s

theorem literal (j : Nat) (w : Word) :
    (Rows.test j w 2 && !(Rows.test j w 1)) = (w.head? == some true) := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem narrowedCase (i : Rows.Row) (s : Rows.State) (h : special i=true) :
    narrowed (.old i) (.run s) =
      (decide (i.pc=s.pc) && decide (i.probe=0) &&
        ((Rows.slot s i.lane).head? == some true)) := by
  have s2 : i.rank=2 ∧ i.lane≠1 ∧ i.lane≠4 := of_decide_eq_true h
  have a := s2.1
  rw [narrowed,h,Bool.true_and,Rows.enabled,a,Bool.and_assoc,literal]

def previous : Option Line → Rows.Row → Bool
  | some (.old u),i => decide (u.pc=i.pc ∧ u.lane=i.lane ∧ u.probe=0 ∧ u.rank=1)
  | _,_ => false
def link (a : Option Line) : Line → Bool
  | .old i => if special i then previous a i else true
  | _ => true
def chain (a : Option Line) : List Line → Bool
  | [] => true
  | i::t => link a i && chain (some i) t
def clear (s : Config) (a : Option Line) := ∀ j, a=some j → enabled j s=false

theorem shield {u : Option Line} {i : Rows.Row} {s : Rows.State}
    (b : previous u i=true) (a : clear (.run s) u) (e : Rows.enabled i s=true) :
    Rows.test i.lane (Rows.slot s i.lane) 1=false := by
  cases u with
  | none => contradiction
  | some j =>
    cases j with
    | separate | take => contradiction
    | old z =>
      have q : z.pc=i.pc ∧ z.lane=i.lane ∧ z.probe=0 ∧ z.rank=1 :=
        of_decide_eq_true b
      have g : Rows.enabled z s=false := a _ rfl
      obtain ⟨p,l,r,t⟩ := q
      rw [Rows.enabled,p,l,r,t,(Rows.guard e).1] at g
      simpa using g

theorem same {u i s} (h : link u i=true) (b : clear s u) :
    narrowed i s=enabled i s := by
  cases i with
  | separate | take => rfl
  | old z =>
    cases s with
    | load => rfl
    | run x =>
      rw [narrowed,enabled]
      cases a : Rows.enabled z x with
      | false => rfl
      | true =>
        cases g : special z with
        | false => rfl
        | true =>
          rw [link,g,ite_eq_left rfl] at h
          rw [shield h b a]; rfl

def firstOf (test : Line → Config → Bool) (s : Config) : List Line → Option Line
  | [] => none
  | i::t => if test i s then some i else firstOf test s t

theorem selected {u t s} (h : chain u t=true) (b : clear s u) :
    firstOf narrowed s t=firstOf enabled s t := by
  induction t generalizing u with
  | nil => rfl
  | cons i t ih =>
    rw [chain,Bool.and_eq_true_iff] at h
    obtain ⟨x,y⟩ := h
    rw [firstOf,firstOf,same x b]
    cases a : enabled i s with
    | true => rfl
    | false =>
      apply ih y
      intro j hj
      exact (Option.some.inj hj) ▸ a

theorem order : chain none rows=true := by decide
theorem priority (s : Config) : firstOf narrowed s rows=firstOf enabled s rows :=
  selected order (fun _ h => by contradiction)

theorem bindFirst (s : Config) (t : List Line) :
    (firstOf enabled s t).bind (fun i => select i s)=stepOn s t := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [firstOf,stepOn]
    cases enabled i s
    · exact ih
    · rfl
theorem execute (s : Config) :
    (firstOf narrowed s rows).bind (fun i => select i s)=step s := by
  rw [priority,bindFirst]; rfl

def zeroY : Config := .run ⟨.restore,[false],[],[],[],[],[]⟩
def at52 : Line := (rows[5]?).getD .separate
theorem counter :
    at52.tag=52 ∧ enabled at52 zeroY=true ∧ narrowed at52 zeroY=false ∧
    (firstOf enabled zeroY rows).map Line.tag=some 51 := by decide

#print axioms Fixed50.Priority.literal
#print axioms Fixed50.Priority.narrowedCase
#print axioms Fixed50.Priority.shield
#print axioms Fixed50.Priority.same
#print axioms Fixed50.Priority.selected
#print axioms Fixed50.Priority.order
#print axioms Fixed50.Priority.priority
#print axioms Fixed50.Priority.bindFirst
#print axioms Fixed50.Priority.execute
#print axioms Fixed50.Priority.counter
end Fixed50.Priority
