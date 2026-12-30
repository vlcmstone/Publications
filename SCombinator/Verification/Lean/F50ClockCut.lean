import F50LastReader

/- Recover the entering state of the last probe from a walk whose
   final output is a validation. No preassigned start state for the
   probe is included in the hypothesis. -/
namespace Fixed50.LastClock
open Relay
open Relay.Language (Arc cues count Good advance)
open Relay.Envelope (Walk choices)
open Relay.Product (index small smallQ unit Safe)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def check (s : Nat) : Bool :=
  (choices s).all fun a =>
    if a.2.1=2 then decide (s=8 ∧ a.2.2.length=66) else true

theorem checks : ∀ s, check s=true
  | 0 => by rfl'
  | 1 => by rfl'
  | 2 => by rfl'
  | 3 => by rfl'
  | 4 => by rfl'
  | 5 => by rfl'
  | 6 => by rfl'
  | 7 => by rfl'
  | 8 => by rfl'
  | 9 => by rfl'
  | 10 => by rfl'
  | _+11 => by rfl'

theorem shortArc {s : Nat} {a : Arc} (m : a ∈ choices s) (t : a.2.1=2) :
    s=8 ∧ a.2.2.length=66 := by
  have b := checks s
  unfold check at b
  have h := List.all_eq_true.mp b a m
  rw [ite_eq_left t] at h
  exact of_decide_eq_true h

theorem width (c tag i : Nat) (bs : Word) : (cues c tag i bs).length=bs.length := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => rw [cues,List.length_cons,ih,List.length_cons]

theorem widths {s c bs os} (e : Walk s c bs os) : os.length=bs.length := by
  induction e with
  | nil => rfl
  | done => exact List.length_map _
  | step _ _ _ ih => rw [List.length_append,List.length_append,ih,width]

theorem validation {c tag i : Nat} {bs : Word} (h : c≠3) (e : 3 ∈ cues c tag i bs) :
    c=2 ∧ tag=2 := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    rw [cues,List.mem_cons] at e
    rcases e with eq|m
    · split at eq
      · omega
      · split at eq
        · rename_i f
          exact ⟨f.2.1,f.1⟩
        · contradiction
    · exact ih m

def Ends (o : List Nat) := ∃ l, o=l++[3]
theorem endsPart {a b : List Nat} (e : Ends (a++b)) (h : b≠[]) : Ends b := by
  obtain ⟨p,g⟩ := e
  have k := congrArg List.reverse g
  rw [List.reverse_append,List.reverse_append] at k
  cases v : b.reverse with
  | nil => exact (h (by simpa using congrArg List.reverse v)).elim
  | cons j l =>
    rw [v] at k
    have d : j=3 := (List.cons.inj k).1
    subst j
    exact ⟨l.reverse,by simpa using congrArg List.reverse v⟩

theorem advanceAppend (q : Nat) (a b : Word) :
    advance q (a++b)=advance (advance q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons j l ih => exact ih _

theorem cut {s c w u} (p : Walk s c w u) {q : Nat} (h : Good s c q) (e : Ends u) :
    ∃ b r : Word, w=b++r ∧ r.length=66 ∧ Good 8 2 (advance q b) := by
  induction p generalizing q with
  | nil =>
    obtain ⟨l,g⟩ := e
    have t := congrArg List.length g
    simp at t
  | done s bs =>
    obtain ⟨l,g⟩ := e
    have t : 3 ∈ bs.map (fun _ => (0 : Nat)) := by rw [g]; simp
    simp at t
  | @step s c a bs os nc mem tail ih =>
    by_cases v : os=[]
    · have l := widths tail
      rw [v,List.length_nil] at l
      have z := List.length_eq_zero_iff.mp l.symm
      rw [v,List.append_nil] at e
      obtain ⟨o,f⟩ := e
      have j : 3 ∈ cues c a.2.1 0 a.2.2 := by rw [f]; simp
      obtain ⟨rfl,t⟩ := validation nc j
      obtain ⟨rfl,b⟩ := shortArc mem t
      exact ⟨[],a.2.2,by simp [z],b,h⟩
    · rw [Good,ite_eq_right nc] at h
      have d := List.all_eq_true.mp (List.all_eq_true.mp (Envelope.closed s) (q,c) h) a mem
      change decide (advance q a.2.2 ≠ 0 ∧ Good a.1 (count c a.2.1) (advance q a.2.2) ∧
        Product.expected q a.2.2 = cues c a.2.1 0 a.2.2) = true at d
      have t := (of_decide_eq_true d).2.1
      obtain ⟨b,r,j,k,f⟩ := ih t (endsPart e v)
      exact ⟨a.2.2++b,r,by rw [j,List.append_assoc],k,by rw [advanceAppend];exact f⟩

theorem stateAdvance (w : Word) (q : Nat) (s : Safe q) (h : Product.allowed q w) :
    state (index smallQ q) w=index smallQ (advance q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [Product.allowed] at h
    have d := Product.checked q b s
    rw [Product.localCheck,ite_eq_right h.1,decide_eq_true_eq] at d
    obtain ⟨u,i,_⟩ := d
    have f : Product.event q b < 4 := Nat.mod_lt _ (by decide)
    have v : unit small (index smallQ q) b / 4=index smallQ (Product.next q b) := by
      rw [i]
      omega
    rw [state,v,advance]
    exact ih _ ⟨Nat.pos_of_ne_zero h.1,u⟩ h.2

theorem firstPart {q : Nat} {a b : Word} (h : Product.allowed q (a++b)) : Product.allowed q a := by
  induction a generalizing q with
  | nil => exact True.intro
  | cons _ _ ih =>
    rw [List.cons_append,Product.allowed] at h
    exact ⟨h.1,ih h.2⟩

theorem warm {w : Word} {u : List Nat} (e : Walk 0 0 w (u++[3])) :
    ∃ b r : Word, w=b++r ∧ r.length=66 ∧ entrance (state 1 b) := by
  obtain ⟨b,r,g,len,t⟩ := cut e Language.initial ⟨_,rfl⟩
  have a := (Envelope.invariant e Language.initial).1
  rw [g] at a
  have j := stateAdvance b 1 ⟨by decide,by decide⟩ (firstPart a)
  rw [Product.start.1] at j
  exact ⟨b,r,g,len,by rw [j];exact entry t⟩

#print axioms Fixed50.LastClock.checks
#print axioms Fixed50.LastClock.shortArc
#print axioms Fixed50.LastClock.width
#print axioms Fixed50.LastClock.widths
#print axioms Fixed50.LastClock.validation
#print axioms Fixed50.LastClock.endsPart
#print axioms Fixed50.LastClock.advanceAppend
#print axioms Fixed50.LastClock.cut
#print axioms Fixed50.LastClock.stateAdvance
#print axioms Fixed50.LastClock.firstPart
#print axioms Fixed50.LastClock.warm
end Fixed50.LastClock
