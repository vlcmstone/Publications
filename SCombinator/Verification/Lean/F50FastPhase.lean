import F50AlarmMealy
import F50Online

/- The original phases 30 through 38 have exactly the futures of
   phases 17 through 25, respectively, on arbitrary raw signals. -/
namespace Fixed50.FastPhase
open Fixed50.AlarmRank (Base go code)
open Fixed50.AlarmMealy (Machine Bits run finish)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

abbrev Phase := Fin 30
def compact (q : Fin 39) : Phase :=
  if h : q.val<30 then ⟨q.val,h⟩ else ⟨q.val-13,by omega⟩
def turn (i : Phase) : Phase :=
  if h : i.val<29 then ⟨i.val+1,by omega⟩ else 17
def move (i : Phase) (c : Nat) := if c=0 ∨ c=3 then i else turn i
def showAt (i : Phase) (c : Nat) : List Nat :=
  if c=0 then [] else if c=3 ∨ i.val=29 then [c] else []

theorem quotient : ∀ i : Fin 39,
    compact (Relay.Stream.advance i)=turn (compact i) ∧
    ((compact i).val=29 ↔ i.val=29) := by decide
theorem recover (i j : Phase) (c : Nat)
    (a : showAt i c=showAt j c) (d : move i c=move j c) : i=j := by
  by_cases e : c=0 ∨ c=3
  · simpa only [move,ite_eq_left e] using d
  rw [move,ite_eq_right e,move,ite_eq_right e] at d
  have h : c≠0 := fun f => e (.inl f)
  have k : c≠3 := fun f => e (.inr f)
  unfold turn at d
  by_cases l : i.val=29 <;> by_cases r : j.val=29
  · exact Fin.ext (by omega)
  · simp [showAt,h,k,l,r] at a
  · simp [showAt,h,k,l,r] at a
  · rw [dite_eq_left (by omega : i.val<29),dite_eq_left (by omega : j.val<29)] at d
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val d))

abbrev Space := Base × Phase
def first : Space := (AlarmRank.start,0)
def product : Machine Space :=
  ⟨fun q b => (go q.1 b,move q.2 (code q.1.val b)),
   fun q b => showAt q.2 (code q.1.val b)⟩

def shrink (q : Observable.State) : Space := (q.1,compact q.2)

theorem letter (q : Observable.State) (b : Bool) :
    product.emit (shrink q) b=Observable.emit q b ∧
    product.next (shrink q) b=shrink (Observable.next q b) := by
  obtain ⟨u,v⟩ := quotient q.2
  constructor
  · simp only [product,showAt,shrink,Observable.emit,AlarmRank.code,v]
  · have a (c : Nat) :
        move (compact q.2) c =
          compact (if c=0 ∨ c=3 then q.2 else Relay.Stream.advance q.2) := by
      by_cases d : c=0 ∨ c=3 <;> simp only [move,d,ite_true,ite_false,u]
    exact Prod.ext rfl (a _)

theorem same (q : Observable.State) (w : Bits) :
    run product (shrink q) w=Observable.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w h =>
    rw [run,Observable.run,(letter q b).1,(letter q b).2,h]

theorem projects {x y : Space} (h : AlarmMealy.Same product x y) : x.1=y.1 := by
  refine AlarmMealy.project product Prod.fst (fun _ _ => rfl) ?_ h
  intro q b
  change 3 ∈ showAt q.2 (code q.1.val b) ↔ _
  by_cases d : code q.1.val b=0
  · simp [showAt,d]
  by_cases z : code q.1.val b=3
  · simp [showAt,z]
  by_cases k : q.2.val=29 <;> simp [showAt,d,z,k,Ne.symm z]

def feed : Phase → List Nat → Phase
  | i,[] => i
  | i,c::w => feed (move i c) w
def answer : Phase → List Nat → List Nat
  | _,[] => []
  | i,c::w => showAt i c ++ answer (move i c) w

theorem stages (q : Base) (i : Phase) (w : Bits) :
    finish product (q,i) w=(finish AlarmMealy.table q w,feed i (run AlarmMealy.table q w)) ∧
    run product (q,i) w=answer i (run AlarmMealy.table q w) := by
  induction w generalizing q i with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨a,d⟩ := ih (go q b) (move i (code q.val b))
    exact ⟨a,congrArg (List.append (showAt i (code q.val b))) d⟩

def motif : Bits :=
  [true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true]
def loop : Bits := (motif++[true]) ++ (motif.drop 1 ++ [false])
theorem cycle :
    finish AlarmMealy.table AlarmRank.start loop=AlarmRank.start ∧
    run AlarmMealy.table AlarmRank.start loop=List.replicate 32 0 ++ [1] := by
  constructor
  · apply Subtype.ext; rfl'
  · rfl'

theorem zeros (n : Nat) (i : Phase) :
    feed i (List.replicate n 0 ++ [1])=turn i ∧
    answer i (List.replicate n 0 ++ [1])=showAt i 1 := by
  induction n with
  | zero => exact ⟨rfl,List.append_nil _⟩
  | succ n ih => exact ih

theorem paid (i : Phase) :
    finish product (AlarmRank.start,i) loop=(AlarmRank.start,turn i) ∧
    run product (AlarmRank.start,i) loop=showAt i 1 := by
  obtain ⟨a,g⟩ := stages AlarmRank.start i loop
  rw [cycle.1,cycle.2,(zeros 32 i).1] at a
  rw [cycle.2,(zeros 32 i).2] at g
  exact ⟨a,g⟩
end

#print axioms Fixed50.FastPhase.quotient
#print axioms Fixed50.FastPhase.recover
#print axioms Fixed50.FastPhase.letter
#print axioms Fixed50.FastPhase.same
#print axioms Fixed50.FastPhase.projects
#print axioms Fixed50.FastPhase.stages
#print axioms Fixed50.FastPhase.cycle
#print axioms Fixed50.FastPhase.zeros
#print axioms Fixed50.FastPhase.paid
end Fixed50.FastPhase
