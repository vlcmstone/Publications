import F50Online

/- Only actual H steps generate letters. This relation makes no use of
   a default tree at a missing time. It covers finite H orbits as well. -/
namespace Fixed50.Measured
open Bare Relay
open Growth (leaves)
open Fixed50.Observable (run initial finish)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Record : Tree → Word → Tree → Prop where
  | nil (a : Tree) : Record a [] a
  | step {a u v : Tree} {b : Word} : H a=some u → Record u b v →
      Record a (decide ((leaves u - leaves a) % 2 = 1) :: b) v

def Sees (a : Tree) (y : Word) :=
  ∃ b t, Record a b t ∧ run initial b=Character.output y

variable {a t : Tree} {b y z : Word}

theorem exactRecord (h : Record a b t) :
    orbit a b.length=some t ∧ Witness.sample a b.length=b := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | step e _ ih =>
    rw [List.length_cons,Free.shift e,Witness.sample,e]
    exact ⟨ih.1,congrArg (List.cons _) ih.2⟩

theorem upto (a : Tree) (n : Nat) :
    ∃ t, Record a (Witness.sample a n) t := by
  induction n generalizing a with
  | zero => exact ⟨a,.nil _⟩
  | succ n ih =>
    rw [Witness.sample]
    cases e : H a with
    | none => exact ⟨a,.nil _⟩
    | some u =>
      obtain ⟨t,h⟩ := ih u
      exact ⟨t,.step e h⟩

theorem observes (a : Tree) (y : Word) :
    Sees a y ↔ ∃ n, Stream.read a n=Character.output y := by
  constructor
  · rintro ⟨b,t,h,d⟩
    refine ⟨b.length,?_⟩
    change Main.transduce (Witness.sample a b.length)=_
    rw [(exactRecord h).2,← Observable.online]
    exact d
  · rintro ⟨n,d⟩
    obtain ⟨t,h⟩ := upto a n
    exact ⟨_,t,h,(Observable.online _).trans d⟩

theorem outCons (c : Bool) (w : Word) :
    Character.output (c::w)=Schedule.digit c :: Character.output w := rfl

theorem prefixCode {r : List Nat} (h : Character.output y ++ r=Character.output z) :
    y=z := by
  induction y generalizing z with
  | nil =>
    cases z with
    | nil => rfl
    | cons c z => cases c <;> simp [Character.output,Schedule.digit] at h
  | cons b y ih =>
    cases z with
    | nil => cases b <;> simp [Character.output,Schedule.digit] at h
    | cons c z =>
      rw [outCons,outCons,List.cons_append] at h
      obtain ⟨e,q⟩ := List.cons.inj h
      have g : b=c := by cases b <;> cases c <;> simp [Schedule.digit] at e ⊢
      rw [g,ih q]

theorem ordered {i j : Nat} (le : i ≤ j) (s : Stream.read a i=Character.output y)
    (u : Stream.read a j=Character.output z) : y=z := by
  have p := List.take_prefix i (Witness.sample a j)
  rw [Witness.cut,Nat.min_eq_right le] at p
  obtain ⟨r,e⟩ := p
  have g : run initial (Witness.sample a i)=Character.output y :=
    (Observable.online _).trans s
  have d : run initial (Witness.sample a j)=Character.output z :=
    (Observable.online _).trans u
  rw [← e,Observable.append,g] at d
  exact prefixCode d

theorem unique (p : Sees a y) (q : Sees a z) : y=z := by
  obtain ⟨i,s⟩ := (observes _ _).mp p
  obtain ⟨j,u⟩ := (observes _ _).mp q
  rcases Nat.le_total i j with h|h
  · exact ordered h s u
  · exact (ordered h u s).symm

end

#print axioms Fixed50.Measured.exactRecord
#print axioms Fixed50.Measured.upto
#print axioms Fixed50.Measured.observes
#print axioms Fixed50.Measured.prefixCode
#print axioms Fixed50.Measured.ordered
#print axioms Fixed50.Measured.unique
end Fixed50.Measured
