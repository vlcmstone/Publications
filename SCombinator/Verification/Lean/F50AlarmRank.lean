import RelayCapacity

/- A rank for distinguishing the raw states using only validation.
   At every positive rank there is a letter decreasing it by one.
   A decreasing edge can be inverted given its target and letter. -/
namespace Fixed50.AlarmRank
open Relay.Product (small unit)
open Relay.Capacity (State inside sizes)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Base := State 106
def start : Base := ⟨1,by decide⟩
def target (q : Nat) (b : Bool) := unit small q b / 4
def code (q : Nat) (b : Bool) := unit small q b % 4
def go (q : Base) (b : Bool) : Base :=
  ⟨target q.val b,inside sizes.1 q.property.1 q.property.2 b⟩

def gone (q : Nat) := if q≥31 then 16 else q/2
def rank (q : Nat) :=
  if q≤32 then 56-gone q
  else if q≤63 then 40-gone (q-31)
  else if q≤94 then 24-gone (q-62)
  else match q with
    | 95 => 7
    | 96 => 6
    | 97 => 5
    | 98 => 4
    | 99 => 3
    | 100 => 2
    | 101 => 4
    | 102 => 1
    | 103 => 3
    | 104 => 0
    | 105 => 2
    | _ => 1

def parent (t : Nat) (b : Bool) :=
  if t≤3 then 1
  else if t=30 ∨ t=61 ∨ t=92 then if b then t-2 else t-1
  else if t=31 ∨ t=62 ∨ t=93 then t-1
  else if t=33 ∨ t=64 ∨ t=95 then if b then t-2 else t-1
  else if t=104 then if b then 102 else 106
  else if (96≤t ∧ t≤100) ∨ t=106 then t-1
  else t-2

def edge (q : Nat) (b : Bool) : Bool :=
  let t := target q b
  let c := code q b
  decide (rank q ≤ rank t+1 ∧
    (rank q=0 → rank t=0) ∧
    (c=3 ↔ rank q≠0 ∧ rank t=0) ∧
    (rank t+1=rank q → parent t b=q) ∧
    (95≤q → 95≤t ∧ (c=0 ∨ c=3)))

def closer (q : Nat) (b : Bool) := decide (rank (target q b)+1=rank q)
def forward (q : Nat) (b : Bool) :=
  let t := target q b
  decide (t=1 ∨ (q<t ∧ t<95))
def enter (q r : Nat) (b : Bool) :=
  decide (0<r ∧ r<q ∧ target r b=q ∧ (code r b=0 ∨ code r b=3))

def ok (q : Nat) :=
  decide ((rank q=0 ↔ q=104) ∧ edge q false=true ∧ edge q true=true ∧
    (rank q≠0 → closer q false=true ∨ closer q true=true) ∧
    (1<q → q<95 → forward q false=true ∨ forward q true=true) ∧
    (1<q → enter q (q-1) false=true ∨ enter q (q-1) true=true ∨
      enter q (q-2) false=true ∨ enter q (q-2) true=true))

theorem certificate : ((List.range 106).map Nat.succ).all ok=true := by rfl'

theorem certified (q : Base) : ok q.val=true := by
  obtain ⟨l,r⟩ := q.property
  exact List.all_eq_true.mp certificate _ (List.mem_map.mpr
    ⟨q.val-1,List.mem_range.mpr (by omega),by omega⟩)

theorem last (q : Base) : rank q.val=0 ↔ q.val=104 := by
  have a := certified q
  unfold ok at a
  exact (of_decide_eq_true a).1

theorem facts (q : Base) (b : Bool) :
    rank q.val ≤ rank (go q b).val+1 ∧
    (rank q.val=0 → rank (go q b).val=0) ∧
    (code q.val b=3 ↔ rank q.val≠0 ∧ rank (go q b).val=0) ∧
    (rank (go q b).val+1=rank q.val → parent (go q b).val b=q.val) ∧
    (95≤q.val → 95≤(go q b).val ∧ (code q.val b=0 ∨ code q.val b=3)) := by
  have a := certified q
  unfold ok at a
  have h : edge q.val b=true := by
    cases b
    · exact (of_decide_eq_true a).2.1
    · exact (of_decide_eq_true a).2.2.1
  unfold edge at h
  dsimp only at h
  exact of_decide_eq_true h

theorem drop (q : Base) (e : rank q.val≠0) :
    ∃ b, rank (go q b).val+1=rank q.val := by
  have a := certified q
  unfold ok at a
  rcases (of_decide_eq_true a).2.2.2.1 e with g|g
  · exact ⟨false,of_decide_eq_true g⟩
  · exact ⟨true,of_decide_eq_true g⟩

theorem returnTo (q : Base) (h : 1<q.val) (e : q.val<95) :
    ∃ b, (go q b).val=1 ∨ (q.val<(go q b).val ∧ (go q b).val<95) := by
  have a := certified q
  unfold ok at a
  rcases (of_decide_eq_true a).2.2.2.2.1 h e with g|g
  · exact ⟨false,of_decide_eq_true g⟩
  · exact ⟨true,of_decide_eq_true g⟩

theorem previous (q : Base) (h : 1<q.val) :
    ∃ r : Base, ∃ b, r.val<q.val ∧ go r b=q ∧ (code r.val b=0 ∨ code r.val b=3) := by
  have a := certified q
  unfold ok at a
  have get {i : Nat} {b : Bool} (k : enter q.val i b=true) :
      ∃ r : Base, ∃ b, r.val<q.val ∧ go r b=q ∧ (code r.val b=0 ∨ code r.val b=3) := by
    unfold enter at k
    obtain ⟨l,u,g,t⟩ := of_decide_eq_true k
    have d := q.property.2
    exact ⟨⟨i,l,by omega⟩,b,u,Subtype.ext g,t⟩
  rcases (of_decide_eq_true a).2.2.2.2.2 h with g|g|g|g <;> exact get g

#print axioms Fixed50.AlarmRank.certificate
#print axioms Fixed50.AlarmRank.certified
#print axioms Fixed50.AlarmRank.last
#print axioms Fixed50.AlarmRank.facts
#print axioms Fixed50.AlarmRank.drop
#print axioms Fixed50.AlarmRank.returnTo
#print axioms Fixed50.AlarmRank.previous
end Fixed50.AlarmRank
