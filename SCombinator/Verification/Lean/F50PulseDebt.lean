import F50PulseBank

/- States 0,1,2 count the short probes. 3 is silent forever.
   At the seventeenth bit of the third short probe, enter 52.
   The 49 subsequent letters count down to 3, including validation. -/
namespace Fixed50.PulseDebt
open Relay.Language (cues count)
open Fixed50.PulseBank (marks)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def tick (c h : Nat) : Nat × Nat :=
  if c=3 then (3,0)
  else if 3<c then (c-1,if c=4 then 3 else 0)
  else if h=2 then (if c=2 then 52 else c+1,0)
  else if h=3 then (0,c)
  else (c,0)
def scan : Nat → List Nat → List Nat
  | _, [] => []
  | c, h::w => (tick c h).2 :: scan (tick c h).1 w
def finish : Nat → List Nat → Nat
  | c, [] => c
  | c, h::w => finish (tick c h).1 w

theorem finite {c : Nat} (e : c≤52) (h : Nat) : (tick c h).1 ≤ 52 := by
  by_cases a : c=3
  · simp [tick,a]
  by_cases b : 3<c
  · simp [tick,a,b] <;> omega
  by_cases z : h=2
  · by_cases d : c=2 <;> simp [tick,a,b,z,d] <;> omega
  by_cases d : h=3 <;> simp [tick,a,b,z,d,e]
theorem cat (c : Nat) (v w : List Nat) :
    scan c (v++w)=scan c v ++ scan (finish c v) w := by
  induction v generalizing c with
  | nil => rfl
  | cons h v ih => simp only [List.cons_append,scan,finish,ih]
theorem silent (w : List Nat) : scan 3 w = w.map (fun _ => 0) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [scan,tick,ih]
theorem prefixRead (c : Nat) (w : List Nat) (i : Nat) :
    scan c (w.take i) = (scan c w).take i := by
  induction w generalizing c i with
  | nil => simp [scan]
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (List.cons (tick c a).2) (ih _ _)

variable {c h i : Nat} {w v : List Bool}
def Good (c h i : Nat) (v : List Bool) :=
  finish c (marks h i v)=count c h ∧ scan c (marks h i v)=cues c h i v

theorem zero (e : c<3) (i : Nat) (v : List Bool) : Good c 0 i v := by
  have t : tick c 0=(c,0) := by
    simp [tick,show c≠3 by omega,show ¬3<c by omega]
  induction v generalizing i with
  | nil => simp [Good,finish,marks,count,scan,cues]
  | cons b v ih =>
    obtain ⟨a,d⟩ := ih (i+1)
    simp [Good,marks,finish,scan,t,cues,a,d]

theorem same (c h i : Nat) (e : v.length=w.length) :
    marks h i v=marks h i w ∧ cues c h i v=cues c h i w := by
  induction v generalizing w i with
  | nil =>
    have u : w=[] := List.length_eq_zero_iff.mp e.symm
    rw [u]; exact ⟨rfl,rfl⟩
  | cons b v ih =>
    cases w with
    | nil => simp at e
    | cons d w =>
      have u : v.length=w.length := Nat.succ.inj e
      obtain ⟨a,g⟩ := ih (i:=i+1) u
      have z : v=[] ↔ w=[] := by rw [← List.length_eq_zero_iff,u,List.length_eq_zero_iff]
      simp only [marks,cues,a,g,z,and_self] <;> exact rfl

def probe (c h n : Nat) : Bool :=
  let v := List.replicate n false
  decide (finish c (marks h 0 v)=count c h ∧ scan c (marks h 0 v)=cues c h 0 v)

theorem shorts : [0,1,2].all (fun c => probe c 2 66)=true := by rfl'
theorem longs : [0,1,2].all (fun c => probe c 3 70)=true := by rfl'

theorem reshape {n : Nat} (e : c<3) (l : v.length=n)
    (a : [0,1,2].all (fun j => probe j h n)=true) : Good c h 0 v := by
  have b : c ∈ [0,1,2] := by simp <;> omega
  have q : probe c h n=true := List.all_eq_true.mp a c b
  unfold probe at q
  dsimp only at q
  obtain ⟨f,g⟩ := of_decide_eq_true q
  obtain ⟨p,t⟩ := same c h 0 (v:=v) (w:=List.replicate n false) (by rw [l,List.length_replicate])
  unfold Good
  rw [p,t]
  exact ⟨f,g⟩

theorem edge (e : c<3) (a : h=0 ∨ (h=2 ∧ v.length=66) ∨ (h=3 ∧ v.length=70)) :
    Good c h 0 v ∧ count c h ≤ 3 := by
  rcases a with rfl|⟨rfl,l⟩|⟨rfl,l⟩
  · exact ⟨zero e _ _,by simp [count] <;> omega⟩
  · exact ⟨reshape e l shorts,by simp [count] <;> omega⟩
  · exact ⟨reshape e l longs,by simp [count]⟩

#print axioms Fixed50.PulseDebt.finite
#print axioms Fixed50.PulseDebt.cat
#print axioms Fixed50.PulseDebt.silent
#print axioms Fixed50.PulseDebt.prefixRead
#print axioms Fixed50.PulseDebt.zero
#print axioms Fixed50.PulseDebt.same
#print axioms Fixed50.PulseDebt.shorts
#print axioms Fixed50.PulseDebt.longs
#print axioms Fixed50.PulseDebt.reshape
#print axioms Fixed50.PulseDebt.edge
end Fixed50.PulseDebt
