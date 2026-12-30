import F50FastPhase

/- Below state 95 a continuation recovers all thirty phases. From 95
   onwards neither input can ever cause a data payment. -/
namespace Fixed50.FastPhase
open Fixed50.AlarmRank (Base go code)
open Fixed50.AlarmMealy (Machine Bits run finish Same Reached)
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

theorem reachPhase (i : Phase) : Reached product first (AlarmRank.start,i) := by
  obtain ⟨i,h⟩ := i
  induction i with
  | zero => exact ⟨[],rfl⟩
  | succ i ih =>
    let j : Phase := ⟨i,by omega⟩
    have e : turn j=⟨i+1,h⟩ := by
      unfold turn
      rw [dite_eq_left (show j.val<29 by exact (by omega : i<29))]
    exact AlarmMealy.join (ih j.isLt) ⟨loop,(paid j).1.trans (congrArg (Prod.mk AlarmRank.start) e)⟩

theorem allStates (x : Space) : Reached product first x := by
  obtain ⟨q,i⟩ := x
  refine AlarmMealy.join (reachPhase i)
    (AlarmMealy.access product (fun r => (r,i)) ?_ q)
  intro r b k
  change (go r b,move i (code r.val b))=(go r b,i)
  rw [move,ite_eq_left k]

theorem startPhase {i j : Phase} (h : Same product (AlarmRank.start,i) (AlarmRank.start,j)) : i=j := by
  suffices d : ∀ n, ∀ u v : Phase, Same product (AlarmRank.start,u) (AlarmRank.start,v) →
      29-u.val=n → u=v from d _ _ _ h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v e a
    have g := e loop
    rw [(paid u).2,(paid v).2] at g
    by_cases b : u.val=29
    · by_cases c : v.val=29
      · exact Fin.ext (by omega)
      · simp [showAt,b,c] at g
    have p := AlarmMealy.advance e loop
    rw [(paid u).1,(paid v).1] at p
    have t : 29-(turn u).val < n := by
      rw [turn,dite_eq_left (show u.val<29 by omega)]
      simp only
      omega
    exact recover _ _ 1 g (ih _ t _ _ p rfl)

theorem beforeExit (q : Base) (l : q.val<95) {i j : Phase}
    (h : Same product (q,i) (q,j)) : i=j := by
  suffices d : ∀ n, ∀ r : Base, ∀ u v : Phase, r.val<95 →
      Same product (r,u) (r,v) → 95-r.val=n → u=v from d _ _ _ _ l h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r u v f e a
    have k := r.property.1
    by_cases b : r.val=1
    · have w : r=AlarmRank.start := Subtype.ext b
      rw [w] at e
      exact startPhase e
    obtain ⟨b,t⟩ := AlarmRank.returnTo r (by omega) f
    obtain ⟨z,g⟩ := AlarmMealy.letter e b
    change Same product (go r b,move u (code r.val b)) (go r b,move v (code r.val b)) at g
    apply recover u v (code r.val b) z
    rcases t with t|⟨t,t'⟩
    · have w : go r b=AlarmRank.start := Subtype.ext t
      rw [w] at g
      exact startPhase g
    · exact ih (95-(go r b).val) (by omega) _ _ _ t' g rfl

theorem afterExit (q : Base) (l : 95≤q.val) (i j : Phase) :
    Same product (q,i) (q,j) := by
  intro w
  induction w generalizing q i j with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨a,d⟩ := (AlarmRank.facts q b).2.2.2.2 l
    have s : showAt i (code q.val b) = showAt j (code q.val b) := by
      rcases d with d|d <;> simp [showAt,d]
    rw [run,run]
    exact congrArg₂ List.append s (ih (q:=go q b) (i:=move i (code q.val b))
      (j:=move j (code q.val b)) a)

def Equivalent (x y : Space) :=
  x.1=y.1 ∧ (95≤x.1.val ∨ x.2=y.2)
theorem classify (x y : Space) : Same product x y ↔ Equivalent x y := by
  obtain ⟨q,i⟩ := x
  obtain ⟨r,j⟩ := y
  change Same product (q,i) (r,j) ↔ q=r ∧ (95≤q.val ∨ i=j)
  constructor
  · intro h
    have e : q=r := projects h
    subst r
    by_cases l : q.val<95
    · exact ⟨rfl,.inr (beforeExit q l h)⟩
    · exact ⟨rfl,.inl (by omega)⟩
  · rintro ⟨rfl,h|rfl⟩
    · exact afterExit q h i j
    · exact fun _ => rfl

end

#print axioms Fixed50.FastPhase.reachPhase
#print axioms Fixed50.FastPhase.allStates
#print axioms Fixed50.FastPhase.startPhase
#print axioms Fixed50.FastPhase.beforeExit
#print axioms Fixed50.FastPhase.afterExit
#print axioms Fixed50.FastPhase.classify
end Fixed50.FastPhase
