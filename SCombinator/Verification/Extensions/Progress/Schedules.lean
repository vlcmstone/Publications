import Robust
namespace Schedules
variable {X L : Type} {S : X → X → Prop}
structure Piece (S : X → X → Prop) where
  len : Nat
  pos : 0 < len
  run : Nat → X
  ok : ∀ i, i < len → S (run i) (run (i+1))

def clock (a : Nat → Piece S) : Nat → Nat
 | 0 => 0
 | i+1 => clock a i + (a i).len

theorem rising (a : Nat → Piece S) {i j : Nat} (h : i < j) : clock a i < clock a j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rw [clock]
    have := (a k).pos
    by_cases e : i = k
    · subst i; omega
    · have := ih (by omega); omega

theorem join (a : Nat → Piece S)
    (link : ∀ i, (a i).run (a i).len = (a (i+1)).run 0) :
    ∃ g : Nat → X, (∀ t, S (g t) (g (t+1))) ∧ ∀ i, g (clock a i) = (a i).run 0 := by
  let InSeg := fun t i => clock a i ≤ t ∧ t < clock a (i+1)
  have pick : ∀ t, ∃ i, InSeg t i := by
    intro t
    induction t with
    | zero => exact ⟨0,Nat.le_refl _,rising a (Nat.lt_succ_self 0)⟩
    | succ t ih =>
      obtain ⟨i,u,v⟩ := ih
      by_cases e : t+1 < clock a (i+1)
      · exact ⟨i,by omega,e⟩
      · exact ⟨i+1,by omega,by have h : clock a (i+1) < clock a (i+1+1) := rising a (Nat.lt_succ_self (i+1)); omega⟩
  let idx t := Classical.choose (pick t)
  let g t := (a (idx t)).run (t - clock a (idx t))
  have eval : ∀ t i, InSeg t i → g t = (a i).run (t-clock a i) := by
    intro t i p
    have d : InSeg t (idx t) := Classical.choose_spec (pick t)
    unfold InSeg at d p
    have eq : idx t = i := by
      by_cases u : idx t < i
      · have := rising a u
        have h : idx t + 1 = i ∨ idx t + 1 < i := by omega
        rcases h with e|e
        · rw [e] at d; omega
        · have := rising a e; omega
      by_cases v : i < idx t
      · have h : i+1 = idx t ∨ i+1 < idx t := by omega
        rcases h with e|e
        · rw [e] at p; omega
        · have := rising a e; omega
      omega
    unfold g
    rw [eq]
  have atStart : ∀ i, g (clock a i) = (a i).run 0 := by
    intro i
    rw [eval _ i ⟨Nat.le_refl _,rising a (Nat.lt_succ_self i)⟩, Nat.sub_self]
  refine ⟨g,?_,atStart⟩
  intro t
  obtain ⟨i,p⟩ := pick t
  rw [eval _ i p]
  unfold InSeg at p
  have bound := p.2
  rw [clock] at bound
  have step := (a i).ok (t-clock a i) (by omega)
  by_cases e : t+1 < clock a (i+1)
  · rw [eval _ i ⟨by omega,e⟩, show t+1-clock a i = t-clock a i+1 by omega]
    exact step
  · have eq : t+1 = clock a (i+1) := by omega
    rw [eq,atStart,← link,show (a i).len = t-clock a i+1 by rw [clock] at eq; omega]
    exact step

theorem realize (x : X) (V W : X → L) (I : Nat → L)
    (next : ∀ i y, (i = 0 ∧ y = x) ∨ (∃ j, i=j+1 ∧ V y=I j ∧ W y=I j) →
      ∃ a : Piece S, a.run 0=y ∧ V (a.run a.len)=I i ∧ W (a.run a.len)=I i) :
    ∃ (g : Nat → X) (n : Nat → Nat), g 0=x ∧ (∀ t, S (g t) (g (t+1))) ∧
      (∀ i j, i < j → n i < n j) ∧ ∀ i, V (g (n i))=I i ∧ W (g (n i))=I i := by
  let P i := {a : Piece S // V (a.run a.len)=I i ∧ W (a.run a.len)=I i}
  have start : ∃ a : P 0, a.val.run 0=x := by
    obtain ⟨a,p,q⟩ := next 0 x (.inl ⟨rfl,rfl⟩)
    exact ⟨⟨a,q⟩,p⟩
  have more : ∀ i (a : P i), ∃ b : P (i+1), b.val.run 0=a.val.run a.val.len := by
    intro i a
    obtain ⟨b,p,q⟩ := next (i+1) _ (.inr ⟨i,rfl,a.property⟩)
    exact ⟨⟨b,q⟩,p⟩
  let p : ∀ i, P i := Nat.rec (motive:=P) (Classical.choose start)
    (fun i a => Classical.choose (more i a))
  let a i := (p i).val
  have link : ∀ i, (a i).run (a i).len = (a (i+1)).run 0 :=
    fun i => (Classical.choose_spec (more i (p i))).symm
  obtain ⟨g,h,b⟩ := join a link
  refine ⟨g,fun i => clock a (i+1),?_,h,fun _ _ d => rising a (Nat.succ_lt_succ d),?_⟩
  · exact (b 0).trans (Classical.choose_spec start)
  · intro i
    rw [b,←link]
    exact (p i).property
#print axioms realize
end Schedules
