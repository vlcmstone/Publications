import F50HorizonBlock

/- At this point arbitrary choices of i,j in R.wide would be unsound.
   Extract a real return of the first operator from the given orbit. -/
namespace Fixed50.Horizon
open Bare hiding D
open Bare.Tree Relay LeftmostH
open Fixed50.Returns (D P R ne two pair call inclusion second separate blocked_pair)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d t x y p q u v i j : Tree} {n : Nat}

def Arrive (t i j : Tree) := ∃ n, orbit t n=some (pair i j)
def Strong (a : Tree) := D a ∧ ∀ {i j}, Arrive a i j → j ≠ S ∨ Lg i

theorem pairEq (e : Arrive (pair a b) i j) : a=i ∧ b=j := by
  obtain ⟨n,k⟩ := e
  have stop (m : Nat) : orbit (pair a b) (m+1)=none := by
    induction m with
    | zero => rfl
    | succ _ ih => rw [orbit,ih];rfl
  cases n with
  | zero =>
    change some (app (app S a) b)=some (app (app S i) j) at k
    cases k;exact ⟨rfl,rfl⟩
  | succ n => rw [stop] at k;contradiction

/-- Counterexample to the old assertion involving P i alone. -/
theorem falseStar : P (app S double) ∧ Arrive (app (app S double) S) double S ∧
    ¬(S ≠ S ∨ P double) ∧ Strong (app (app S double) S) := by
  have d : D double := by simp [D,double,tiny,ar]
  refine ⟨⟨_,d,rfl⟩,⟨0,rfl⟩,?_,by simp [D,ar],?_⟩
  · rintro (h|⟨_,_,e⟩)
    · exact h rfl
    · cases e
  · intro i j e
    have r : Arrive (pair double S) i j := e
    rw [← (pairEq r).1]
    exact .inr (.inl d)

theorem split (w : D a) (e : Arrive (app a x) p q) :
    ∃ i j, Arrive a i j ∧ R i j x p q := by
  obtain ⟨n,g⟩ := e
  obtain ⟨r,_,i,j,_,d,h⟩ := separate w g
  exact ⟨_,_,⟨r,d⟩,inclusion h⟩

theorem lastLeaf (w : D a) (e : Arrive a i S) : a=pair i S := by
  cases a with
  | S => simp [D,ar] at w
  | app a y =>
    cases a with
    | S => simp [D,ar] at w
    | app f x =>
      cases f with
      | S =>
        obtain ⟨rfl,rfl⟩ := pairEq e
        rfl
      | app =>
        obtain ⟨_,_,_,r⟩ := split (by simp [D,ar]) e
        exact (second r rfl).elim

theorem E.strong (w : E a) : Strong a := by
  refine ⟨w.wide,fun {i j} e => .inl ?_⟩
  intro k
  subst j
  have t := lastLeaf w.wide e
  obtain ⟨_,_,_,f,z⟩ := w
  exact f (app.inj (z.symm.trans t)).2

theorem lastS (w : Lg b) : Strong (app b S) := by
  refine ⟨two (present w) S,?_⟩
  intro i j e
  rcases w with d|⟨d,k,rfl⟩
  · obtain ⟨_,_,_,g⟩ := split d e
    exact .inl (second g)
  · have c : Arrive (pair d S) i j := e
    rw [← (pairEq c).1]
    exact .inr (.inl k)

theorem real (w : D a) (e : Arrive (call a b x) p q) :
    ∃ i j u v, Arrive a i j ∧ R i j x u v ∧ R u v (app b x) p q := by
  obtain ⟨n,k⟩ := e
  cases n with
  | zero =>
    change some (app (app (app S a) b) x)=some (app (app S p) q) at k
    cases k
  | succ n =>
    have step : H (call a b x)=some (app (app a x) (app b x)) := rfl
    rw [Free.shift step] at k
    obtain ⟨u,v,g,h⟩ := split (two (ne w) x) (x:=app b x) (p:=p) (q:=q) ⟨n,k⟩
    obtain ⟨i,j,f,t⟩ := split w g
    exact ⟨i,j,u,v,f,t,h⟩

theorem alternatives (w : D a) (b0 : b ≠ S) (e : Arrive (call a b x) p q) :
    (x=S ∧ p=app b S ∧ E q ∧ (a ≠ double → Heavy q)) ∨
    (E p ∧ Heavy q ∧ (Strong a → Heavy p)) := by
  obtain ⟨i,j,u,v,r,g,h⟩ := real w e
  by_cases k : u=S
  · subst u
    have same : i=S := by
      by_cases it : i=S
      · exact it
      exact (nonempty g (.inl it) rfl).elim
    subst i
    obtain ⟨sx,eq⟩ := single g
    subst x
    obtain ⟨rfl,rfl⟩ := single h
    refine .inl ⟨rfl,rfl,⟨_,_,second g,by simp,rfl⟩,fun t => ?_⟩
    have j0 : j ≠ S := by
      intro m
      subst j
      exact t (lastLeaf w r)
    exact ⟨v,_,by rw [eq]; exact two j0 S,by simp,rfl⟩
  · obtain ⟨s,t,z⟩ := bothWide g h b0 k
    exact .inr ⟨s,t,fun m => z (m.2 r)⟩

def Shut (a : Tree) := D a ∧ ∀ {i j}, Arrive a i j → i ≠ S ∧ j ≠ S

theorem Heavy.shut (w : Heavy a) : Shut a := by
  refine ⟨w.small.wide,?_⟩
  obtain ⟨u,v,d,h,rfl⟩ := w
  intro i j e
  obtain ⟨_,_,_,k⟩ := split d e
  exact ⟨nonempty k (.inr h),second k⟩

theorem Shut.extend (w : Shut a) (x : Tree) : Shut (app a x) := by
  refine ⟨two (ne w.1) _,?_⟩
  intro i j e
  obtain ⟨_,_,k,g⟩ := split w.1 e
  exact ⟨nonempty g (.inl (w.2 k).1),second g⟩

theorem blocked (w : Shut a) (g : b ≠ S) (e : Arrive (call a b x) p q) : False := by
  obtain ⟨i,j,u,v,k,r,s⟩ := real w.1 e
  obtain ⟨h,f⟩ := w.2 k
  apply blocked_pair s (second r)
  rcases (firstLarge r h f).1 with l|l
  · exact .inl ⟨l,two g x⟩
  · exact .inr ⟨l,by simp⟩

#print axioms Fixed50.Horizon.pairEq
#print axioms Fixed50.Horizon.falseStar
#print axioms Fixed50.Horizon.split
#print axioms Fixed50.Horizon.lastLeaf
#print axioms Fixed50.Horizon.E.strong
#print axioms Fixed50.Horizon.lastS
#print axioms Fixed50.Horizon.real
#print axioms Fixed50.Horizon.alternatives
#print axioms Fixed50.Horizon.Heavy.shut
#print axioms Fixed50.Horizon.Shut.extend
#print axioms Fixed50.Horizon.blocked
end Fixed50.Horizon
