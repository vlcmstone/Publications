import F50AlarmSeparate

/- Reading a complete finite input must give the output written so far.
   Outputs on a transition may be arbitrary finite lists. -/
namespace Fixed50.AlarmMealy
open Fixed50.AlarmRank (Base go code start previous)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {α β ι : Type}
abbrev Bits := List Bool

structure Machine (α : Type) where
  next : α → Bool → α
  emit : α → Bool → List Nat

def run (m : Machine α) : α → Bits → List Nat
  | _, [] => []
  | q, b::w => m.emit q b ++ run m (m.next q b) w
def finish (m : Machine α) : α → Bits → α
  | q, [] => q
  | q, b::w => finish m (m.next q b) w

def Same (m : Machine α) (x y : α) := ∀ w, run m x w=run m y w
def Reached (m : Machine α) (x y : α) := ∃ w, finish m x w=y

theorem cat (m : Machine α) (q : α) (u v : Bits) :
    run m q (u++v) = run m q u ++ run m (finish m q u) v ∧
    finish m q (u++v) = finish m (finish m q u) v := by
  induction u generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons b u ih =>
    obtain ⟨a,d⟩ := ih (m.next q b)
    simp only [List.cons_append,run,finish,a,d,List.append_assoc,and_self]

variable {m : Machine α} {x y : α}
theorem advance (e : Same m x y) (u : Bits) :
    Same m (finish m x u) (finish m y u) := by
  intro v
  have g := e (u++v)
  rw [(cat m x u v).1,(cat m y u v).1,e u] at g
  exact List.append_cancel_left g

theorem letter (e : Same m x y) (b : Bool) :
    m.emit x b=m.emit y b ∧ Same m (m.next x b) (m.next y b) := by
  have k := e [b]
  simp only [run,List.append_nil] at k
  exact ⟨k,advance e [b]⟩

theorem join {z : α} (e : Reached m x y) (f : Reached m y z) : Reached m x z := by
  obtain ⟨u,rfl⟩ := e
  obtain ⟨v,rfl⟩ := f
  exact ⟨u++v,(cat m _ u v).2⟩

theorem lower (m : Machine α) (x : α) (r : ι → α)
    (a : ∀ i, Reached m x (r i)) (b : ∀ i j, Same m (r i) (r j) → i=j)
    (p : Machine β) (y : β) (e : ∀ w, run p y w=run m x w) :
    ∃ f : ι → β, ∀ i j, f i=f j → i=j := by
  let w (i : ι) := Classical.choose (a i)
  have d (i : ι) : finish m x (w i)=r i := Classical.choose_spec (a i)
  refine ⟨fun i => finish p y (w i),?_⟩
  intro i j h
  change finish p y (w i)=finish p y (w j) at h
  have future (k : ι) (v : Bits) : run p (finish p y (w k)) v = run m (r k) v := by
    have g := e (w k++v)
    rw [(cat p y _ _).1,(cat m x _ _).1,d k,e (w k)] at g
    exact List.append_cancel_left g
  apply b
  intro v
  rw [← future i,← future j,h]

/-- Every raw state can be reached without a single data payment. -/
theorem access (m : Machine α) (embed : Base → α)
    (step : ∀ (q : Base) b, (code q.val b=0 ∨ code q.val b=3) →
      m.next (embed q) b = embed (go q b)) (q : Base) :
    Reached m (embed start) (embed q) := by
  suffices g : ∀ i, ∀ u : Base, u.val=i → Reached m (embed start) (embed u) from g _ q rfl
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro u e
    by_cases h : 1<u.val
    · obtain ⟨v,b,l,t,k⟩ := previous u h
      exact join (ih v.val (by omega) v rfl) ⟨[b],(step v b k).trans (congrArg embed t)⟩
    · have a := u.property.1
      have z : u=start := Subtype.ext (show u.val=1 by omega)
      exact ⟨[],congrArg embed z.symm⟩

theorem project (m : Machine α) (state : α → Base)
    (step : ∀ a b, state (m.next a b)=go (state a) b)
    (alarm : ∀ a b, 3 ∈ m.emit a b ↔ code (state a).val b=3)
    {x y : α} (e : Same m x y) : state x=state y := by
  let R (s t : Base) := ∃ a b, state a=s ∧ state b=t ∧ Same m a b
  have d : AlarmSeparate.Stable R := by
    rintro u v ⟨a,c,rfl,rfl,g⟩ b
    obtain ⟨f,h⟩ := letter g b
    refine ⟨?_,m.next a b,m.next c b,step a b,step c b,h⟩
    rw [← alarm,← alarm,f]
  exact AlarmSeparate.separate d ⟨x,y,rfl,rfl,e⟩

def table : Machine Base := ⟨go,fun q b => [code q.val b]⟩
def «seal» : Machine Base :=
  ⟨go,fun q b => if code q.val b=3 then [3] else []⟩

theorem identity (q : Base) (w : Bits) :
    run table q w=Relay.Product.read Relay.Product.small q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact congrArg (List.cons (code q.val b)) (ih (go q b))

theorem minimal (m : Machine Base)
    (e : ∀ q b, m.next q b=go q b)
    (h : ∀ q b, 3 ∈ m.emit q b ↔ code q.val b=3)
    (p : Machine α) (a : α) (g : ∀ w, run p a w=run m start w) :
    ∃ f : Fin 106 → α, ∀ i j, f i=f j → i=j := by
  let r (i : Fin 106) : Base := ⟨i.val+1,by omega⟩
  refine lower m start r (fun i => access m id (fun q b _ => e q b) (r i)) ?_ p a g
  intro i j d
  have v : r i=r j := project m id e h d
  exact Fin.ext (Nat.succ.inj (congrArg Subtype.val v))

theorem rawMinimum (p : Machine α) (a : α)
    (g : ∀ w, run p a w=Relay.Product.read Relay.Product.small 1 w) :
    ∃ f : Fin 106 → α, ∀ i j, f i=f j → i=j :=
  minimal table (fun _ _ => rfl) (by intro q b; simp [table,eq_comm]) p a
    (fun w => (g w).trans (identity start w).symm)

theorem alarmMinimum (p : Machine α) (a : α)
    (g : ∀ w, run p a w=run «seal» start w) :
    ∃ f : Fin 106 → α, ∀ i j, f i=f j → i=j :=
  minimal «seal» (fun _ _ => rfl)
    (by intro q b; by_cases e : code q.val b=3 <;> simp [«seal»,e]) p a g

#print axioms Fixed50.AlarmMealy.cat
#print axioms Fixed50.AlarmMealy.advance
#print axioms Fixed50.AlarmMealy.letter
#print axioms Fixed50.AlarmMealy.join
#print axioms Fixed50.AlarmMealy.lower
#print axioms Fixed50.AlarmMealy.access
#print axioms Fixed50.AlarmMealy.project
#print axioms Fixed50.AlarmMealy.identity
#print axioms Fixed50.AlarmMealy.minimal
#print axioms Fixed50.AlarmMealy.rawMinimum
#print axioms Fixed50.AlarmMealy.alarmMinimum
end Fixed50.AlarmMealy
