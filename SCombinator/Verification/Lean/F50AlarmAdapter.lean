import F50AlarmMealy

/- Postcomposition with a deterministic filter. There is one class per
   mode below raw state 95, and one class per raw state after that.
   These conclusions require recoverability for a fixed raw letter. -/
namespace Fixed50.AlarmAdapter
open Fixed50.AlarmRank (Base go code)
open Fixed50.AlarmMealy (Machine Same Reached run finish Bits)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {α β : Type}

structure Filter (α : Type) where
  act : α → Nat → α × List Nat
  initial : α
  off : ∀ i, act i 0=(i,[])
  done : ∀ i, act i 3=(i,[3])
  alarm : ∀ i c, 3 ∈ (act i c).2 ↔ c=3
  undo : ∀ {i j c}, act i c=act j c → i=j

def product (a : Filter α) : Machine (Base × α) :=
  ⟨fun q b => (go q.1 b,(a.act q.2 (code q.1.val b)).1),
   fun q b => (a.act q.2 (code q.1.val b)).2⟩
def first (a : Filter α) := (AlarmRank.start,a.initial)

structure Full (a : Filter α) : Prop where
  enter : ∀ i, Reached (product a) (first a) (AlarmRank.start,i)
  distinguish : ∀ {i j}, Same (product a) (AlarmRank.start,i) (AlarmRank.start,j) → i=j

variable {a : Filter α}
theorem access (f : Full a) (x : Base × α) : Reached (product a) (first a) x := by
  obtain ⟨q,i⟩ := x
  refine AlarmMealy.join (f.enter i)
    (AlarmMealy.access (product a) (fun r => (r,i)) ?_ q)
  intro r b k
  change (go r b,(a.act i (code r.val b)).1)=(go r b,i)
  rcases k with d|d
  · rw [d,a.off]
  · rw [d,a.done]

theorem live (f : Full a) (q : Base) (l : q.val<95) {i j : α}
    (h : Same (product a) (q,i) (q,j)) : i=j := by
  suffices d : ∀ n, ∀ r : Base, ∀ u v : α, r.val<95 →
      Same (product a) (r,u) (r,v) → 95-r.val=n → u=v from d _ _ _ _ l h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r u v lim e eq
    have k := r.property.1
    by_cases b : r.val=1
    · have w : r=AlarmRank.start := Subtype.ext b
      rw [w] at e
      exact f.distinguish e
    obtain ⟨b,t⟩ := AlarmRank.returnTo r (by omega) lim
    obtain ⟨z,g⟩ := AlarmMealy.letter e b
    change Same (product a) (go r b,(a.act u (code r.val b)).1)
      (go r b,(a.act v (code r.val b)).1) at g
    refine a.undo (c:=code r.val b) (Prod.ext ?_ z)
    rcases t with t|⟨t,t'⟩
    · have w : go r b=AlarmRank.start := Subtype.ext t
      rw [w] at g
      exact f.distinguish g
    · exact ih (95-(go r b).val) (by omega) _ _ _ t' g rfl

theorem terminal (q : Base) (l : 95≤q.val) (i j : α) : Same (product a) (q,i) (q,j) := by
  intro w
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨u,d⟩ := (AlarmRank.facts q b).2.2.2.2 l
    have h := ih (go q b) u
    rw [run,run]
    rcases d with d|d
    · change (a.act i (code q.val b)).2 ++
        run (product a) (go q b,(a.act i (code q.val b)).1) w =
        (a.act j (code q.val b)).2 ++ run (product a) (go q b,(a.act j (code q.val b)).1) w
      rw [d,a.off,a.off]
      exact h
    · change (a.act i (code q.val b)).2 ++
        run (product a) (go q b,(a.act i (code q.val b)).1) w =
        (a.act j (code q.val b)).2 ++ run (product a) (go q b,(a.act j (code q.val b)).1) w
      rw [d,a.done,a.done]
      exact congrArg (List.append [3]) h

theorem classes (f : Full a) (x y : Base × α) :
    Same (product a) x y ↔ x.1=y.1 ∧ (95≤x.1.val ∨ x.2=y.2) := by
  obtain ⟨q,i⟩ := x
  obtain ⟨r,j⟩ := y
  change Same (product a) (q,i) (r,j) ↔ q=r ∧ (95≤q.val ∨ i=j)
  constructor
  · intro h
    have e : q=r := AlarmMealy.project (product a) Prod.fst (fun _ _ => rfl)
      (fun z b => a.alarm z.2 (code z.1.val b)) h
    subst r
    by_cases l : q.val<95
    · exact ⟨rfl,.inr (live f q l h)⟩
    · exact ⟨rfl,.inl (by omega)⟩
  · rintro ⟨rfl,h|rfl⟩
    · exact terminal q h i j
    · exact fun _ => rfl

abbrev Short (α : Type) := (Fin 94 × α) ⊕ Fin 12
def pack (x : Base × α) : Short α :=
  if h : x.1.val<95 then .inl (⟨x.1.val-1,by omega⟩,x.2)
  else .inr ⟨x.1.val-95,by have g := x.1.property; omega⟩

def expand (a : Filter α) : Short α → Base × α
  | .inl (r,i) => (⟨r.val+1,by omega⟩,i)
  | .inr t => (⟨t.val+95,by omega⟩,a.initial)

theorem represents (f : Full a) (x : Base × α) :
    Same (product a) (expand a (pack x)) x := by
  apply (classes f _ _).mpr
  have g := x.1.property
  unfold pack
  split
  · exact ⟨Subtype.ext (show x.1.val-1+1=x.1.val by omega),.inr rfl⟩
  · exact ⟨Subtype.ext (show x.1.val-95+95=x.1.val by omega),.inl (by
      change 95≤x.1.val-95+95
      omega)⟩

theorem separate (f : Full a) (i j : Short α)
    (h : Same (product a) (expand a i) (expand a j)) : i=j := by
  obtain ⟨u,v⟩ := (classes f _ _).mp h
  have d := congrArg Subtype.val u
  rcases i with ⟨r,s⟩|r <;> rcases j with ⟨t,z⟩|t <;> simp only [expand] at d v
  · obtain k|k := v
    · omega
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (Nat.succ.inj d)) k)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

def reader (a : Filter α) : Machine (Short α) :=
  ⟨fun i b => pack ((product a).next (expand a i) b),fun i b => (product a).emit (expand a i) b⟩
theorem reduces (f : Full a) (w : Bits) (i : Short α) :
    run (reader a) i w=run (product a) (expand a i) w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [run,run,ih]
    exact congrArg (List.append ((reader a).emit i b))
      (represents f ((product a).next (expand a i) b) w)

theorem minimum (f : Full a) :
    (∀ w, run (reader a) (pack (first a)) w=run (product a) (first a) w) ∧
    ∀ (β : Type) (m : Machine β) (x : β),
      (∀ w, run m x w=run (product a) (first a) w) →
      ∃ g : Short α → β, ∀ i j, g i=g j → i=j :=
  ⟨fun w => (reduces f w _).trans (represents f _ w),
    fun _ m x e => AlarmMealy.lower _ _ (expand a) (fun _ => access f _)
      (separate f) m x e⟩

#print axioms Fixed50.AlarmAdapter.access
#print axioms Fixed50.AlarmAdapter.live
#print axioms Fixed50.AlarmAdapter.terminal
#print axioms Fixed50.AlarmAdapter.classes
#print axioms Fixed50.AlarmAdapter.represents
#print axioms Fixed50.AlarmAdapter.separate
#print axioms Fixed50.AlarmAdapter.reduces
#print axioms Fixed50.AlarmAdapter.minimum
end Fixed50.AlarmAdapter
