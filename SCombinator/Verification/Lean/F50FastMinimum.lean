import F50FastResidual

/- The universal quantifier over bit strings matters. A lower bound
   here does not apply on the smaller language of physical parities. -/
namespace Fixed50.FastPhase
open Fixed50.AlarmRank (Base)
open Fixed50.AlarmMealy (Machine Bits run Same)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

abbrev Short := Fin 2832

def pack (x : Space) : Short :=
  if h : x.1.val<95 then
    ⟨30*(x.1.val-1)+x.2.val,by have a := x.2.isLt; omega⟩
  else ⟨2820+(x.1.val-95),by have a := x.1.property.2; omega⟩

def unpack (j : Short) : Space :=
  if h : j.val<2820 then
    (⟨j.val/30+1,by omega⟩,⟨j.val%30,by omega⟩)
  else
    (⟨95+(j.val-2820),by omega⟩,0)

theorem represents (x : Space) : Same product (unpack (pack x)) x := by
  apply (classify _ _).mpr
  have a := x.1.property
  have b := x.2.isLt
  by_cases h : x.1.val<95
  · have u : (pack x).val<2820 := by
      simp only [pack,dite_eq_left h]; omega
    rw [unpack,dite_eq_left u]
    simp only [Equivalent,pack,dite_eq_left h]
    exact ⟨Subtype.ext (by dsimp only; omega),.inr (Fin.ext (by dsimp only; omega))⟩
  · have u : ¬(pack x).val<2820 := by
      simp only [pack,dite_eq_right h]; omega
    rw [unpack,dite_eq_right u]
    simp only [Equivalent,pack,dite_eq_right h]
    exact ⟨Subtype.ext (by dsimp only; omega),.inl (by omega)⟩

theorem kernel {x y : Space} (h : Same product x y) : pack x=pack y := by
  obtain ⟨q,i⟩ := x
  obtain ⟨r,j⟩ := y
  have e : q=r ∧ (95≤q.val ∨ i=j) := (classify _ _).mp h
  rcases e with ⟨rfl,a|rfl⟩
  · simp [pack,show ¬ q.val<95 by omega]
  · rfl

theorem onto (i : Short) : pack (unpack i)=i := by
  apply Fin.ext
  by_cases h : i.val<2820
  · have l : (unpack i).1.val<95 := by
      simp only [unpack,dite_eq_left h]; omega
    rw [pack,dite_eq_left l]
    simp only [unpack,dite_eq_left h]
    omega
  · have l : ¬(unpack i).1.val<95 := by
      simp only [unpack,dite_eq_right h]; omega
    rw [pack,dite_eq_right l]
    simp only [unpack,dite_eq_right h]
    omega

def reader : Machine Short :=
  ⟨fun i b => pack (product.next (unpack i) b),fun i b => product.emit (unpack i) b⟩

theorem reduces (w : Bits) (i : Short) :
    run reader i w=run product (unpack i) w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w h =>
    rw [run,run, h]
    exact congrArg (List.append (reader.emit i b)) (represents (product.next (unpack i) b) w)

theorem reference (w : Bits) :
    run reader 0 w=Observable.run Observable.initial w := by
  exact (reduces w 0).trans (same Observable.initial w)

theorem minimum {α : Type} (m : Machine α) (a : α)
    (e : ∀ w, run m a w=Observable.run Observable.initial w) :
    ∃ f : Fin 2832 → α, ∀ i j, f i=f j → i=j := by
  refine AlarmMealy.lower product first unpack (fun i => allStates _) ?_ m a
    (fun w => (e w).trans (same Observable.initial w).symm)
  intro i j h
  exact (onto i).symm.trans ((kernel h).trans (onto j))

theorem exactMinimum :
    (∀ w, run reader 0 w=Main.transduce w) ∧
    ∀ (α : Type) (m : Machine α) (a : α), (∀ w, run m a w=Main.transduce w) →
      ∃ f : Fin 2832 → α, ∀ i j, f i=f j → i=j := by
  refine ⟨fun w => (reference w).trans (Observable.online w),?_⟩
  exact fun _ m a e => minimum m a (fun w => (e w).trans (Observable.online w).symm)

end

#print axioms Fixed50.FastPhase.represents
#print axioms Fixed50.FastPhase.kernel
#print axioms Fixed50.FastPhase.onto
#print axioms Fixed50.FastPhase.reduces
#print axioms Fixed50.FastPhase.reference
#print axioms Fixed50.FastPhase.minimum
#print axioms Fixed50.FastPhase.exactMinimum
end Fixed50.FastPhase
