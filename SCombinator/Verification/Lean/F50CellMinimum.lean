import F50CellAdapter

/- A concrete numbering of the 94 copies of the 48 modes, followed
   by the twelve positions without any future data payment. -/
namespace Fixed50.CellAdapter
open Fixed50.AlarmMealy (Machine Bits run)
open Fixed50.AlarmAdapter (Short)
open Fixed50.CellReader (Mode number pick)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def idOf : Short Mode → Fin 4524
  | .inl (q,i) => ⟨48*q.val+number i,by have a := CellReader.index i; omega⟩
  | .inr q => ⟨4512+q.val,by omega⟩
def atId (j : Fin 4524) : Short Mode :=
  if h : j.val<4512 then .inl (⟨j.val/48,by omega⟩,pick ⟨j.val%48,by omega⟩)
  else .inr ⟨j.val-4512,by omega⟩

theorem right (j : Fin 4524) : idOf (atId j)=j := by
  apply Fin.ext
  unfold atId
  split
  · simp only [idOf,CellReader.unpick]; omega
  · simp only [idOf]; omega

theorem left (x : Short Mode) : atId (idOf x)=x := by
  rcases x with ⟨q,i⟩|q
  · have u := CellReader.index i
    have d : (idOf (.inl (q,i))).val<4512 := by simp only [idOf]; omega
    rw [atId,dite_eq_left d]
    apply congrArg Sum.inl
    apply Prod.ext
    · apply Fin.ext
      simp only [idOf]
      omega
    · apply CellStream.modeCode
      simp only [idOf,CellReader.unpick]
      omega
  · have d : ¬(idOf (.inr q)).val<4512 := by simp only [idOf]; omega
    rw [atId,dite_eq_right d]
    apply congrArg Sum.inr
    apply Fin.ext
    simp only [idOf]
    omega

def compact := AlarmAdapter.reader filter
def start := AlarmAdapter.pack (AlarmAdapter.first filter)
def table : Machine (Fin 4524) :=
  ⟨fun i b => idOf (compact.next (atId i) b),fun i b => compact.emit (atId i) b⟩

theorem relabel (w : Bits) (x : Short Mode) :
    run table (idOf x) w=run compact x w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w h =>
    rw [run,run]
    change compact.emit (atId (idOf x)) b ++
      run table (idOf (compact.next (atId (idOf x)) b)) w = _
    rw [left,h]

theorem reference (w : Bits) :
    run table (idOf start) w=CellStream.run CellStream.initial w :=
  (relabel w start).trans (((AlarmAdapter.minimum full).1 w).trans
    (aligned CellStream.initial w))

theorem minimum {α : Type} (m : Machine α) (a : α)
    (e : ∀ w, run m a w=CellStream.run CellStream.initial w) :
    ∃ f : Fin 4524 → α, ∀ i j, f i=f j → i=j := by
  obtain ⟨g,b⟩ := (AlarmAdapter.minimum full).2 α m a
    (fun w => (e w).trans (aligned CellStream.initial w).symm)
  refine ⟨fun j => g (atId j),?_⟩
  intro i j h
  exact (right i).symm.trans ((congrArg idOf (b _ _ h)).trans (right j))

end

#print axioms Fixed50.CellAdapter.right
#print axioms Fixed50.CellAdapter.left
#print axioms Fixed50.CellAdapter.relabel
#print axioms Fixed50.CellAdapter.reference
#print axioms Fixed50.CellAdapter.minimum
end Fixed50.CellAdapter
