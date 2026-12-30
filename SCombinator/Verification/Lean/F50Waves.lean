import F50VisitsTree
import F50Failure
import RelayWaveChoice

/- A path budget is the length of one route to the requested label.
   Siblings never have to be simulated to answer a single request.
   The maximum of finitely many bounds works simultaneously. -/
namespace Fixed50.Waves
open Bare Relay Free Physical
open Relay.Interleaved (Across realize)
open Relay.InnerAudit (Through)
open Fixed50.Deadline (Route LocalFair WeakFair)
open Fixed50.Journal (Agree)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {data : Word}
  {x y : Tree} {g : Nat → Tree}

theorem finite {P : Nat → Word → Prop} (d : ∀ s, ∃ k, ∀ j ≥ k, P j s)
    (m : Nat) (addr : Word → Word) :
    ∃ k, ∀ j ≥ k, ∀ s : Word, s.length≤m → P j (addr s) := by
  induction m generalizing addr with
  | zero =>
    obtain ⟨k,e⟩ := d (addr [])
    refine ⟨k,?_⟩
    intro j h s b
    cases s with
    | nil => exact e j h
    | cons => simp at b
  | succ m ih =>
    obtain ⟨k,e⟩ := d (addr [])
    obtain ⟨a,u⟩ := ih (fun s => addr (false::s))
    obtain ⟨b,v⟩ := ih (fun s => addr (true::s))
    refine ⟨max k (max a b),?_⟩
    intro j h s l
    cases s with
    | nil => exact e j (by omega)
    | cons i s =>
      have t := Nat.le_of_succ_le_succ l
      cases i
      · exact u j (by omega) s t
      · exact v j (by omega) s t

theorem single (p : Fin n) (M : ROM.Machine n) (data s : Word) :
    ∃ k t, Route k (atInput p M data) t ∧
      (∀ y, Path t y → Agree p M data y s) ∧
      (∀ j ≥ k, ∀ x y, Path (atInput p M data) x → Across j x y → Agree p M data y s) ∧
      (∀ g : Nat → Tree, LocalFair g → Path (atInput p M data) (g 0) →
        ∃ i, ∀ j ≥ i, Agree p M data (g j) s) := by
  obtain ⟨t,⟨k,d⟩,e⟩ := Journal.destination (Screen.renamed p M data) s
  refine ⟨k,t,d,e,fun _ l _ _ h a => e _ (d.budget h l a),?_⟩
  intro f fair h
  obtain ⟨i,_,u⟩ := d.eventually fair h
  exact ⟨i,fun _ r => e _ (u.trans (Beacon.span fair.1 r))⟩

theorem depth (p : Fin n) (M : ROM.Machine n) (data : Word) (m : Nat) :
    ∃ k, ∀ j ≥ k, ∀ x y, Path (atInput p M data) x → Across j x y →
      ∀ s : Word, s.length≤m → Agree p M data y s := by
  let P (j : Nat) (s : Word) :=
    ∀ x y, Path (atInput p M data) x → Across j x y → Agree p M data y s
  have b (s : Word) : ∃ k, ∀ j ≥ k, P j s := by
    obtain ⟨k,_,_,_,e,_⟩ := single p M data s
    exact ⟨k,e⟩
  obtain ⟨k,d⟩ := finite b m id
  exact ⟨k,fun j l x y h a s r => d j l s r x y h a⟩

theorem rounds (m : Nat) (h : Path (atInput p M data) x) :
    ∃ k, ∀ j ≥ k, ∀ s : Word, s.length≤m → Agree p M data (Beacon.rounds x j) s := by
  obtain ⟨k,d⟩ := depth p M data m
  exact ⟨k,fun _ l => d _ l _ _ h (realize _ _)⟩

theorem eventual (m : Nat) (fair : LocalFair g) (h : Path (atInput p M data) (g 0)) :
    ∃ k, ∀ j ≥ k, ∀ s : Word, s.length≤m → Agree p M data (g j) s := by
  apply finite (P:=fun j s => Agree p M data (g j) s) _ m id
  intro s
  obtain ⟨_,_,_,_,_,e⟩ := single p M data s
  exact e g fair h

theorem outermost (m : Nat) (fair : WeakFair g) (h : Path (atInput p M data) (g 0)) :
    ∃ k, ∀ j ≥ k, ∀ s : Word, s.length≤m → Agree p M data (g j) s :=
  eventual m (Deadline.weak fair) h

theorem separation (p : Fin n) (M : ROM.Machine n) (data : Word) (i : Bool) :
    let x := atInput p M data
    let d := Numbering.label p (Report.action M i (Contract.input p data))
    ∃ k, ∀ j ≥ k,
      (∀ y, Across j x y → View.V n y [i]=some d ∧ View.W n y [i]=some d) ∧
      (∃ y, Across j x y ∧ Through j x y) ∧
      (∃ z, Through j x z ∧ View.V n z [i]=none ∧ View.W n z [i]=none ∧ ¬Across j x z) := by
  intro x d
  obtain ⟨k,h⟩ := depth p M data 1
  refine ⟨k,?_⟩
  intro j l
  have f : ∀ y, Across j x y → View.V n y [i]=some d ∧ View.W n y [i]=some d := by
    intro y a
    obtain ⟨b,c⟩ := h j l x y (.nil _) a [i] (le_refl _)
    have r := (InnerProof.child p M data i).1
    exact ⟨b.trans r,c.trans r⟩
  obtain ⟨t,_,e⟩ := InnerProof.blind p M data j
  obtain ⟨r,s,_⟩ := e [i] (by simp)
  refine ⟨f,⟨_,realize x j,(realize x j).through⟩,_,t,r,s,?_⟩
  intro a
  have c := (f _ a).1
  rw [r] at c
  contradiction

#print axioms Fixed50.Waves.finite
#print axioms Fixed50.Waves.single
#print axioms Fixed50.Waves.depth
#print axioms Fixed50.Waves.rounds
#print axioms Fixed50.Waves.eventual
#print axioms Fixed50.Waves.outermost
#print axioms Fixed50.Waves.separation
end Fixed50.Waves
