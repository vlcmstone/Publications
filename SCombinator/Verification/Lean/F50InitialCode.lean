import F50Synchrony

/- Only the event law and the physical trajectory of the possible
   extension are needed. No assumptions on the first table or reader. -/
namespace Fixed50.ClockBarrier
open Bare Relay
open Fixed50.Observable (bits Event)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b : Tree} {i j : Nat} {x y u : Word}

theorem size (a : Tree) (i : Nat) : (bits a i).length = i := by
  simp [bits]

theorem cut (s : Main.PhysicalLaw a) (h : i ≤ j) :
    (bits a j).take i = bits a i := by
  rw [← Observable.parities s,← Observable.parities s,Witness.cut,Nat.min_eq_right h]

/-- Prefix-freeness of the *input parities through first validation*,
    across arbitrary machines and inputs. The later clock is excluded. -/
theorem initialCode (s : Main.PhysicalLaw b) (h : Event a x i) (g : Event b y j)
    (e : bits a i ++ u = bits b j) : i = j ∧ x = y ∧ u = [] := by
  have n := congrArg List.length e
  rw [List.length_append,size,size] at n
  have k := congrArg (List.take i) e
  have f : bits a i = bits b i := by
    rw [cut (i:=i) (j:=j) s (by omega)] at k
    have d := List.take_left' (l₂:=u) (size a i)
    exact d.symm.trans k
  have p := (h.2.1 i (Nat.le_refl i)).2.1
  rw [f] at p
  have eq : i = j := by
    by_contra ne
    have r := (g.1 i (by omega)).2.1
    rw [r] at p
    contradiction
  rw [← eq] at g
  have e₁ := (g.2.1 i (Nat.le_refl i)).2.1
  exact ⟨eq,Option.some.inj (p.symm.trans e₁),List.length_eq_zero_iff.mp (by omega)⟩

end

#print axioms Fixed50.ClockBarrier.size
#print axioms Fixed50.ClockBarrier.cut
#print axioms Fixed50.ClockBarrier.initialCode
end Fixed50.ClockBarrier
