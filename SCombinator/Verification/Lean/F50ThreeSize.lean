import F50Channels
import F50Constants

namespace Fixed50.Three
open Bare Relay Physical

def Shape (b : Word) (n l h : Nat) :=
  SizeH.nodes (seed b)=n ∧ Growth.leaves (seed b)=l ∧ height (seed b)=h

theorem shape {b : Word} {n l h : Nat} (a : 1315029+648*b.length=n)
    (k : n+1=2*l) (f : 4317+30*b.length=h) : Shape b n l h := by
  have g := (measures b).1.trans a
  refine ⟨g,?_,(measures b).2.trans f⟩
  have v := Growth.nodes (seed b)
  rw [g,k] at v
  omega

theorem dimensions :
    Shape emptyChannel 1320861 660431 4587 ∧
    Shape idChannel 1322157 661079 4647 ∧
    Shape rightChannel 1333173 666587 5157 :=
  ⟨shape rfl rfl rfl,shape rfl rfl rfl,shape rfl rfl rfl⟩

#print axioms Fixed50.Three.shape
#print axioms Fixed50.Three.dimensions
end Fixed50.Three
