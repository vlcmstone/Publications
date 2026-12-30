import F50SharedCount

namespace Fixed50.Sharing
open Bare Bare.Tree Relay Physical
open Relay.Input (A B G U I op D3 load cell)
open OutputGuard (T)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {x y t a b : Tree} {d : Nat}

theorem lowLeft (h : height (app a b) ≤ 3250) : height a ≤ 3250 := by
  rw [height] at h
  omega
theorem lowRight (h : height (app a b) ≤ 3250) : height b ≤ 3250 := by
  rw [height] at h
  omega

theorem Gap.cellCarry (v : Gap x y d) (k : height (cell a t) ≤ 3250) :
    Gap (cell a x) (cell a y) d := by
  unfold cell at k
  exact ((v.left (lowLeft (lowRight (lowRight k)))).left
    (lowLeft (lowRight k))).left (lowLeft k)

theorem Gap.loadCarry (v : Gap x y d) (l : List Tree) (k : height (load l S) ≤ 3250) :
    Gap (load l x) (load l y) d := by
  induction l with
  | nil => exact v
  | cons a l ih =>
    change height (cell a (load l S)) ≤ 3250 at k
    have e := k
    unfold cell at e
    have b : height (load l S) ≤ 3250 := lowRight (lowRight (lowRight e))
    exact (ih b).cellCarry k

theorem Gap.outerCarry (v : Gap x y d) : Gap (outer x) (outer y) d := by
  have k : height (outer S) ≤ 3250 := by rw [sideHeight]; decide
  unfold outer Boot.seed BinaryShell.data at k
  exact ((v.loadCarry front (lowRight (lowRight k))).left
    (lowLeft (lowRight k))).left (lowLeft k)

theorem shared (w : Word) : size (seed w) = size (seed []) + 30*w.length := by
  rw [Physical.fold w,Physical.fold []]
  exact (digitsBuilt w).2.outerCarry.exactSize

theorem joint (w : Word) :
    Growth.leaves (seed w) = 657515 + 324*w.length ∧
    Growth.leaves (seed w) % 2 = 1 ∧
    size (seed w) + 4317 = size (seed []) + height (seed w) := by
  have g := Growth.nodes (seed w)
  obtain ⟨n,h⟩ := measures w
  have e := shared w
  refine ⟨?_,?_,?_⟩ <;> omega

theorem framed (p z : Word) :
    size (seed (channel p z)) = size (seed []) + 30 + 60*p.length + 30*z.length := by
  rw [shared,lengthChannel]
  omega

end

#print axioms Fixed50.Sharing.lowLeft
#print axioms Fixed50.Sharing.lowRight
#print axioms Fixed50.Sharing.Gap.cellCarry
#print axioms Fixed50.Sharing.Gap.loadCarry
#print axioms Fixed50.Sharing.Gap.outerCarry
#print axioms Fixed50.Sharing.shared
#print axioms Fixed50.Sharing.joint
#print axioms Fixed50.Sharing.framed
end Fixed50.Sharing
