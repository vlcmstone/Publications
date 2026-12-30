import F50Sharing

/- A vertex denotes one unfolded ordered tree. The children of an
   application have strictly smaller heights, so choices of the two edges
   cannot form cycles. Unreachable copies are allowed in the lower bound. -/
namespace Fixed50.Sharing
open Bare Bare.Tree Relay Physical
open Relay.Input (A B G U I op D3 load cell)
open OutputGuard (T)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {x y t a b : Tree} {d : Nat}

variable {ι : Type} {v : Finset ι} {label : ι → Tree}

def Graph (v : Finset ι) (label : ι → Tree) (t : Tree) : Prop :=
  t ∈ v.image label ∧
  ∀ a b, app a b ∈ v.image label → a ∈ v.image label ∧ b ∈ v.image label

theorem member (t : Tree) : t ∈ pieces t := by
  cases t with
  | S => exact Finset.mem_singleton_self _
  | app a b => rw [pieces]; exact Finset.mem_insert_self _ _

theorem descendants (h : x ∈ pieces t) : Under x t := by
  induction t with
  | S =>
    have e : x = S := Finset.mem_singleton.mp h
    subst x
    exact same _
  | app a b i j =>
    rw [pieces,Finset.mem_insert,Finset.mem_union] at h
    rcases h with e|e|e
    · subst x
      exact same _
    · exact (i e).left _
    · exact (j e).right _

theorem contains (g : Graph v label t) : pieces t ⊆ v.image label := by
  obtain ⟨r,k⟩ := g
  induction t with
  | S =>
    intro a h
    have e : a=S := Finset.mem_singleton.mp h
    exact e.symm ▸ r
  | app a b i j =>
    obtain ⟨u,w⟩ := k a b r
    rw [pieces]
    exact Finset.insert_subset r (Finset.union_subset (i u) (j w))

theorem optimum (t : Tree) : Graph (pieces t) id t := by
  unfold Graph
  rw [Finset.image_id]
  refine ⟨member _,?_⟩
  intro a b h
  have e := descendants h
  exact ⟨((same a).left b |>.trans e) (member a),((same b).right a |>.trans e) (member b)⟩

theorem edges (a b : Tree) :
    height a < height (app a b) ∧ height b < height (app a b) := by
  rw [height]
  omega

theorem lower (g : Graph v label t) : size t ≤ v.card :=
  (Finset.card_le_card (contains g)).trans Finset.card_image_le

theorem minimum (w : Word) :
    (∀ (α : Type) (s : Finset α) (l : α → Tree), Graph s l (seed w) →
      size (seed []) + 30*w.length ≤ s.card) ∧
    ∃ (s : Finset Tree), Graph s id (seed w) ∧ s.card = size (seed []) + 30*w.length := by
  constructor
  · intro α s l g
    rw [← shared]
    exact lower g
  · exact ⟨pieces _, optimum _, shared w⟩

end

#print axioms Fixed50.Sharing.member
#print axioms Fixed50.Sharing.descendants
#print axioms Fixed50.Sharing.contains
#print axioms Fixed50.Sharing.optimum
#print axioms Fixed50.Sharing.edges
#print axioms Fixed50.Sharing.lower
#print axioms Fixed50.Sharing.minimum
end Fixed50.Sharing
