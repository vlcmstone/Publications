import F50SharedLetters

/- A high root is new even after arbitrary interning of low trees.
   Quantifying over that initial set is what permits adding the same
   large outer context to two differently sized bodies. -/
namespace Fixed50.Sharing
open Bare Bare.Tree Relay Physical
open Relay.Input (A B G U I op D3 load cell)
open OutputGuard (T)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {x y t a b : Tree} {d : Nat}

def Low (s : Finset Tree) := ∀ t ∈ s, height t ≤ 3250
theorem below (h : a ∈ pieces t) : height a ≤ height t := by
  induction t with
  | S =>
    have e : a=S := Finset.mem_singleton.mp h
    subst a
    exact Nat.le_refl _
  | app f z i j =>
    rw [pieces,Finset.mem_insert,Finset.mem_union] at h
    rcases h with rfl|e|e
    · exact Nat.le_refl _
    · have r := i e
      rw [height]
      omega
    · have r := j e
      rw [height]
      omega

theorem Low.add {c : Finset Tree} (p : Low c) (u : height a ≤ 3250) :
    Low (c ∪ pieces a) := by
  intro t h
  exact (Finset.mem_union.mp h).elim (p t) (fun d => Nat.le_trans (below d) u)

theorem charge {c : Finset Tree} (p : Low c) (r : 3250 ≤ height x) (a : Tree) :
    (c ∪ pieces (app a x)).card=((c ∪ pieces a) ∪ pieces x).card+1 := by
  have fresh : app a x ∉ (c ∪ pieces a) ∪ pieces x := by
    intro h
    rcases Finset.mem_union.mp h with e|e
    · rcases Finset.mem_union.mp e with f|f
      · have d := p _ f
        rw [height] at d
        omega
      · have d := below f
        rw [height] at d
        omega
    · have d := below e
      rw [height] at d
      omega
  rw [pieces,Finset.union_insert,← Finset.union_assoc,Finset.card_insert_of_notMem fresh]

def Gap (x y : Tree) (d : Nat) :=
  3250 ≤ height x ∧ 3250 ≤ height y ∧
  ∀ c : Finset Tree, Low c → (c ∪ pieces x).card=(c ∪ pieces y).card+d

theorem high (h : 3250 ≤ height x) (a : Tree) : 3250 ≤ height (app a x) := by
  rw [height]
  omega

theorem Gap.left (h : Gap x y d) (k : height a ≤ 3250) :
    Gap (app a x) (app a y) d := by
  refine ⟨high h.1 _,high h.2.1 _,fun c p => ?_⟩
  rw [charge p h.1,charge p h.2.1,h.2.2 _ (p.add k)]
  omega
theorem Gap.exactSize (h : Gap x y d) : size x=size y+d := by
  simpa only [size,Finset.empty_union] using h.2.2 ∅ (by intro a p; simp at p)

def Built (x : Tree) (d : Nat) := Under Z x ∧ Gap x Z d
theorem Built.add (h : Built x d) (k : Under a Z) : Built (app a x) (d+1) := by
  have sub : pieces a ⊆ pieces x := k.trans h.1
  refine ⟨h.1.right _,high h.2.1 _,h.2.2.1,fun c p => ?_⟩
  rw [charge p h.2.1,Finset.union_assoc,Finset.union_eq_right.mpr sub,h.2.2.2 c p]
  omega

theorem Built.block (h : Built x d) (l : List Tree) (s : ∀ a ∈ l, Under (D3 a) Z) :
    Built (load l x) (d+3*l.length) := by
  induction l with
  | nil => simpa [load] using h
  | cons a l ih =>
    have b := ih (fun t e => s _ (List.mem_cons_of_mem _ e))
    have v := ((b.add kept.2.2).add kept.2.1).add (s a List.mem_cons_self)
    rw [List.length_cons,show d+3*(l.length+1)=d+3*l.length+1+1+1 by omega]
    exact v

theorem digitsBuilt (w : Word) : Built (w.foldr bit Z) (30*w.length) := by
  induction w with
  | nil =>
    have e := Nat.le_of_eq baseHeight.symm
    exact ⟨same _,e,e,fun _ _ => rfl⟩
  | cons u w ih =>
    have b := ih.block (Blocks.digit .balanced u) (fun _ m => alphabet m)
    have v : (Blocks.digit .balanced u).length=10 := Blocks.width .balanced u
    rw [v] at b
    rw [List.foldr_cons,List.length_cons,Nat.mul_succ]
    exact b

end

#print axioms Fixed50.Sharing.below
#print axioms Fixed50.Sharing.Low.add
#print axioms Fixed50.Sharing.charge
#print axioms Fixed50.Sharing.Gap.left
#print axioms Fixed50.Sharing.Gap.exactSize
#print axioms Fixed50.Sharing.Built.add
#print axioms Fixed50.Sharing.Built.block
#print axioms Fixed50.Sharing.digitsBuilt
end Fixed50.Sharing
