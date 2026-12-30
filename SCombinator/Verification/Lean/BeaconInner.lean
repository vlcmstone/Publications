import BeaconDetector
import Inner
namespace BeaconInner
open Bare Bare.Tree OutputGuard Free Contract LeftmostH Inner Beacon
variable {a b : Tree} {d n : Nat}
theorem moving (h : Step a b) : pi a ≠ none := by
 induction h with
 | here f g x =>
   rw [pi]
   cases pi (app (app S f) g) <;> cases pi x <;> simp [root]
 | @left x z y _ ih =>
   rw [pi]
   cases k : pi x <;> cases pi y <;> simp_all
 | @right x z y _ ih =>
   rw [pi]
   cases k : pi x <;> cases pi y <;> simp_all
theorem canStep (p : Path J a) : ∃ b, Step a b := by
 obtain ⟨i,t,e,g⟩ := Cone.factorAll p
 have ok : Durable.Stage t [] := by
   clear g
   induction i generalizing t with
   | zero => simp [orbit] at e; subst t; exact .inr ⟨[],.nil,.inl rfl⟩
   | succ i ih =>
     rw [orbit] at e
     cases f : orbit J i with
     | none => rw [f] at e; contradiction
     | some u =>
       obtain ⟨v,x,z⟩ := Durable.tick (ih _ f)
       rw [f] at e
       change H u = some t at e
       rw [x] at e; cases e; exact z
 obtain ⟨_,x,_⟩ := Durable.tick ok
 obtain ⟨_,y,_⟩ := pushH g x
 exact ⟨_,headStep y⟩
theorem live (p : Path J a) : pi a ≠ none := by
 obtain ⟨_,y⟩ := canStep p
 exact moving y
inductive Busy : Tree → Prop where
 | core {a : Tree} : Path J a → Busy a
 | l {a b : Tree} : Busy a → Busy (app a b)
 | r {a b : Tree} : Busy b → Busy (app a b)
theorem infinite (p : Busy a) : pi a ≠ none ∧ Busy (round a) := by
 induction p with
 | core h => exact ⟨live h,.core (h.trans (realize _))⟩
 | @l x y _ ih =>
   obtain ⟨g,f⟩ := ih
   unfold round at *
   rw [pi]
   cases k : pi x with
   | none => contradiction
   | some t =>
     rw [k] at f
     cases pi y <;> exact ⟨by simp,.l f⟩
 | @r x y _ ih =>
   obtain ⟨g,f⟩ := ih
   unfold round at *
   rw [pi]
   cases k : pi y with
   | none => contradiction
   | some t =>
     rw [k] at f
     cases pi x <;> exact ⟨by simp,.r f⟩
theorem inside (E : Beacon.Env) (lab : Beacon.Labels d) (r : Stride.Table d) :
 Busy (Beacon.put E (Beacon.code lab r)) := by
 induction r with
 | nil => exact .l (.core (.nil _))
 | cons a r ih => exact .r (.r ih)
def Safe (a : Tree) := ∃ x, a = app (app (app S F) T) x ∧ Busy x
theorem initial (lab : Beacon.Labels d) (r : Stride.Table d) (v : List (Stride.Update d)) :
 Safe (Beacon.compiled lab r v) := by
 refine ⟨_,rfl,?_⟩
 exact .l (.r (.r (inside _ _ _)))
theorem advance (h : Safe a) : ¬ On a ∧ pi a ≠ none ∧ Safe (round a) := by
 obtain ⟨x,rfl,p⟩ := h
 obtain ⟨f,g⟩ := infinite p
 refine ⟨?_,?_,?_⟩
 · change flag ∉ [x]
   simp only [List.mem_singleton]
   intro k; subst x; exact f rfl
 · rw [pi,show pi (app (app S F) T) = none from rfl]
   cases pi x <;> simp [root]
 · unfold round at *
   rw [pi,show pi (app (app S F) T) = none from rfl]
   cases k : pi x with
   | none => contradiction
   | some t => rw [k] at g; exact ⟨t,rfl,g⟩
def rounds (a : Tree) : Nat → Tree
 | 0 => a
 | i+1 => round (rounds a i)
theorem misses (M : Tape.TM n) (p : Fin n) (x : List Bool) (i : Nat) :
 let a := rounds (Beacon.seed M p x) i
 ¬ On a ∧ pi a ≠ none := by
 have b : Safe (rounds (Beacon.seed M p x) i) := by
   induction i with
   | zero => unfold Beacon.seed Beacon.packedSeed; exact initial _ _ _
   | succ i ih => exact (advance ih).2.2
 exact ⟨(advance b).1,(advance b).2.1⟩
theorem nextBusy (p : Busy a) : ∃ b, Step a b ∧ Busy b := by
 induction p with
 | core h =>
   obtain ⟨_,k⟩ := canStep h
   exact ⟨_,k,.core (h.trans (.more k (.nil _)))⟩
 | l _ ih =>
   obtain ⟨_,k,w⟩ := ih
   exact ⟨_,.left _ k,.l w⟩
 | r _ ih =>
   obtain ⟨_,k,w⟩ := ih
   exact ⟨_,.right _ k,.r w⟩
theorem endless (M : Tape.TM n) (p : Fin n) (x : List Bool) :
 ∃ f : Nat → Tree, f 0 = Beacon.seed M p x ∧
  ∀ i, Step (f i) (f (i+1)) ∧ ¬On (f i) := by
 have first : Safe (Beacon.seed M p x) := by
   unfold Beacon.seed Beacon.packedSeed; exact initial _ _ _
 have next (a : {t // Safe t}) : ∃ b : {t // Safe t}, Step a.val b.val := by
   rcases a with ⟨_,v,rfl,h⟩
   obtain ⟨u,k,w⟩ := nextBusy h
   exact ⟨⟨_,u,rfl,w⟩,.right _ k⟩
 let f : Nat → {t // Safe t} := Nat.rec ⟨_,first⟩ (fun _ z => Classical.choose (next z))
 exact ⟨fun i => (f i).val,rfl,fun i =>
    ⟨Classical.choose_spec (next (f i)),(advance (f i).property).1⟩⟩
#print axioms endless
#print axioms misses
end BeaconInner
