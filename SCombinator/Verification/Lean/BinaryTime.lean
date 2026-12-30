import BinaryRoute
import PowerWord
namespace BinaryRoute
open Head45 Head45.Term Return47 Routes60 Dir Bank49
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {u p q x z a y : Term} {l r w v : Wd} {n m k c f b : Nat} {i o : Dir}

/-- k reads and f units of local work, not counting transmission. -/
inductive Segment : Dir → Wd → Wd → Dir → Wd → Wd → Nat → Nat → Prop
 | nil {d : Dir} {l r : Wd} : Segment d l r d l r 0 0
 | snoc {i j o : Dir} {l r s t w v : Wd} {k f g : Nat} :
     Segment i l r j s t k f → Read j s t o w v g →
     Segment i l r o w v (k+1) (f+g)

theorem State.up (g : State u p q n c i l r) (d : c ≤ b) : State u p q n b i l r := by
  obtain ⟨x,h,t,r⟩ := g
  exact ⟨_,h.weaken d,t,r⟩
theorem Segment.run (s : Segment i l r o w v k f) (g : State u p q n c i l r) :
    State u p q (n+18*k) (c+f+k*(n+18*k)) o w v := by
  induction s with
  | nil => simpa
  | @snoc _ _ _ _ _ _ _ _ k f t _ d ih =>
    rw [Nat.mul_succ 18,← Nat.add_assoc n (18*k)]
    apply (step (ih g) d).up
    rw [Nat.succ_mul k]
    have a := Nat.mul_le_mul_left k (show n+18*k ≤ n+18*k+18 by omega)
    omega

def Reach (i : Dir) (l r : Wd) (o : Dir) (w v : Wd) :=
  ∃ k f, Segment i l r o w v k f
theorem reachRules (i : Dir) (l r : Wd) : PowerWord.Rules (Reach i l r) := by
  constructor
  · rintro _ _ _ _ ⟨_,_,h⟩; exact ⟨_,_,h.snoc .left⟩
  · rintro _ _ _ _ ⟨_,_,h⟩; exact ⟨_,_,h.snoc .right⟩
  · rintro _ _ _ _ ⟨_,_,h⟩; exact ⟨_,_,h.snoc .peek⟩

theorem Read.frame (s : Read i l r o w v f) (a b : Wd) :
    Read i (l++a) (r++b) o (w++a) (v++b) f := by
  cases s <;> simp only [List.append_assoc,List.cons_append]
  · exact .left
  · exact .right
  · exact .peek

theorem Segment.frame (s : Segment i l r o w v k f) (a b : Wd) :
    Segment i (l++a) (r++b) o (w++a) (v++b) k f := by
  induction s with
  | nil => exact .nil
  | snoc _ h ih => exact .snoc ih (h.frame a b)

theorem capEnd (s : State u p (cap q S) n c B [] []) :
    ∃ x, Within (c+n+14+n) u p (rho q S x) := by
  obtain ⟨x,g,l,r⟩ := s
  have en : Within 14 (cap q S ⬝ d x) x (rho q S x) :=
    ⟨14,by decide,fun _ => ⟨_,rfl⟩⟩
  exact ⟨x,((g.cat ((show Pass RightQ n x (cap q S) from r) _ (.take x))).cat en).cat
    ((show Pass LeftQ n x p from l) _ (.strong q x))⟩

theorem missEnd (s : State u p q n c A [] v) :
    ∃ x, Within (c+n) u p (t x) ∧ Rep RightQ n q v x := by
  obtain ⟨x,g,l,r⟩ := s
  exact ⟨x,g.cat ((show Pass LeftQ n x p from l) _ (.standard x)),r⟩

/-- A writer proved once on arbitrary temporary bases extends the old memory.
    Its bound does not depend on the representation of the old history. -/
theorem finishHit (s : State u (back q x p z) (back q x p z) m c A [] w)
    (old : Rep RightQ n a r x) :
    ∃ j, Within (c+m+16) u p (t j) ∧ Rep RightQ (n+17+m) a (w++r) j := by
  obtain ⟨j,h,d⟩ := missEnd s
  exact ⟨j,h.cat ⟨16,by decide,restart _ _ _ _ _⟩,commit old d⟩
theorem finishMiss (s : State u (s (Rewind144.snap q x) ⬝ t z) a m c A [] w) :
    Within (c+m+15) u q (t x) := by
  obtain ⟨j,h,_⟩ := missEnd s
  exact h.cat ⟨15,by decide,miss _ _ _ _⟩

/-- Upper bound on the height of the live witnesses after an arbitrary
    number of hits. The cost of the query does not occur in this recurrence. -/
inductive History (p : Term) (n b : Nat) : Nat → Wd → Term → Prop
 | start {x : Term} {r : Wd} : Rep RightQ n p r x → History p n b 0 r x
 | hit {x q h z y : Term} {r w : Wd} {j m : Nat} :
     History p n b j r x → Rep RightQ m (back q x h z) w y → m ≤ b →
     History p n b (j+1) (w++r) y

theorem permanent (s : History p n b k r x) : Rep RightQ (n+k*(17+b)) p r x := by
  induction s with
  | start h => simpa
  | hit _ d e ih =>
    rw [Nat.succ_mul]
    exact (commit ih d).up (by omega)
#print axioms Segment.run
#print axioms Segment.frame
#print axioms reachRules
#print axioms capEnd
#print axioms finishHit
#print axioms finishMiss
#print axioms permanent
end BinaryRoute
