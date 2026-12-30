import RelayMirror

/- A step inside an uncoloured zone may have been paid in advance.
   Every step at a common root creates three new common applications. -/
namespace Relay.Fresh
open Bare Bare.Tree Free Contract
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Env} {t u a b f x z : Form} {y d e j : Tree} {i n : Nat} {m l : List Nat}

def Pay (y d : Tree) := d=y ∨ H y=some d
theorem Pay.path (p : Pay y d) : Path y d := by
  rcases p with rfl|e
  · exact .nil _
  · exact .more (headStep e) (.nil _)

theorem Pay.extra (p : Pay y d) (j : Tree) : Pay (app y j) (app d j) := by
  rcases p with rfl|e
  · exact .inl rfl
  · exact .inr (Growth.delta e [j]).1

theorem localMirror (p : Mirror v f y) (q : Mirror v x d)
    (k : localStep i m f x=some (u,z)) :
    ∃ r, H (app y d)=some r ∧ Mirror v u r := by
  unfold localStep at k
  split at k
  · cases k
    obtain ⟨_,_,rfl,s,t⟩ := double p
    exact ⟨_,rfl,.link _ (.link _ s q) (.link _ t q)⟩
  · contradiction

theorem Mirror.step (p : Mirror v t y) (k : tick i t=some (u,z)) :
    ∃ r, Pay y r ∧ Mirror v u r := by
  induction p generalizing u with
  | zone c h =>
    have g := blankTick c k
    rcases Projection.step (Projection.Zone.copy .self h) (tickSound k v).1 with l|⟨_,e,g'⟩
    · exact ⟨_,.inl rfl,.zone g l.path⟩
    · exact ⟨_,.inr e,.zone g g'.path⟩
  | @link a b y d m p q ih _ =>
    rw [tick] at k
    cases e : localStep i m a b with
    | some j =>
      rw [e] at k; cases k
      obtain ⟨_,s,t⟩ := localMirror p q e
      exact ⟨_,.inr s,t⟩
    | none =>
      rw [e] at k
      cases h : tick i a with
      | none => rw [h] at k; contradiction
      | some r =>
        obtain ⟨t,w⟩ := r
        rw [h] at k;cases k
        obtain ⟨_,s,b⟩ := ih h
        exact ⟨_,s.extra d,.link m b q⟩

theorem Mirror.project {w : List Form} (p : Mirror v t y) (k : play n i t=some (u,w)) :
    ∃ j d, j≤n ∧ orbit y j=some d ∧ Mirror v u d := by
  induction n generalizing i y t w with
  | zero =>
    rw [play] at k; cases k
    exact ⟨0,_,Nat.le_refl _,rfl,p⟩
  | succ n ih =>
    rw [play] at k
    cases e : tick i t with
    | none => rw [e] at k; contradiction
    | some j =>
      obtain ⟨a,b⟩ := j
      rw [e] at k
      cases h : play n (i+1) a with
      | none => simp [h] at k
      | some j =>
        obtain ⟨q,r⟩ := j
        simp [h] at k
        obtain ⟨rfl,rfl⟩ := k
        obtain ⟨_,s,b⟩ := p.step e
        obtain ⟨j,d,len,o,g⟩ := ih b h
        rcases s with rfl|s
        · exact ⟨j,d,by omega,o,g⟩
        · exact ⟨j+1,d,by omega,by rw [Free.shift s];exact o,g⟩

#print axioms Relay.Fresh.localMirror
#print axioms Relay.Fresh.Mirror.step
#print axioms Relay.Fresh.Mirror.project
end Relay.Fresh
