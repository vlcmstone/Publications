import F50Ink

/- Local injectivity of colors on the two arms jointly. The list
   of residual colors of the entire result may have repetitions. -/
namespace Fixed50.Residue
open Bare Bare.Tree Relay Free
open Relay.Markers (note)
open Relay.Look (arms)
open Relay.Early (Seek Clear Good)
open LeftmostH (ar)
open Fixed50.Cube (Mask)
open Fixed50.Backwards (Kept)
open Contract (chain)
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {x y a b : Tree} {d e : List Nat} {f g : Mask → Tree}

theorem skip (a : Tree) (h : note b≠some 8) :
    (Relay.Look.scan (app a b)).2=(Relay.Look.scan a).2 := by
  rw [Relay.Look.scan]
  cases k : note b with
  | none => rfl
  | some i =>
    have u : i≠8 := fun e => h (k.trans (congrArg some e))
    simp [u]

theorem width (r : (Relay.Look.scan x).2=some a) : ar a < ar x := by
  induction x with
  | S => contradiction
  | app x y ih _ =>
    by_cases h : note y=some 8
    · simp [Relay.Look.scan,h] at r
      subst a
      rw [ar]; omega
    · rw [skip _ h] at r
      have := ih r
      rw [ar]; omega

theorem ordered (h : arms (Relay.Look.scan x).2=some (a,b)) :
    (Relay.Look.scan x).2=some (app a b) ∧ 3≤ar a := by
  unfold arms at h
  split at h
  · rename_i l r k
    split at h
    · cases h;exact ⟨k,by assumption⟩
    · contradiction
  · contradiction

theorem tailOne {r s : List Tree} (v : Rel r s) (p : Path a b) : Rel (r++[a]) (s++[b]) := by
  induction v with
  | nil => exact .cons p .nil
  | cons j _ ih => exact .cons j ih

def Split (x : Tree) (t : Mask → Tree) (a b : Tree) :=
  ∃ (l r : Mask → Tree) (p q : List Nat) (u : List Tree) (s : Mask → List Tree),
    Ink a l p ∧ Ink b r q ∧ (p++q).Nodup ∧
    x=chain (app a b) u ∧ ∀ m, Rel u (s m) ∧ t m = chain (app (l m) (r m)) (s m)

theorem split (p : Ink x f d) (k : (Relay.Look.scan x).2=some (app a b)) (h : 3≤ar a) :
    Split x f a b := by
  induction p with
  | leaf => contradiction
  | coin =>
    have w := width k
    simp [ar] at w
    omega
  | @fork x y u v s t left right localOK ih _ =>
    by_cases n : note y=some 8
    · simp [Relay.Look.scan,n] at k
      subst x
      have nd := (List.nodup_append.mp (localOK ⟨a,b,y,rfl,h,n⟩)).1
      cases left with
      | coin => simp [ar] at h
      | @fork _ _ l r i j g q _ =>
        exact ⟨l,r,i,j,[y],fun m => [v m],g,q,nd,rfl,fun m => ⟨.cons (right.path m) .nil,rfl⟩⟩
    · rw [skip x n] at k
      obtain ⟨l,r,i,j,z,w,g,q,nd,form,c⟩ := ih k
      refine ⟨l,r,i,j,z++[y],fun m => w m ++ [v m],g,q,nd,?_,?_⟩
      · rw [form,← Growth.cat]; rfl
      intro m
      refine ⟨tailOne (c m).1 (right.path m),?_⟩
      change app (u m) (v m) = _
      rw [(c m).2,← Growth.cat]
      rfl

theorem local_colors (p : Unrestricted x f d) (nd : d.Nodup)
    (s : Seek x y) (k : Kept x) (g : Good x) (endOK : ∀ t, Path y t → ¬ Clear t)
    (j : arms (Relay.Look.scan y).2=some (a,b)) :
    ∃ t, (∀ m, Seek (f m) (t m)) ∧ Split y t a b := by
  obtain ⟨t,_,paint,r⟩ := seek s k g (start p nd) endOK
  obtain ⟨u,v⟩ := ordered j
  exact ⟨t,r,split paint u v⟩

/-- A singleton color acts in at most one arm. -/
def one (j : Nat) : Mask := fun i => decide (i=j)

theorem disjoint (p : Ink x f d) (q : Ink y g e) (h : (d++e).Nodup) (j : Nat) :
    f (one j) = x ∨ g (one j) = y := by
  by_cases t : j ∈ d
  · right
    apply q.quiet
    intro i u
    have r : i≠j := Ne.symm ((List.nodup_append.mp h).2.2 _ t _ u)
    simp [one,r]
  · left
    apply p.quiet
    intro i u
    have r : i≠j := fun e => t (e ▸ u)
    simp [one,r]

theorem perArm (p : Ink x f d) (h : d.Nodup) (j : Nat) :
    f (one j)=x ∨ LeftmostH.Step x (f (one j)) := by
  induction p with
  | leaf => exact .inl rfl
  | coin i =>
    by_cases a : i=j
    · right; simp [one,a]; exact .here _ _ _
    · left; simp [one,a]
  | fork p q _ i k =>
    dsimp only
    rcases disjoint p q h j with a|a
    · rw [a]
      rcases k (List.nodup_append.mp h).2.1 with b|b
      · rw [b];exact .inl rfl
      · exact .inr (.right _ b)
    · rw [a]
      rcases i (List.nodup_append.mp h).1 with b|b
      · rw [b];exact .inl rfl
      · exact .inr (.left _ b)

#print axioms Fixed50.Residue.width
#print axioms Fixed50.Residue.split
#print axioms Fixed50.Residue.local_colors
#print axioms Fixed50.Residue.disjoint
#print axioms Fixed50.Residue.perArm
end Fixed50.Residue
