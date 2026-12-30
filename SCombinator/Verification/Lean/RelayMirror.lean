import RelayProjection
import RelayKernel

/- A free path is allowed inside every uncoloured zone. An application
   with a recorded birth must be present on both sides of the diagram. -/
namespace Relay.Fresh
open Bare Bare.Tree Free Contract
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Env} {t u a b f x z : Form} {y d e j : Tree} {i n : Nat} {m l : List Nat}

inductive Mirror (v : Env) : Form → Tree → Prop where
  | zone {t : Form} {y : Tree} : clean t=t → Path (erase v t) y → Mirror v t y
  | link {a b : Form} {y d : Tree} (m : List Nat) : Mirror v a y → Mirror v b d →
      Mirror v (.pair m a b) (app y d)

theorem Mirror.path (p : Mirror v t y) : Path (erase v t) y := by
  induction p with
  | zone _ h => exact h
  | link _ _ _ a b => exact a.pair b

theorem plain (p : clean (.pair m a b)=.pair m a b) : m=[] ∧ clean a=a ∧ clean b=b := by
  rw [clean] at p
  obtain ⟨q,h,k⟩ := Form.pair.inj p
  exact ⟨q.symm,h,k⟩

theorem noLabel (p : clean t=t) : alive t=false := by
  cases t with
  | atom | hole => rfl
  | pair => rw [(plain p).1];rfl

theorem Mirror.peel (p : Mirror v (.pair m a b) y) (k : alive (.pair m a b)=true) :
    ∃ r s, y=app r s ∧ Mirror v a r ∧ Mirror v b s := by
  cases p with
  | zone h => rw [noLabel h] at k; contradiction
  | link _ r s => exact ⟨_,_,rfl,r,s⟩

theorem single (p : Mirror v (.pair m .atom a) y) :
    ∃ r, y=app S r ∧ Mirror v a r := by
  cases p with
  | link _ h g =>
    have f := h.path
    change Path S _ at f
    cases f with
    | nil => exact ⟨_,rfl,g⟩
    | more s => cases s
  | zone c h =>
    rcases Cone.splitPath h with u|⟨_,k,_⟩
    · have eq : chain S (args y [])=y := Contract.build y []
      generalize args y []=r at u eq
      change Rel [erase v a] r at u
      cases u with
      | cons j f =>
        cases f
        exact ⟨_,eq.symm,.zone (plain c).2.2 j⟩
    · contradiction

theorem double (p : Mirror v (.pair m (.pair l .atom a) b) y) :
    ∃ r s, y=app (app S r) s ∧ Mirror v a r ∧ Mirror v b s := by
  cases p with
  | link _ h g =>
    obtain ⟨_,rfl,d⟩ := single h
    exact ⟨_,_,rfl,d,g⟩
  | zone c h =>
    rcases Cone.splitPath h with u|⟨_,k,_⟩
    · have eq : chain S (args y [])=y := Contract.build y []
      generalize args y []=r at u eq
      change Rel [erase v a,erase v b] r at u
      cases u with
      | cons j f =>
        cases f with
        | cons d f =>
          cases f
          exact ⟨_,_,eq.symm,.zone (plain (plain c).2.1).2.2 j,.zone (plain c).2.2 d⟩
    · contradiction

theorem blankLocal {f : Form} (c : clean (.pair m f x)=.pair m f x)
    (k : localStep i m f x=some (u,z)) : clean u=u := by
  unfold localStep at k
  split at k
  · cases k
    obtain ⟨rfl,g,h⟩ := plain c
    have d := (plain (plain g).2.1).2.2
    have e := (plain g).2.2
    simp [spawn,clean,d,e,h]
  · contradiction

theorem blankTick (c : clean t=t) (k : tick i t=some (u,z)) : clean u=u := by
  induction t generalizing u with
  | atom | hole => contradiction
  | pair m f x ih _ =>
    rw [tick] at k
    cases e : localStep i m f x with
    | some j =>
      rw [e] at k;cases k; exact blankLocal c e
    | none =>
      rw [e] at k
      cases h : tick i f with
      | none => rw [h] at k; contradiction
      | some r =>
        obtain ⟨p,q⟩ := r
        rw [h] at k;cases k
        obtain ⟨a,b,d⟩ := plain c
        rw [clean,a,ih b h,d]

#print axioms Relay.Fresh.Mirror.path
#print axioms Relay.Fresh.Mirror.peel
#print axioms Relay.Fresh.double
#print axioms Relay.Fresh.blankTick
end Relay.Fresh
