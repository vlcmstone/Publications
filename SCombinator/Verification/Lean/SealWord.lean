import Lock
namespace Lock
open Bare Bare.Tree LeftmostH Free OutputGuard ReadoutH
variable {a b c t : Tree}
deriving instance DecidableEq for Bare.Tree
def check : Tree → Option Bool
 | app k (app _ (app (app S (app _ _)) _)) =>
    if k=tag false then some false else if k=tag true then some true else none
 | _ => none
theorem skip (p : plain a) : check a = none := by
 unfold check; split
 · rw [ite_eq_right (p false),ite_eq_right (p true)]
 · rfl
def note (i : Bool) (x : Tree) := app (tag i) x
theorem rigid (i : Bool) (p : Path (key i) t) : t=key i := by
 cases p with
 | nil => rfl
 | more e => exact ((hk i).1 _ e).elim
theorem good (b : Bool) (y k z : Tree) (p : Path (note b (hit y k z)) t) :
 check t = some b := by
 obtain ⟨a,x,rfl,h,g⟩ := Shield.pair p
 rw [rigid b h]
 obtain ⟨u,v,rfl,_,f⟩ := Shield.pair g
 obtain ⟨q,r,rfl,e,_⟩ := Shield.pair f
 cases q with
 | S => cases reflex e rfl
 | app => cases b <;> simp [check,tag,key,core]
theorem bad (b : Bool) (y z : Tree) (p : Path (note b (miss y z)) t) :
 check t = none := by
 obtain ⟨a,x,rfl,h,g⟩ := Shield.pair p
 rw [rigid b h]
 obtain ⟨u,v,rfl,_,f⟩ := Shield.pair g
 obtain ⟨q,r,rfl,e,_⟩ := Shield.pair f
 rw [Shield.fixed e]; cases b <;> rfl
#print axioms good
#print axioms bad
def read (r : List Tree) := (r.flatMap (fun x => (check x).toList)).reverse
inductive Notes : List Tree → List Bool → Prop where
 | nil : Notes [] []
 | live {r w} (b y k z) : Notes r w → Notes (note b (hit y k z)::r) (w++[b])
 | skip {r w} (b y z) : Notes r w → Notes (note b (miss y z)::r) w
 | admin {r w} (a) : (∀ t, Path a t → check t = none) → Notes r w → Notes (a::r) w
theorem stable {r l w} (h : Notes r w) (g : Rel r l) : read l = w := by
 induction h generalizing l with
 | nil => cases g; rfl
 | live b y k z _ ih =>
   cases g with
   | cons p g => simpa [read,good b y k z p] using congrArg (fun x => x++[b]) (ih g)
 | skip b y z _ ih =>
   cases g with
   | cons p g => simpa [read,bad b y z p] using ih g
 | admin a e _ ih =>
   cases g with
   | cons p g => simpa [read,e _ p] using ih g

end Lock
