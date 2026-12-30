import RelayCompile

/- Transfer of Lock's stability argument to the natural-number markers.
   Only field-wise reductions are allowed on a detached list. -/
namespace Relay.Markers
open Bare Bare.Tree LeftmostH Free OutputGuard ReadoutH Boot
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {a b c t : Tree}

def safe : Tree → Prop
 | S => True
 | app x y => safe x ∧ safe y ∧ (y=S → ar x < 2 ∨ x=F) ∧ (∀ i : Nat, y=key i → x=S)
theorem closed (e : Step a b) (h : safe a) : safe b := by
 induction e with
 | here f g x =>
   have p : ∀ i : Nat, x ≠ key i := by
     intro i u; cases h.2.2.2 i u
   by_cases j : x = S
   · subst x
     rcases h.2.2.1 rfl with u|u
     · simp [ar] at u
     · cases u; simp [safe,ar,key]
   · refine ⟨⟨h.1.1.2.1,h.2.1,fun v => (j v).elim,fun i v => (p i v).elim⟩,
       ⟨h.1.2.1,h.2.1,fun v => (j v).elim,fun i v => (p i v).elim⟩,by simp,?_⟩
     intro i v; unfold key at v; cases v; contradiction
 | left _ e ih =>
   refine ⟨ih h.1,h.2.1,fun v => ?_,fun i v => ?_⟩
   · rcases h.2.2.1 v with u|u
     · left; rwa [deficient e (by omega)]
     · subst_vars; exact ((Lock.two Lock.leaf).1 _ e).elim
   · have := h.2.2.2 i v; subst_vars; cases e
 | right _ e ih =>
   exact ⟨h.1,ih h.2.1,fun v => (by subst_vars; cases e),
     fun i v => by subst_vars; exact ((Boot.rigid i).2 _ e).elim⟩
def plain : Tree → Prop
 | S => True
 | app x _ => ∀ i : Nat, x ≠ marker i
theorem keep (e : Step a b) (h : safe a) (p : plain a) : plain b := by
 cases e with
 | here f g x =>
   intro i v
   unfold marker at v
   cases v
   cases h.2.2.2 i rfl
 | left _ e => intro i v; subst_vars; exact (Lock.one (Boot.rigid i)).2 _ e
 | right => exact p
theorem forever (e : Path a b) (h : safe a) (p : plain a) : plain b := by
 induction e with
 | nil => exact p
 | more e _ ih => exact ih (closed e h) (keep e h p)

theorem distinct {i j : Nat} : marker i = marker j ↔ i = j := by
  have towerEq {m n} (h : tower m = tower n) : m=n := by
    induction m generalizing n with
    | zero => cases n with
      | zero => rfl
      | succ => cases h
    | succ m ih => cases n with
      | zero => cases h
      | succ n => exact congrArg Nat.succ (ih (app.inj h).2)
  constructor
  · intro e
    exact Nat.add_left_cancel (towerEq (m:=25+i) (n:=25+j)
      (app.inj (app.inj (app.inj (app.inj (app.inj e).2).1).2).1).2)
  · exact congrArg marker

/-- The path right, left, right must end at an application.
    No extra leaf test at the left of the second application. -/
def positive (j : Nat) : Tree → Bool
  | app k (app _ (app (app _ (app _ _)) _)) => decide (k = marker j)
  | _ => false

theorem ignore (j : Nat) (p : plain a) : positive j a = false := by
  unfold positive
  split
  · exact decide_eq_false (p j)
  · rfl

theorem stiff (i : Nat) (p : Path (key i) t) : t=key i := by
  cases p with
  | nil => rfl
  | more e => exact ((Boot.rigid i).1 _ e).elim

theorem good (i j : Nat) (y k z : Tree) (p : Path (tail i (hit y k z)) t) :
    positive j t = decide (i=j) := by
  obtain ⟨a,x,rfl,h,g⟩ := Shield.pair p
  rw [stiff i h]
  obtain ⟨u,v,rfl,_,f⟩ := Shield.pair g
  obtain ⟨q,r,rfl,e,_⟩ := Shield.pair f
  cases q with
  | S => cases reflex e rfl
  | app =>
    change decide (marker i = marker j) = _
    simp only [distinct]

theorem bad (i j : Nat) (y z : Tree) (p : Path (tail i (miss y z)) t) :
    positive j t = false := by
  obtain ⟨a,x,rfl,h,g⟩ := Shield.pair p
  rw [stiff i h]
  obtain ⟨u,v,rfl,_,f⟩ := Shield.pair g
  obtain ⟨q,r,rfl,e,_⟩ := Shield.pair f
  rw [Shield.fixed e]
  rfl

def note (a : Tree) := Compile.marks.find? (fun i => positive i a)
theorem exactNote (i : Nat) (h : i ∈ Compile.marks) (y k z : Tree)
    (p : Path (tail i (hit y k z)) t) : note t = some i := by
  unfold note
  simp only [good i _ y k z p]
  suffices ∀ l : List Nat, i ∈ l → l.find? (fun j => decide (i=j)) = some i from
    this _ h
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases v : i = a
    · simp [v]
    · simpa [v] using ih

theorem none {a : Tree} (h : ∀ j, positive j a = false) : note a = .none := by
  simp [note,h]

def read (r : List Tree) := (r.flatMap (fun x => (note x).toList)).reverse
inductive Detached : List Tree → List Nat → Prop where
  | nil : Detached [] []
  | live {r w} (i y k z) : i ∈ Compile.marks → Detached r w →
      Detached (tail i (hit y k z)::r) (w++[i])
  | skip {r w} (i y z) : Detached r w → Detached (tail i (miss y z)::r) w
  | admin {r w} (a) : safe a → plain a → Detached r w → Detached (a::r) w

theorem stable {r l w} (h : Detached r w) (g : Rel r l) : read l = w := by
  induction h generalizing l with
  | nil => cases g; rfl
  | live i y k z m _ ih =>
    cases g with
    | cons p g => simpa [read,exactNote i m y k z p] using congrArg (fun x => x++[i]) (ih g)
  | skip i y z _ ih =>
    cases g with
    | cons p g => simpa [read,none (fun j => bad i j y z p)] using ih g
  | admin a s q _ ih =>
    cases g with
    | cons p g => simpa [read,none (fun j => ignore j (forever p s q))] using ih g

#print axioms Relay.Markers.closed
#print axioms Relay.Markers.forever
#print axioms Relay.Markers.distinct
#print axioms Relay.Markers.good
#print axioms Relay.Markers.bad
#print axioms Relay.Markers.exactNote
#print axioms Relay.Markers.stable
end Relay.Markers
