import RelayVeil

/- The hypotheses are checked on open rules. If the first field is S,
   placement alone prevents the second field from being a marker. -/
namespace Relay.Veil
open Bare Bare.Tree Contract Growth
open Debris (Params Cargo cargo Silent)
open Drive (Big)
open Placement (Initial)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable {x y z a b : Tree} {n m i : Nat} {v : Env} {f g : Form} {q : Rule}

theorem tested (j : Nat) {a : Rule} (e : Table.rules[j]? = some a)
    (w : a.watch=.call) : audit a=true :=
  List.all_eq_true.mp grid a (List.mem_filter.mpr ⟨List.mem_of_getElem? e,by rw [w]⟩)

theorem localCheck {m x u d} (e : localStep i m f x = some (u,d)) (p : Params v)
    (k : check (.pair m f x)=true) :
    Closed (erase v (.pair m f x)) (erase v u) := by
  unfold localStep at e
  split at e
  · cases e
    rename_i a b t l
    change (Drive.leaf t || Debris.noMark l || tiny l)=true at k
    apply Closed.fire
    simp only [Bool.or_eq_true] at k
    rcases k with (h|h)|h
    · left;cases t <;> first | contradiction | rfl
    · exact .inr (Debris.mark p h)
    · right
      intro j
      unfold tiny at h
      split at h
      · intro w
        cases w
      · contradiction
  · contradiction

theorem tickCheck {u d} (e : tick i f = some (u,d)) (p : Params v)
    (k : check f=true) : Closed (erase v f) (erase v u) := by
  induction f generalizing u with
  | atom | hole => contradiction
  | pair m f x ih _ =>
    rw [tick] at e
    cases b : localStep i m f x with
    | some j =>
      rw [b] at e
      cases e
      exact localCheck b p k
    | none =>
      have t : localStep 0 m f x=none := by
        unfold localStep at b ⊢
        split at b <;> first | contradiction | rfl
      rw [check,t] at k
      rw [b] at e
      cases c : tick i f with
      | none => rw [c] at e; contradiction
      | some z =>
        obtain ⟨r,s⟩ := z
        rw [c] at e
        cases e
        exact .left _ (ih c k)

inductive Steps : Nat → Tree → Tree → Prop where
  | nil (x : Tree) : Steps 0 x x
  | go {x y z : Tree} {n : Nat} : H x=some y → broad 2 x → Closed x y →
      Steps n y z → Steps (n+1) x z

theorem allSteps {t xs} (e : play n i f=some (t,xs)) (p : Params v)
    (k : quiet n i f=true) (d : xs.all guarded=true) :
    Steps n (erase v f) (erase v t) := by
  induction n generalizing f i xs with
  | zero => cases e; exact .nil _
  | succ n ih =>
    rw [play] at e
    cases b : tick i f with
    | none => rw [b] at e; contradiction
    | some z =>
      obtain ⟨l,y⟩ := z
      rw [b] at e
      cases c : play n (i+1) l with
      | none => simp [c] at e
      | some z =>
        obtain ⟨t',s⟩ := z
        simp [c] at e
        obtain ⟨rfl,rfl⟩ := e
        simp only [quiet,b,Bool.and_eq_true] at k
        simp only [List.all_cons,Bool.and_eq_true] at d
        obtain ⟨step,dup⟩ := tickSound b v
        refine .go step ?_ (tickCheck b p k.1) (ih c k.2 d.2)
        rw [broad,dup]
        exact large ⟨(p.1 .x).2,(p.1 .y).2⟩ d.1

def Moves (n : Nat) (x y : Tree) := ∃ l, Silent l ∧ Steps n x (chain y l)
def Runs (x y : Tree) := ∃ n, Moves n x y

theorem certified (h : RuleValid q) (d : Debris.verify q = true) (w : Params v)
    (k : audit q=true) : Moves q.steps (erase v q.input) (erase v q.output) := by
  unfold RuleValid report at h
  unfold Debris.verify at d
  cases e : play q.steps 1 (mark q.input) with
  | none => rw [e] at h; contradiction
  | some z =>
    obtain ⟨f,l⟩ := z
    rw [e] at d h
    cases t : takePrefix q.extra f with
    | none => simp [t] at h
    | some g =>
      change (takePrefix q.extra f).bind (fun p => if checkRoots q.watch p && l.all guarded then
        some (clean p) else none) = some q.output at h
      rw [t,Option.bind_some] at h
      split at h
      · rename_i r
        obtain ⟨_,b⟩ := Bool.and_eq_true_iff.mp r
        obtain ⟨u,c,p⟩ := Debris.cut w t d
        have run := allSteps e w k b
        rw [markErase,p,← cleanErase v g,Option.some.inj h] at run
        exact ⟨u,c,run⟩
      · contradiction

#print axioms Relay.Veil.tested
#print axioms Relay.Veil.localCheck
#print axioms Relay.Veil.tickCheck
#print axioms Relay.Veil.allSteps
#print axioms Relay.Veil.certified
end Relay.Veil
