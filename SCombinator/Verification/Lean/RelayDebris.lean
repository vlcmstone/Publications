import RelayDetach

/- Check the roots of the discarded fields in the open reduction itself.
   The short-key invariant alone says nothing about long-key equality. -/
namespace Relay.Debris
open Bare Bare.Tree Growth Contract
open Drive (Big Full)
open Markers (safe plain)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {x y z : Tree} {v : Env} {n m : Nat} {f g : Form} {a : Rule}

def Clear (x : Tree) := (∀ i, x ≠ Boot.marker i) ∧ (∀ i, x ≠ Boot.key i)
def Cargo (x : Tree) := Big x ∧ Clear x
theorem cargo {h t : Tree} (b : Big (h ⊛ t)) (u : h ≠ S) (d : t ≠ S) :
    Cargo (h ⊛ t) := ⟨b,fun _ e => u (app.inj e).1,fun _ e => d (app.inj e).2⟩
def cleanSlot : Slot → Bool
  | .x | .y | .z => true
  | _ => false
def Params (v : Env) := Full v ∧ ∀ j, cleanSlot j = true → Clear (v j)

def short : Form → Bool
  | .atom | .pair _ .atom (.pair _ .atom _) => true
  | _ => false
def noKey : Form → Bool
  | .atom => true
  | .hole j => cleanSlot j
  | .pair _ x y => !Drive.leaf y || short x

theorem notLeaf (p : Params v) (e : Drive.leaf f = false) : erase v f ≠ S := by
  cases f with
  | atom => contradiction
  | hole j => exact (p.1 j).2
  | pair => simp [erase]

theorem key (p : Params v) (h : noKey f = true) (i : Nat) : erase v f ≠ Boot.key i := by
  cases f with
  | atom => simp [erase,Boot.key]
  | hole j => exact (p.2 j h).2 i
  | pair m f g =>
    intro e
    obtain ⟨l,r⟩ := app.inj e
    rw [noKey,Bool.or_eq_true,Bool.not_eq_true'] at h
    rcases h with k|k
    · exact notLeaf p k r
    · unfold short at k
      split at k <;> first | contradiction | (simp [erase] at l)

def noMark : Form → Bool
  | .atom => true
  | .hole j => cleanSlot j
  | .pair _ x y => !Drive.leaf x || noKey y
theorem mark (p : Params v) (h : noMark f = true) (i : Nat) : erase v f ≠ Boot.marker i := by
  cases f with
  | atom => simp [erase,Boot.marker]
  | hole j => exact (p.2 j h).1 i
  | pair m f g =>
    intro e
    obtain ⟨l,r⟩ := app.inj e
    rw [noMark,Bool.or_eq_true,Bool.not_eq_true'] at h
    exact h.elim (fun k => notLeaf p k l) (fun k => key p k i r)

def test : Form → Bool
  | .atom => true
  | .hole _ => false
  | .pair _ f _ => noMark f
theorem quiet (p : Params v) (h : test f = true) : plain (erase v f) := by
  cases f with
  | atom => trivial
  | hole => contradiction
  | pair _ f _ => exact mark (f:=f) p h

def valid : Nat → Form → Bool
  | 0,_ => true
  | n+1,.pair _ x y => test y && Drive.nice y && valid n x
  | _,_ => false
def verify (a : Rule) : Bool :=
  match play a.steps 1 (Relay.mark a.input) with
  | none => false
  | some (t,_) => valid a.extra t

def Silent (l : List Tree) := ∀ t ∈ l, Well.OK t ∧ plain t
theorem cut (p : Params v) (q : takePrefix n f = some g) (d : valid n f = true) :
    ∃ r, Silent r ∧ erase v f = chain (erase v g) r := by
  induction n generalizing f with
  | zero => cases q; exact ⟨[],by simp [Silent],rfl⟩
  | succ n ih =>
    cases f with
    | atom | hole => contradiction
    | pair m f x =>
      obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp d
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨r,c,u⟩ := ih (f:=f) q k
      refine ⟨r++[erase v x],?_,by rw [erase,u,← Growth.cat]; rfl⟩
      intro t e
      rcases List.mem_append.mp e with l|l
      · exact c t l
      · obtain rfl := List.mem_singleton.mp l
        exact ⟨Drive.niceOK p.1 b,quiet p a⟩

def Moves (n : Nat) (x y : Tree) := ∃ l, Silent l ∧ LargePath 2 n x (chain y l)
def Runs (x y : Tree) := ∃ n, Moves n x y

theorem certified (h : RuleValid a) (d : verify a = true) (w : Params v) :
    Moves a.steps (erase v a.input) (erase v a.output) := by
  unfold RuleValid report at h
  unfold verify at d
  cases e : play a.steps 1 (Relay.mark a.input) with
  | none => rw [e] at h; contradiction
  | some z =>
    obtain ⟨f,l⟩ := z
    rw [e] at d h
    cases q : takePrefix a.extra f with
    | none => simp [q] at h
    | some g =>
      change (takePrefix a.extra f).bind (fun p => if checkRoots a.watch p && l.all guarded then
        some (clean p) else none) = some a.output at h
      rw [q,Option.bind_some] at h
      split at h
      · rename_i k
        obtain ⟨_,b⟩ := Bool.and_eq_true_iff.mp k
        obtain ⟨t,c,u⟩ := cut w q d
        obtain ⟨len,run⟩ := playSound e v
        rw [markErase,u,← cleanErase v g,Option.some.inj h] at run
        refine ⟨t,c,?_⟩
        rw [← len,← List.length_map (f:=erase v)]
        apply run.grow
        intro j r
        obtain ⟨i,m,rfl⟩ := List.mem_map.mp r
        exact large ⟨(w.1 .x).2,(w.1 .y).2⟩ (List.all_eq_true.mp b i m)
      · contradiction

theorem all : Table.rules.all verify = true := by rfl

#print axioms Relay.Debris.key
#print axioms Relay.Debris.mark
#print axioms Relay.Debris.quiet
#print axioms Relay.Debris.cut
#print axioms Relay.Debris.certified
#print axioms Relay.Debris.all
end Relay.Debris
