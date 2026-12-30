import RelayStart
import RelayRules

namespace Relay.Drive
open Bare Bare.Tree Growth Contract
open Well (OK All)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {x y z : Tree} {v : Env} {n m : Nat} {f g : Form} {a : Rule}

/-- Every slot used as a parameter in a phase law is a nonleaf. -/
def Big (x : Tree) := OK x ∧ x ≠ S
def Full (v : Env) := ∀ i, Big (v i)
def Last (f : Form) : Bool :=
  match f with
  | .atom => true
  | .pair _ .atom _ => true
  | .pair _ (.pair _ .atom (.pair _ .atom .atom)) .atom => true
  | _ => false
theorem last {f : Form} (h : Last f = true) (v : Env) (i : Bool) :
    erase v f ≠ Lock.core i := by
  unfold Last at h
  split at h <;> first | contradiction | (cases i <;> simp [erase,Lock.core,OutputGuard.T])
def ending : Form → Bool
  | .atom => true
  | .pair _ .atom x => Last x
  | _ => false
theorem endOK (h : ending f = true) (p : OK (erase v f)) : OK (app (erase v f) S) := by
  cases f with
  | atom => exact Well.tee
  | hole => contradiction
  | pair m x y =>
    cases x with
    | atom =>
      have j : ∀ i, erase v y ≠ Lock.core i := last h v
      refine ⟨Lock.push p.1 Lock.init (by simp [erase,LeftmostH.ar]) ?_,
        p.2,Well.atom.2,fun _ => Or.inl (by simp [erase,LeftmostH.ar])⟩
      intro i e
      exact j i (app.inj (app.inj e).1).2
    | hole | pair => contradiction

def leaf : Form → Bool
  | .atom => true
  | _ => false
def nice : Form → Bool
  | .atom | .hole _ => true
  | .pair _ x y => nice x && nice y && (!leaf y || ending x)
theorem niceOK (w : Full v) (h : nice f = true) : OK (erase v f) := by
  induction f with
  | atom => exact Well.atom
  | hole i => exact (w i).1
  | pair m x y a b =>
    rw [nice] at h
    obtain ⟨k,j⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp k
    have u := a d
    have t := b e
    cases y with
    | atom => exact endOK (by simpa [leaf] using j) u
    | hole i => exact Well.appOK u t (w i).2
    | pair => exact Well.appOK u t (by simp [erase])

def safeTail : Nat → Form → Bool
  | 0,_ => true
  | n+1,.pair _ x y => nice y && safeTail n x
  | _,_ => false
def verify (r : Rule) : Bool :=
  match play r.steps 1 (mark r.input) with
  | none => false
  | some (t,_) => safeTail r.extra t
theorem splitTail (w : Full v) (q : takePrefix n f = some g) (d : safeTail n f = true) :
    ∃ r, All r ∧ erase v f = chain (erase v g) r := by
  induction n generalizing f with
  | zero => cases q; exact ⟨[],Well.empty,rfl⟩
  | succ n ih =>
    cases f with
    | atom | hole => contradiction
    | pair m f x =>
      obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp d
      obtain ⟨r,b,u⟩ := ih (f:=f) q k
      exact ⟨r++[erase v x],Well.cat.mpr ⟨b,Well.cons.mpr ⟨niceOK w h,Well.empty⟩⟩,
        by rw [erase,u,← Growth.cat]; rfl⟩

/-- Suffixes are part of the target. Each is protected against arbitrary
    internal reduction. The right to append further arguments is explicit. -/
def Moves (n : Nat) (x y : Tree) := ∃ l, All l ∧ LargePath 2 n x (chain y l)
def Runs (x y : Tree) := ∃ n, Moves n x y
theorem certified (h : RuleValid a) (d : verify a = true) (w : Full v) :
    Moves a.steps (erase v a.input) (erase v a.output) := by
  unfold RuleValid report at h
  unfold verify at d
  cases e : play a.steps 1 (mark a.input) with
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
        obtain ⟨t,c,u⟩ := splitTail w q d
        obtain ⟨len,run⟩ := playSound e v
        rw [markErase,u,← cleanErase v g,Option.some.inj h] at run
        refine ⟨t,c,?_⟩
        rw [← len,← List.length_map (f:=erase v)]
        apply run.grow
        intro j r
        obtain ⟨i,m,rfl⟩ := List.mem_map.mp r
        exact large ⟨(w .x).2,(w .y).2⟩ (List.all_eq_true.mp b i m)
      · contradiction

theorem append (h : LargePath 2 n x y) (l : List Tree) :
    LargePath 2 n (chain x l) (chain y l) := by
  induction h with
  | nil => exact .nil _
  | go e k _ ih =>
    obtain ⟨a,b,_⟩ := delta e l
    exact .go a (by unfold broad; rw [b]; exact k) ih
theorem comp (h : LargePath 2 n x y) (g : LargePath 2 m y z) :
    LargePath 2 (n+m) x z := by
  induction h with
  | nil => simpa
  | go e b _ ih => rw [Nat.succ_add]; exact .go e b (ih g)
theorem Moves.thenDo (h : Moves n x y) (g : Moves m y z) : Moves (n+m) x z := by
  obtain ⟨l,c,t⟩ := h
  obtain ⟨r,d,u⟩ := g
  exact ⟨r++l,Well.cat.mpr ⟨d,c⟩,by rw [← Growth.cat]; exact comp t (append u l)⟩
theorem Runs.refl (x : Tree) : Runs x x := ⟨0,[],Well.empty,.nil _⟩
theorem Runs.trans (h : Runs x y) (g : Runs y z) : Runs x z := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := g
  exact ⟨_,i.thenDo j⟩
theorem surround {l r b} (d : All l) (e : Beacon.Notes r b) : Beacon.Notes (l++r) b := by
  induction l with
  | nil => exact e
  | cons a t ih =>
    obtain ⟨p,q⟩ := Well.cons.mp d
    exact Beacon.Notes.admin _ p.1 (ih q)
theorem Moves.applyTo {l b} (h : Moves n x y) (e : Beacon.Notes l b) :
    ∃ r, Beacon.Notes r b ∧ LargePath 2 n (chain x l) (chain y r) := by
  obtain ⟨r,p,t⟩ := h
  exact ⟨r++l,surround p e,by rw [← Growth.cat]; exact append t l⟩

#print axioms Relay.Drive.niceOK
#print axioms Relay.Drive.splitTail
#print axioms Relay.Drive.certified
#print axioms Relay.Drive.Moves.thenDo
#print axioms Relay.Drive.Moves.applyTo
end Relay.Drive
