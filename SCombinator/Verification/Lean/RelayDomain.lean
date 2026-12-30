import RelayAddress

/- An address is a list of independent choices. No result can exist
   strictly below a missing action. A finite request is a rooted,
   prefix-closed predicate with a strict length bound. -/
namespace Relay.Forest
open Bare Bare.Tree Service Canopy
open Contract (chain)
open Look (Hinge spot walk arms scan)
open Blocks (Version)
open Search (Bits)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y a b : Tree} {i : Bool} {l r : Shape}

abbrev Mask := Bits → Bool
def Closed (P : Mask) := ∀ a b, P (a++b)=true → P a=true
def Bound (P : Mask) (k : Nat) := ∀ a, P a=true → a.length < k
def Request (P : Mask) := P []=true ∧ Closed P ∧ ∃ k, Bound P k
def Includes (P Q : Mask) := ∀ a, P a=true → Q a=true

def has : Shape → Mask
  | .leaf => fun _ => false
  | .fork l r => fun s =>
    match s with
    | [] => true
    | i::t => bif i then has r t else has l t

def box (P : Mask) : Nat → Shape
  | 0 => .leaf
  | k+1 => bif P [] then .fork (box (fun t => P (false::t)) k) (box (fun t => P (true::t)) k)
            else .leaf

theorem filled {k} {P : Mask} (h : Closed P) (d : Bound P k) : has (box P k)=P := by
  induction k generalizing P with
  | zero =>
    funext a
    cases e : P a
    · rfl
    · have := d _ e; omega
  | succ k ih =>
    rw [box]
    cases e : P [] with
    | false =>
      funext a
      cases f : P a
      · rfl
      · have z := h [] a f; rw [e] at z; contradiction
    | true =>
      have branch (i : Bool) : has (box (fun a => P (i::a)) k)=(fun a => P (i::a)) := by
        apply ih
        · exact fun a b => h (i::a) b
        · intro a f
          have j := d (i::a) f
          simpa using j
      funext a
      cases a with
      | nil => exact e.symm
      | cons i a =>
        cases i
        · exact congrFun (branch false) a
        · exact congrFun (branch true) a

theorem shapes {P : Mask} (h : Request P) : ∃ l r, has (.fork l r)=P := by
  obtain ⟨e,g,k,w⟩ := h
  have t := filled g w
  generalize box P k = q at t
  cases q with
  | leaf => have := (congrFun t []).trans e; contradiction
  | fork l r => exact ⟨_,_,t⟩

theorem inclusion {a b} (e : Includes (has a) (has b)) : Extends a b := by
  induction a generalizing b with
  | leaf => exact .leaf _
  | fork x y hx hy =>
    cases b with
    | leaf => have q := e [] rfl; contradiction
    | fork l r =>
      exact .fork (hx (fun a => e (false::a))) (hy (fun a => e (true::a)))

def source (M : ROM.Machine n) : Bits → Tape.Cfg n → Option (Look.Label n)
  | [],c => some (c,none)
  | i::s,c =>
    match M i c.q c.a with
    | none => match s with
      | [] => some (c,some (LogProof.readTape (c.a::c.right)))
      | _::_ => none
    | some (z,w,d) => source M s (Tape.move c z w d)

theorem restrict (M : ROM.Machine n) (s : Bits) (l r : Shape) (c : Tape.Cfg n) :
    view M s l r c = (bif has (.fork l r) s then source M s c else none) := by
  induction s generalizing l r c with
  | nil => rfl
  | cons i s ih =>
    have sel : has (.fork l r) (i::s) = has (bif i then r else l) s := by cases i <;> rfl
    rw [view,source.eq_def,sel]
    generalize (bif i then r else l) = q
    cases q with
    | leaf => rfl
    | fork a b =>
      dsimp only
      cases e : M i c.q c.a with
      | none =>
        cases s with
        | nil => rfl
        | cons j s =>
          simp [Look.terminal]
      | some z =>
        obtain ⟨z,w,d⟩ := z
        exact ih a b _

#print axioms Relay.Forest.filled
#print axioms Relay.Forest.shapes
#print axioms Relay.Forest.inclusion
#print axioms Relay.Forest.restrict
end Relay.Forest
