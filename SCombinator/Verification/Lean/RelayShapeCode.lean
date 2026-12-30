import RelayRadiusIterate

/- A fixed finite dictionary is implemented by a bounded top of the tree.
   The bound is independent of the address automaton and of the source. -/
namespace Relay.ShapeCode
open Bare Bare.Tree
open Markers (note positive)
open Radius (height)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b x y : Tree} {d i : Nat}

def clip : Nat → Tree → Tree
 | 0,_ => S
 | _+1,S => S
 | k+1,app f x => app (clip k f) (clip k x)

theorem clipClip (h : i≤d) (x : Tree) : clip i (clip d x)=clip i x := by
  induction i generalizing d x with
  | zero => rfl
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases x with
      | S => rfl
      | app a b =>
        rw [clip,clip,clip,ih (by omega),ih (by omega)]

theorem identifies (h : height a≤d) (x : Tree) : clip d x=a ↔ x=a := by
  induction a generalizing d x with
  | S =>
    cases d with
    | zero => have := Radius.heightPos S;omega
    | succ => cases x <;> simp [clip]
  | app a b l r =>
    rw [height] at h
    cases d with
    | zero => omega
    | succ d =>
      cases x with
      | S => simp [clip]
      | app p q => simp only [clip,Tree.app.injEq,l (d:=d) (by omega),r (d:=d) (by omega)]

def cap : List Nat → Nat
 | [] => 5
 | i::s => max (height (Boot.marker i)+1) (cap s)

theorem capFits {s : List Nat} (h : i∈s) : height (Boot.marker i)+1≤cap s := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    rw [cap]
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

def limit := max (cap Compile.marks) (max 5 (height Beacon.flag))

theorem sameTag (a : Tree) (e : 5≤d) (h : height (Boot.marker i)+1 ≤ d) :
    positive i (clip d a)=positive i a := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+5 := ⟨d-5,by omega⟩
  cases a with
  | S => rfl
  | app f x =>
    cases x with
    | S => rfl
    | app _ x =>
      cases x with
      | S => rfl
      | app x _ =>
        cases x with
        | S => rfl
        | app _ x =>
          cases x with
          | S => rfl
          | app =>
            change decide (clip (k+4) f=Boot.marker i) = decide (f=Boot.marker i)
            simp only [identifies (a:=Boot.marker i) (d:=k+4) (by omega)]

theorem sameLetter (a : Tree) : note (clip limit a)=note a := by
  have t {s : List Nat} (h : ∀ i∈s, i∈Compile.marks) :
      s.find? (fun i => positive i (clip limit a))=s.find? (fun i => positive i a) := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      have k := capFits (h i (by simp))
      have e : 5≤limit := by unfold limit;omega
      rw [List.find?_cons,List.find?_cons,sameTag a e (by unfold limit;omega),
         ih (fun i l => h i (List.mem_cons_of_mem _ l))]
  exact t (fun _ h => h)

theorem sameFlag (a : Tree) : clip limit a=Beacon.flag ↔ a=Beacon.flag :=
  identifies (by unfold limit;omega) a

def join (a b : Tree) : Tree := clip limit (app a b)
theorem pair (x y : Tree) : join (clip limit x) (clip limit y) = clip limit (app x y) := by
  have p (d : Nat) : clip d (app (clip d x) (clip d y))=clip d (app x y) := by
    cases d with
    | zero => rfl
    | succ k => rw [clip,clip,clipClip (Nat.le_succ k),clipClip (Nat.le_succ k)]
  exact p limit

#print axioms Relay.ShapeCode.identifies
#print axioms Relay.ShapeCode.sameLetter
#print axioms Relay.ShapeCode.sameFlag
#print axioms Relay.ShapeCode.pair
end Relay.ShapeCode
