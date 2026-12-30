import F50Blanks
import F50Safety

/- One description for both kinds of packets. The command can be called
   without dropping the gate or after removing it. In the first mode the
   left continuation is arbitrary. In the second the packet pays itself. -/
namespace Fixed50.Reserves
open Bare Bare.Tree Relay Input Physical Boundaries
open Machine (Eval Large)
open Segment (Seg)
open Digits (Skip)
open Drive (Big)
open Packets (a b Packet)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x : Tree} {w l r o : List Tree} {d : Bool} {n i : Nat}

def costIn (e : Edit) := if pushed e then 6 else 1
def written (e : Edit) : List Tree :=
  A :: match e with
  | .old u => Access.pushedWord .balanced u
  | .two => []

theorem widthIn (e : Edit) : Skip (written e) (costIn e) := by
  cases e with
  | two => exact Bottom.spare
  | old e =>
    cases e with
    | low => exact Digits.skipBoth Bottom.spare (Digits.skipDigit .balanced false)
    | high => exact Digits.skipBoth Bottom.spare (Digits.skipDigit .balanced true)
    | keep | pop => exact Bottom.spare

theorem emit (e : Edit) (h : Eval A l (written e ++ r) d o) :
    Eval (emitter e) l r d o := by
  have g : Eval A (emitter e :: l) r d o := by
    cases e with
    | old z => exact Access.echo .balanced z l r h
    | two => exact Access.echo .balanced .keep l r h
  cases g with
  | left g => exact g

theorem change (e : Edit) : changeAt e = b (pay e) ++ [emitter e] := by
  cases e with
  | old u => cases u <;> rfl
  | two => rfl

theorem taxes (e : Edit) : 0 < pay e := by
  cases e with
  | old u => cases u <;> decide
  | two => decide

theorem payB (n : Nat) (h : Eval B l r d o) : Eval B l (b n ++ r) d o := by
  induction n with
  | zero => exact h
  | succ n ih => rw [b,List.replicate_succ]; exact .right ih

theorem lookB (n : Nat) (k : 0<n) (h : Eval B l r d o) :
    Eval B l (G::(b n ++ r)) d o := by
  cases n with
  | zero => omega
  | succ n =>
    rw [b,List.replicate_succ]
    exact .right (.peek (.right (payB n h)))

theorem lookA (n : Nat) (k : 0<n) (h : Eval A l r d o) :
    Eval G (b n ++ l) (a n ++ r) d o := by
  have f := Hold.repeatA n l r h
  change Eval A (b n ++ l) (a n ++ r) d o at f
  cases n with
  | zero => omega
  | succ n =>
    rw [a,List.replicate_succ] at f ⊢
    exact .peek f

theorem lever (n : Nat) (k : Large w)
    (h : Eval B (b n ++ (w++l)) (w++r) d o) :
    Eval (op B (mass B n ++ w)) l r d o := by
  have f : Large (mass B n) := by
    rw [← Homogeneous.compiled]
    exact Drain.large _
  apply Machine.install (w:=mass B n ++ w) ⟨Well.bb,Bank.Bok⟩
    (fun t m => (List.mem_append.mp m).elim (f t) (k t))
  rw [List.append_assoc,List.append_assoc]
  exact Drain.mass n h

def Call (p : Packet) (tail : List Tree) := b p.pre ++ G::tail
def Valid (p : Packet) (s : Nat) (tail : List Tree) :=
  0 < p.pre ∧
  (∃ g, p.front=g::b s ∧ Seg g [] [] A (Call p tail) []) ∧
  Seg G (tail++b s) (a p.post) A [] []

def demand (i : Line) := b (1 + rankOffset i.rank) ++ [G,B]

theorem tested (i : Line) (k : i ∈ rows) : demand i ++ [B] = testAt i := by
  cases i with
  | separate => rfl
  | take b => cases b <;> rfl
  | old u =>
    have f : rows.all (fun v => match v with
      | .old t => decide (t.rank ≠ 3)
      | _ => true) = true := by decide
    have q : u.rank ≠ 3 := of_decide_eq_true (List.all_eq_true.mp f (.old u) k)
    change (b (1 + rankOffset u.rank) ++ [G,B]) ++ [B] = _
    rw [List.append_assoc,rankOffset,ite_eq_right q]
    rfl

theorem guardValid (i : Line) (pos gap : Nat) :
    Valid (ask i pos gap) 0 (demand i) := by
  let h := rows.length - pos - 1 + off i.phase i.lane
  let t := 1 + rankOffset i.rank
  let u := G :: (b t ++ [G,B])
  have k : 0 < t := by unfold t; omega
  have m : Large u := by
    intro x e
    unfold u at e
    rcases List.mem_cons.mp e with rfl|e
    · exact Invoice.large .peek
    rcases List.mem_append.mp e with e|e
    · have f := (List.mem_replicate.mp e).2
      subst x
      exact Invoice.large .right
    simp at e
    rcases e with rfl|rfl
    · exact Invoice.large .peek
    · exact Invoice.large .right
  refine ⟨Nat.succ_pos _,⟨_,rfl,?_⟩,?_⟩
  · intro l r d o e
    change Eval A ((b (h+1) ++ u) ++ l) r d o at e
    change Eval (op B (mass B h ++ [G] ++ b t ++ [G,B])) l r d o
    simp only [List.append_assoc]
    rw [b,List.replicate_succ,List.cons_append,List.cons_append,List.append_assoc] at e
    cases e with
    | left e =>
      apply lever h m
      change Eval B _ (G::((b t ++ [G,B]) ++ r)) _ _
      rw [List.append_assoc]
      exact lookB t k (.right (.peek (.right e)))
  · intro l r d o e
    change Eval G (((b t ++ [G,B]) ++ []) ++ l) (a (t+1) ++ r) d o
    rw [List.append_nil,List.append_assoc,a,List.replicate_add,List.append_assoc]
    exact lookA t k (.left (.peek (.left (.right e))))

theorem emitted (z : Edit) : Big (emitter z) := by
  refine ⟨Safety.emitOK z,?_⟩
  cases z with
  | old v => cases v <;> exact Bank.opA _
  | two => exact Bank.opA _

theorem laneValid (p : Phase) (e : Edit) (distance gap j : Nat) :
    Valid (lane p e distance gap j) (costIn e) (changeAt e) := by
  let h := distance - 1
  let t := pay e
  let s := costIn e
  let u := G :: (b t ++ [emitter e])
  have k : 0 < t := taxes e
  have m : Large u := by
    intro x z
    unfold u at z
    rcases List.mem_cons.mp z with rfl|z
    · exact Invoice.large .peek
    rcases List.mem_append.mp z with z|z
    · have f := (List.mem_replicate.mp z).2
      subst x
      exact Invoice.large .right
    obtain rfl := List.mem_singleton.mp z
    exact emitted e
  rw [change]
  refine ⟨Nat.succ_pos _,⟨_,rfl,?_⟩,?_⟩
  · intro l r d o f
    change Eval A ((b (h+1) ++ u) ++ l) r d o at f
    change Eval (op B (mass B (h+s+1) ++ [G] ++ b t ++ [emitter e])) l r d o
    simp only [List.append_assoc]
    apply lever (h+s+1) m
    change Eval B _ (G::((b t ++ [emitter e]) ++ r)) _ _
    rw [List.append_assoc,show h+s+1=s+(h+1) by omega,b,List.replicate_add,List.append_assoc]
    rw [List.append_assoc] at f
    exact lookB t k (.right (emit e (widthIn e _ _ f)))
  · intro l r d o f
    change Eval G (((b t ++ [emitter e]) ++ b s) ++ l) (a t ++ r) d o
    simp only [List.append_assoc]
    exact lookA t k (.left (emit e (widthIn e l r f)))

#print axioms Fixed50.Reserves.guardValid
#print axioms Fixed50.Reserves.laneValid
#print axioms Fixed50.Reserves.tested
end Fixed50.Reserves
