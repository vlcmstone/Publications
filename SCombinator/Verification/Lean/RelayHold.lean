import RelayLayers

/- The height of the R packet in the initial bank is unbounded. The two
   modes below have distinct contracts, even with arbitrary continuations. -/
namespace Relay.Hold
open Bare Bare.Tree Input Packets
open Machine (Eval)
open Digits (Skip skipBoth)
open Segment (Seg)
variable {l r o : List Tree} {d : Bool} {u : Tree}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def E := op A [A]
def pay := [G,B,E]
def P (h : Nat) := op B (Input.mass B (h+2) ++ pay)
def whole (h : Nat) := P h :: B :: a (h+2)
theorem repeatA (n : Nat) : Skip (a n) n := by
  induction n with
  | zero => intro l r b o e; exact e
  | succ n ih =>
    rw [a,List.replicate_succ]
    have g := skipBoth Bottom.spare ih
    rw [Nat.one_add] at g
    exact g
theorem emit (h : Eval A l (A::r) d o) : Eval E l r d o :=
  Machine.install (w:=[A]) Engine.base
    (by intro x e; simp at e; subst x; exact Engine.base) (.left h)

theorem head (n : Nat) (h : Eval u (b n ++ (pay++l)) r d o) :
    Eval (P n) l (u::r) d o := by
  have large : Machine.Large (Input.mass B (n+2)) := by
    rw [← Homogeneous.compiled]
    exact Drain.large _
  have f : Machine.Large pay := by
    intro x e
    simp [pay] at e
    rcases e with rfl|rfl|rfl
    · exact ⟨Well.gg,by intro q; cases q⟩
    · exact ⟨Well.bb,Bank.Bok⟩
    · exact ⟨Well.make Well.aa (by simp : Well.All [A]),Bank.opA _⟩
  apply Machine.install (k:=B) (w:=Input.mass B (n+2) ++ pay) ⟨Well.bb,Bank.Bok⟩
    (fun t m => (List.mem_append.mp m).elim (large t) (f t))
  rw [List.append_assoc,List.append_assoc]
  apply Drain.mass
  rw [b,List.replicate_succ,List.replicate_succ]
  exact .right (.peek (.right (.right (emit (.left (.right (.left (.right h))))))))

theorem direct (n : Nat) (h : Eval A l (A::r) d o) :
    Eval (P n) l (B :: (a (n+2) ++ r)) d o := by
  apply head n
  have g : Eval A (pay++l) (A::r) d o := .left (.peek (.left (.right (.left (emit h)))))
  have v := repeatA n (pay++l) (A::r) g
  rw [a,List.replicate_succ,show List.replicate (n+1) A = a n ++ [A] by
    rw [List.replicate_add]; rfl,List.cons_append,List.append_assoc]
  exact .right v
theorem pass (n : Nat) : Skip (whole n) 2 := by
  intro l r d o h
  exact .left (.right (direct n (.left (.right h))))
theorem peek (n : Nat) (h : Eval A (b n ++ (pay++l)) r d o) :
    Eval G l (whole (n+1) ++ r) d o := by
  apply Eval.peek
  apply head (n+1)
  apply direct (n+1)
  rw [b,List.replicate_succ]
  exact .left (.right h)

/-- The retained call spends the spare and emits it back. -/
theorem hold (h : Eval A l (A::r) d o) : Eval A (B::E::l) (A::r) d o :=
  .left (.right (.left (emit h)))
theorem reach (n : Nat) {tail content : List Tree} (s : Skip tail n) :
    Access.Fetch (whole (n+1) ++ tail ++ A::content) [G] content := by
  intro l d o h
  rw [List.append_assoc]
  apply Eval.left
  apply peek
  exact s (pay++l) (A::content) (.left (.peek (hold h)))

#print axioms Relay.Hold.head
#print axioms Relay.Hold.direct
#print axioms Relay.Hold.pass
#print axioms Relay.Hold.peek
#print axioms Relay.Hold.reach
end Relay.Hold
