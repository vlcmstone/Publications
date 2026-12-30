import RelayKernel
import RelayBoot

/- A bridge from positive growth along the actual H orbit to the three
   exclusions required before each step of Beacon.Trace. No assumption on
   the policy of a free reduction is made. -/
namespace Relay.Clean
open Bare Bare.Tree OutputGuard Growth Contract
open LeftmostH (ar)
open Beacon (On flag)
open LogProof (Dup)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b c x y f g : Tree} {n : Nat}

/-- A flag used as a right child is either shielded by a short prefix
    or immediately attached to J. Embedded copies of the final code are legal. -/
def shield : Tree → Prop
  | S => True
  | app u v => shield u ∧ shield v ∧ (v = flag → ar u < 2 ∨ u = J)
def Good (x : Tree) := Lock.safe x ∧ shield x

theorem dupApp (h : Dup a) (x : Tree) : Dup (app a x) := by
  obtain ⟨f,g,r,v⟩ := h
  refine ⟨f,g,r++[x],?_⟩
  change args a ([]++[x]) = _
  rw [BinaryShell.argCat,v]
  rfl
theorem dupJ : Dup J := ⟨S,S,[F,F],rfl⟩
theorem covered (p : shield a) (h : On a) : Dup a := by
  induction a with
  | S => simp [On,args] at h
  | app x y ih _ =>
    rw [Beacon.onApp] at h
    apply dupApp
    rcases h with d|⟨d,k⟩
    · exact ih p.1 d
    · rcases p.2.2 k with z|z
      · omega
      · exact z.symm ▸ dupJ

theorem notDup (w : broad 2 a) : ¬Dup a := by
  rintro ⟨f,g,l,e⟩
  simp [broad,third,e,leaves] at w
theorem notYes (h : ¬Dup a) : D a ≠ .yes := by
  intro t
  obtain ⟨l,rfl⟩ := (yes _).mp t
  exact h ⟨S,S,l,by simp [argsChain,args]⟩

inductive Head : Tree → Tree → Prop where
  | fire (f g x : Tree) : Head (app (app (app S f) g) x) (app (app f x) (app g x))
  | left {a b : Tree} (x : Tree) : Head a b → Head (app a x) (app b x)
theorem more (e : Head a b) (l : List Tree) : Head (chain a l) (chain b l) := by
  induction l generalizing a b with
  | nil => exact e
  | cons x _ ih => exact ih (.left x e)
theorem head (h : H a = some b) : Head a b := by
  have t : chain S (args a []) = a := Contract.build a []
  unfold H at h
  generalize args a [] = w at h t
  match w with
  | [] | [_] | [_,_] => contradiction
  | f::g::x::r =>
    change some (chain (app (app f x) (app g x)) r) = some b at h
    rw [← t,← Option.some.inj h]
    exact more (.fire f g x) r

theorem persist (h : Head a b) (p : Good a) (d : ¬Dup a) : shield b := by
  induction h with
  | fire f g x =>
    have u : x ≠ flag := by
      intro e
      rcases p.2.2.2 e with z|z
      · simp [ar] at z
      · have r := congrArg ar z
        simp [ar,J,M,F,T] at r
    have v : app g x ≠ flag := by
      intro e
      have k : x = Lock.key false := (app.inj e).2
      have j := p.1.2.2.2 false k
      cases j
    exact ⟨⟨p.2.1.1.2.1,p.2.2.1,fun e => (u e).elim⟩,
      ⟨p.2.1.2.1,p.2.2.1,fun e => (u e).elim⟩,fun e => (v e).elim⟩
  | @left a b x h ih =>
    have k : ¬Dup a := fun e => d (dupApp e x)
    refine ⟨ih ⟨p.1.1,p.2.1⟩ k,p.2.2.1,?_⟩
    intro e
    rcases p.2.2.2 e with v|v
    · have act : ∀ {s t}, Head s t → 3 ≤ ar s := by
        intro s t g
        induction g with
        | fire => simp [ar]
        | left _ _ q => rw [ar]; omega
      have := act h
      omega
    · exact (k (v.symm ▸ dupJ)).elim

theorem advance (p : Good a) (e : H a = some b) (w : broad 2 a) :
    Good b ∧ (D a ≠ .yes ∧ ¬Dup a ∧ ¬On a) ∧ LeftmostH.L a = some b := by
  have d := notDup w
  refine ⟨⟨Lock.closed (Free.headStep e) p.1,persist (head e) p d⟩,
    ⟨notYes d,d,fun h => d (covered p.2 h)⟩,?_⟩
  by_cases k : ar a < 3
  · rw [(LeftmostH.inactive a k).1] at e
    contradiction
  obtain ⟨z,l,t⟩ := LeftmostH.active a (by omega)
  rw [e] at l
  cases l
  exact t

theorem trace (p : Good a) (h : LargePath 2 n a b) :
    Beacon.Trace n a b ∧ Good b := by
  induction h with
  | nil => exact ⟨.nil _,p⟩
  | go e w _ ih =>
    obtain ⟨k,d,l⟩ := advance p e w
    obtain ⟨t,z⟩ := ih k
    exact ⟨.step d l t,z⟩

theorem reduce {w : List Tree} (p : Good a) (h : Relay.Trace a w b)
    (wide : ∀ x ∈ w, 2 ≤ leaves x) :
    Beacon.Trace w.length a b ∧ Good b := trace p (h.grow wide)

#print axioms Relay.Clean.covered
#print axioms Relay.Clean.head
#print axioms Relay.Clean.persist
#print axioms Relay.Clean.advance
#print axioms Relay.Clean.trace
#print axioms Relay.Clean.reduce
end Relay.Clean
