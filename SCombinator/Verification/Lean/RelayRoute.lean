import RelayBank

/- One complete physical trial, including its response, the optional note,
   the deterministic side of the bifurcation, and its right stack. -/
namespace Relay.Route
open Bare Bare.Tree Engine Drive Stacks Rows Compile _root_.Relay.Ledger Bank
open Blocks (Version)
open Growth (LargePath)
open Contract (chain)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {v : Version} {u : State} {i : Row} {z x y q h : Tree}
  {l r : List Tree} {a rest : List Row}

theorem broadQ (i : Row) (pos : Nat) : Big (question i pos) := by
  refine ⟨Fabric.query i pos,?_⟩
  unfold question
  split
  · exact Bank.opB _
  · intro j
    cases j

theorem snap (b : Big z) (f : Big q) : Pass .right (Y q z) z :=
  ⟨fun _ j => ⟨_,move21 b j f⟩,fun _ j => ⟨_,move22 b j f⟩⟩
theorem saved (b : Big z) (f : Big q) (g : Big h) :
    Pass .right (K h (Y q z)) z := by
  have d := bySnap f b
  have r : Pass .right (K h (Y q z)) (Y q z) :=
    ⟨fun _ j => ⟨_,move23 d j g⟩,fun _ j => ⟨_,move24 d j g⟩⟩
  exact r.trans (snap b f)
theorem returned (b : Big z) (f : Big q) (g : Big x) {p} (k : Big p) (bit : Bool) :
    Pass .right (ret (Y q z) (response p x bit)) z := by
  have d := bySnap f b
  have r : Pass .right (ret (Y q z) (response p x bit)) (Y q z) := by
    cases bit
    · exact ⟨fun _ j => ⟨_,move26 g d j⟩,fun _ j => ⟨_,move27 g d j⟩⟩
    · exact ⟨fun _ j => ⟨_,move29 g d j k⟩,fun _ j => ⟨_,move30 g d j k⟩⟩
  exact r.trans (snap b f)

theorem read (law : Reads v) (d : rows = a ++ i::rest) (hist : History v u r)
    (old : Stack .right (Orientation.bottom (controller v)) r z) (k : Big x)
    (f : Pass .right x z) :
    ∃ y, Big y ∧ Runs (question i (address rest) ⊛ x)
      (x ⊛ response (controller v) y (enabled i u)) := by
  by_cases g : i.probe = 0
  · obtain ⟨out,c⟩ := law hist d g
    have e := Machine.physical (prog v rows) c (.nil k (.refl _ _)) (old.shift k f)
    cases j : enabled i u with
    | false =>
      rw [j] at e
      obtain ⟨y,h,t⟩ := e
      exact ⟨y,h.size,t⟩
    | true =>
      rw [j] at e
      obtain ⟨_,y,h,t⟩ := e
      exact ⟨y,h,t⟩
  · have off : enabled i u = false := by simp [enabled,g]
    rw [off,question,ite_eq_right g]
    exact Machine.forward _ k

theorem dispatch (bit : Bool) (g : Big h) (f : Big x) (c : Big y) {p} (k : Big p) :
    Runs (K h y ⊛ response p x bit) (h ⊛ ret y (response p x bit)) := by
  cases bit
  · exact ⟨_,move33 c f g⟩
  · exact ⟨_,move34 c f k g⟩

theorem write (law : Writes v) (j : i ∈ rows) (old : Stack .right
    (Orientation.bottom (controller v)) r z) (k : Big x) (f : Pass .right x z) :
    ∃ y, Stack .right (Orientation.bottom (controller v)) (addition v i ++ r) y ∧
      Runs (selected v i ⊛ x) (x ⊛ t y) := by
  have g := Machine.frame (law i j) r
  exact Machine.physical (prog v rows) g (.nil k (.refl _ _)) (old.shift k f)

def carrier (v : Version) (u : State) (i : Row) (rest : List Row) (z x : Tree) :=
  ret (Y (program v rest) z) (response (controller v) x (enabled i u))

theorem trial (query : Reads v) (edit : Writes v) (d : rows = a ++ i::rest)
    (hist : History v u r) (old : Stack .right (Orientation.bottom (controller v)) r z)
    (log : Beacon.Notes l u.out) :
    ∃ n l' x y, 0 < n ∧ Big x ∧
      Stack .right (Orientation.bottom (controller v)) (addition v i ++ r) y ∧
      Beacon.Notes l' (word i (enabled i u) u.out) ∧
      LargePath 2 n (Start.cursor v (i::rest) z l)
        (chain (carrier v u i rest z x ⊛ t y) l') := by
  have b := old.size
  have p := prog v rows
  have q := prog v rest
  have h := broadStamp v i
  have f := bySnap q b
  have j := move31 b q h (broadQ i (address rest))
  obtain ⟨x,g,k⟩ := read query d hist old (bk h f) (saved b q h)
  obtain ⟨m,c⟩ := k.trans (dispatch (enabled i u) h g f p)
  obtain ⟨l₁,o₁,t₁⟩ := (j.thenDo c).applyTo log
  obtain ⟨n,l₂,o₂,t₂⟩ := Ledger.route v i (enabled i u) f g p o₁
  have w : i ∈ rows := by rw [d]; simp
  have e := bret f (rhs g p (enabled i u))
  obtain ⟨y,s,k',out⟩ := write edit w old e (returned b q g p (enabled i u))
  obtain ⟨l₃,o₃,t₃⟩ := out.applyTo o₂
  exact ⟨10+m+(n+k'),l₃,x,y,by omega,g,s,o₃,Drive.comp t₁ (Drive.comp t₂ t₃)⟩

#print axioms Relay.Route.saved
#print axioms Relay.Route.returned
#print axioms Relay.Route.read
#print axioms Relay.Route.dispatch
#print axioms Relay.Route.write
#print axioms Relay.Route.trial
end Relay.Route
