import RelayResponse
import RelayRoute
import RelayOrdinary

/- Resolve the guard before asking a writer to consume the response.
   The initial list appears literally as a suffix at the cut. -/
namespace Relay.Debris
open Bare Bare.Tree Compile Rows
open Bank (Reads Writes History addition)
open Drive (Big)
open Engine (t d e K Y ret)
open Stacks (prog)
open _root_.Relay.Ledger (selected response word broadStamp rhs)
open _root_.Relay.Route (broadQ carrier)
open Blocks (Version)
open Growth (LargePath)
open Contract (chain)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {u : State} {i : Row} {z x y q h : Tree}
  {l r : List Tree} {a rest : List Row} {ids : List Nat}

theorem snap (b : Cargo z) (f : Big q) : Pass .right (Y q z) z :=
  ⟨fun _ j => ⟨_,move21 b j f⟩,fun _ j => ⟨_,move22 b j f⟩⟩
theorem saved (b : Cargo z) (f : Big q) (g : Big h) :
    Pass .right (K h (Y q z)) z := by
  have d := bySnap f b
  have r : Pass .right (K h (Y q z)) (Y q z) :=
    ⟨fun _ j => ⟨_,move23 d j g⟩,fun _ j => ⟨_,move24 d j g⟩⟩
  exact r.trans (snap b f)
theorem returned (b : Cargo z) (f : Big q) (g : Cargo x) {p} (k : Big p) (bit : Bool) :
    Pass .right (ret (Y q z) (response p x bit)) z := by
  have d := bySnap f b
  have r : Pass .right (ret (Y q z) (response p x bit)) (Y q z) := by
    cases bit
    · exact ⟨fun _ j => ⟨_,move26 g d j⟩,fun _ j => ⟨_,move27 g d j⟩⟩
    · exact ⟨fun _ j => ⟨_,move29 g d j k⟩,fun _ j => ⟨_,move30 g d j k⟩⟩
  exact r.trans (snap b f)

theorem read (law : Reads v) (d : rows = a ++ i::rest) (hist : History v u r)
    (old : Stack .right (Orientation.bottom (controller v)) r z) (k : Cargo x)
    (f : Pass .right x z) :
    ∃ y, Cargo y ∧ Runs (question i (address rest) ⊛ x)
      (x ⊛ response (controller v) y (enabled i u)) := by
  by_cases g : i.probe = 0
  · obtain ⟨out,c⟩ := law hist d g
    have e := physical (prog v rows) c (.nil k (.refl _ _)) (old.shift k f)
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
    exact forward _ k

theorem dispatch (bit : Bool) (g : Big h) (f : Cargo x) (c : Cargo y) {p} (k : Big p) :
    Runs (K h y ⊛ response p x bit) (h ⊛ ret y (response p x bit)) := by
  cases bit
  · exact ⟨_,move33 c f g⟩
  · exact ⟨_,move34 c f k g⟩

theorem write (law : Writes v) (j : i ∈ rows) (old : Stack .right
    (Orientation.bottom (controller v)) r z) (k : Cargo x) (f : Pass .right x z) :
    ∃ y, Stack .right (Orientation.bottom (controller v)) (addition v i ++ r) y ∧
      Runs (selected v i ⊛ x) (x ⊛ t y) := by
  have g := Machine.frame (law i j) r
  exact physical (prog v rows) g (.nil k (.refl _ _)) (old.shift k f)


def gate (v : Version) (u : State) (i : Row) (rest : List Row) (z x : Tree) :=
  stamp i (pen v i) ⊛ carrier v u i rest z x

theorem consult (query : Reads v) (d : rows = a ++ i::rest)
    (hist : History v u r) (old : Stack .right (Orientation.bottom (controller v)) r z) :
    ∃ n x, 0 < n ∧ Cargo x ∧ Moves n (Ordinary.body v (i::rest) z) (gate v u i rest z x) := by
  have b := old.size
  have p := prog v rows
  have q := prog v rest
  have h := broadStamp v i
  have f := bySnap q b
  have j := move31 b q h (broadQ i (address rest))
  obtain ⟨x,g,k⟩ := read query d hist old (bk h f) (saved b q h)
  obtain ⟨m,c⟩ := k.trans (dispatch (enabled i u) h g f p)
  exact ⟨10+m,x,by omega,g,j.thenDo c⟩

theorem cutAt (query : Reads v) (d : rows = a ++ i::rest)
    (hist : History v u r) (old : Stack .right (Orientation.bottom (controller v)) r z)
    (log : Detach.Both l ids u.out) (s : Markers.safe (Start.cursor v (i::rest) z l)) :
    ∃ n x j, 0 < n ∧ Cargo x ∧ Silent j ∧ Detach.Both (j++l) ids u.out ∧
      Markers.safe (chain (gate v u i rest z x) (j++l)) ∧
      LargePath 2 n (Start.cursor v (i::rest) z l) (chain (gate v u i rest z x) (j++l)) := by
  obtain ⟨n,x,h,b,j,q,p⟩ := consult query d hist old
  have k : LargePath 2 n (Start.cursor v (i::rest) z l)
      (chain (gate v u i rest z x) (j++l)) := by
    rw [← Growth.cat]
    exact Drive.append p l
  have f := safe k s
  exact ⟨n,x,j,h,b,q,surround q (fun t m => fields f t (List.mem_append.mpr (.inl m))) log,f,k⟩

theorem issue (v : Version) (u : State) (i : Row) (rest : List Row)
    (b : Cargo z) (g : Cargo x) (o : Detach.Both l ids u.out)
    (s : Markers.safe (chain (gate v u i rest z x) l)) :
    ∃ l', Detach.Both l' (Detach.log i (enabled i u) ids) (word i (enabled i u) u.out) ∧
      LargePath 2 (Detach.cost i) (chain (gate v u i rest z x) l)
        (chain (selected v i ⊛ carrier v u i rest z x) l') :=
  Detach.route v i (bySnap (prog v rest) b).1 g.1 (prog v rows)
    (b:=enabled i u) (Detach.under l s).2.1 o

theorem trial (query : Reads v) (edit : Writes v) (d : rows = a ++ i::rest)
    (hist : History v u r) (old : Stack .right (Orientation.bottom (controller v)) r z)
    (log : Detach.Both l ids u.out) (s : Markers.safe (Start.cursor v (i::rest) z l)) :
    ∃ n l' x y, 0 < n ∧ Cargo x ∧
      Stack .right (Orientation.bottom (controller v)) (addition v i ++ r) y ∧
      Detach.Both l' (Detach.log i (enabled i u) ids) (word i (enabled i u) u.out) ∧
      LargePath 2 n (Start.cursor v (i::rest) z l)
        (chain (carrier v u i rest z x ⊛ t y) l') := by
  obtain ⟨m,x,j,h,g,_,o₁,s₁,t₁⟩ := cutAt query d hist old log s
  obtain ⟨l₂,o₂,t₂⟩ := issue v u i rest old.size g o₁ s₁
  have w : i ∈ rows := by rw [d]; simp
  have p := prog v rows
  have q := prog v rest
  have f := bret (bySnap q old.size) (rhs g.1 p (enabled i u))
  obtain ⟨y,k,n,out⟩ := write edit w old f (returned old.size q g p (enabled i u))
  obtain ⟨l₃,o₃,t₃,_⟩ := out.applyTo o₂ (safe t₂ s₁)
  exact ⟨m+(Detach.cost i+n),l₃,x,y,by omega,g,k,o₃,Drive.comp t₁ (Drive.comp t₂ t₃)⟩

#print axioms Relay.Debris.read
#print axioms Relay.Debris.dispatch
#print axioms Relay.Debris.write
#print axioms Relay.Debris.consult
#print axioms Relay.Debris.cutAt
#print axioms Relay.Debris.issue
#print axioms Relay.Debris.trial
end Relay.Debris
