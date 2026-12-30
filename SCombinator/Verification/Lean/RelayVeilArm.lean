import RelayVeilFork

/- Between the creation of a branch and the next split, the only
   successful notes are prefixes of its own instruction packet. -/
namespace Relay.SignalPath
open Rows Bare Bare.Tree Compile
open Canopy (packet before opened Done scanStep)
open Service (child duo finish add Laws)
open Blocks (Version)
open _root_.Relay.Cycle (scan config image)
open ROM (little rename)
open Search (Bits)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y : Tree} {i : Bool}

def Node (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (c : Tape.Cfg n)
    (ids : List Nat) (x : Tree) :=
  ∃ a, Cycle.Represents p (image p M u) c a ∧ At v rows (embed a) ids x

def Arm (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (c : Tape.Cfg n)
    (i : Bool) (x : Tree) :=
  match M i c.q c.a with
  | none => ∃ y, Tour [] [] x y ∧ Done v (Cycle.result c) y
  | some (z,w,d) => ∃ y, Tour [] (packet p z w d) x y ∧
      Node v p M u (Tape.move c z w d) (packet p z w d) y

theorem pre (g : Tour [] [] x y) (d : Arm v p M u c i y) : Arm v p M u c i x := by
  unfold Arm at d ⊢
  cases h : M i c.q c.a with
  | none => rw [h] at d;obtain ⟨_,e,t⟩ := d;exact ⟨_,g.join e,t⟩
  | some t =>
    obtain ⟨z,w,b⟩ := t
    rw [h] at d
    obtain ⟨_,e,t⟩ := d;exact ⟨_,g.join e,t⟩

theorem routeLog {s t : Rows.State} (law : Laws v) (g : At v rows s [] x)
    (e : Events.Trace s ids t) (h : 8∉ids) :
    ∃ y, Tour [] ids x y ∧ At v rows t ids y := by
  obtain ⟨_,f,rfl⟩ := e
  exact logPath law f g h

theorem routeEnd {s : Rows.State} (law : Laws v) (g : At v rows s [] x) (q : s.pc = .stop) :
    ∃ y, Tour [] [] x y ∧ Done v s.out y := by
  have a : rows = ([] ++ rows) ++ [] := by simp
  have h : At v (rows++[]) s [] x := by simpa using g
  obtain ⟨_,f,z,l,_,r,rfl⟩ := bypass law a (Rows.stopDisabled q) h
  have j := r.2.2.2.1
  exact ⟨_,f,⟨_,_,rfl,j⟩,(finish (s:=s) (z:=z) (v:=v) j).2⟩

theorem routeArm (law : Laws v) (s : Fin n) (r l : Bits) (i : Bool)
    (g : At v rows (child (before (scan p s r l (image p M u))) i) [] x) :
    Arm v p M u (config s r l) i x := by
  rw [opened] at g
  obtain ⟨y,z,h,q⟩ := ROM.locate p s M (Tape.top r) i u
  unfold Arm
  change (match M i s (Tape.top r) with
    | none => ∃ t, Tour [] [] x t ∧ Done v (Cycle.result (config s r l)) t
    | some (a,b,d) => ∃ t, Tour [] (packet p a b d) x t ∧
        Node v p M u (Tape.move (config s r l) a b d) (packet p a b d) t)
  cases e : M i s (Tape.top r) with
  | none =>
    rw [e,ROM.record] at q
    obtain ⟨t,z'⟩ := Events.absent r y l z
    have path := Events.Trace.join (Events.locate r l q) z'
    obtain ⟨_,f,k⟩ := routeLog law g path (by simp)
    obtain ⟨_,w,j⟩ := routeEnd law k rfl
    have eq : Cycle.result (config s r l) = LogProof.readTape r := by cases r <;> rfl
    rw [eq]
    exact ⟨_,f.join w,j⟩
  | some a =>
    obtain ⟨a,b,d⟩ := a
    rw [e,ROM.record] at q h
    have move := Events.advance b d (little (rename p a).val).reverse y r l z
    rw [List.reverse_reverse,List.append_assoc,← h] at move
    have path := Events.Trace.join (Events.locate r l q) move
    obtain ⟨_,f,k⟩ := routeLog law g path (Look.packet p a b d)
    exact ⟨_,f,_,⟨a,Decision.newR b d r l,Decision.newL b d l,
      (Cycle.effect s a r l b d).symm,rfl⟩,k⟩



theorem focus (law : Laws v) (g : Node v p M u c ids x) :
    ∃ (br : Bool → Tree) (r : List Tree), Pinned ids x (duo (br false) (br true) r) ∧
      Detach.Both r (ids++[8]) [] ∧ Look.Hinge r ids ∧
      ∀ i, Arm v p M u c i (br i) := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,q,d⟩ := scanStep p s r l (image p M u)
  have eq : add ids j=ids := ite_eq_right q
  have no : 8∉ids := by obtain ⟨_,_,_,t,_⟩ := k;exact t.2.2.2.2
  obtain ⟨_,f,w⟩ := one law k h (by rw [eq];exact no)
  rw [eq] at f w
  obtain ⟨_,b,br,tail,rfl,both,pin,t⟩ := forkJunction law w d rfl
  refine ⟨br,tail,Pinned.before f b,both,pin,?_⟩
  intro i
  obtain ⟨_,q,h⟩ := t i
  exact pre q (routeArm law s r l i h)

#print axioms Relay.SignalPath.pre
#print axioms Relay.SignalPath.routeLog
#print axioms Relay.SignalPath.routeEnd
#print axioms Relay.SignalPath.routeArm
#print axioms Relay.SignalPath.focus
end Relay.SignalPath
