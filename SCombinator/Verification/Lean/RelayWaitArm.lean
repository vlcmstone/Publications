import RelaySight

/- Freeze a sibling at the fresh lookup cursor, after the corresponding
   writer, before any of the ROM search. It has no ready note and no On. -/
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

abbrev Family (n : Nat) := Tape.Cfg n → Bool → Tree → Prop

def Pair (P Q : Family n) (c : Tape.Cfg n) (ids : List Nat) (x : Tree) :=
  ∃ a b t, x=duo a b t ∧ Hinge t ids ∧ Detach.Both t (ids++[8]) [] ∧
    P c false a ∧ Q c true b

def Wait (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) : Family n :=
  fun c i x => 3≤ar x ∧ scan x=([],none) ∧ ¬Beacon.On x ∧
    ∃ y, Free.Path x y ∧ Outcome v p M u c i y

theorem col (x : Tree) (r : List Tree) : Bare.args (chain x r) [] = Bare.args x r := by
  induction r generalizing x with
  | nil => rfl
  | cons a r ih => rw [Look.cons,ih];rfl

theorem quiet {s} (g : At v Rows.rows s [] x) :
    3≤ar x ∧ scan x=([],none) ∧ ¬Beacon.On x := by
  obtain ⟨z,l,_,o,_,rfl⟩ := g
  refine ⟨Start.active _ _ _ _,?_,?_⟩
  · unfold Start.cursor
    rw [Look.keep o.1 (by simp),Look.clear _ (by intro i e;cases e)]
    rfl
  · unfold Beacon.On Start.cursor
    rw [col]
    change Beacon.flag ∉ Start.request z::l
    intro e
    exact (List.mem_cons.mp e).elim (fun k => by cases k) o.2.2

theorem silent (g : Wait v p M u c i x) : spot p c x=none := by
  obtain ⟨_,h,d,_⟩ := g
  unfold Beacon.On at d
  simp [spot,h,d]

theorem prepare (law : Laws v) (g : Node v p M u c ids x) :
    ∃ y, Free.Path x y ∧ Pair (Wait v p M u) (Wait v p M u) c ids y := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,q,d⟩ := scanStep p s r l (Cycle.image p M u)
  obtain ⟨_,_,_,f,w⟩ := Service.one law k h
  have eq : add ids j=ids := ite_eq_right q
  rw [eq] at w
  obtain ⟨_,_,_,b,br,tail,rfl,both,pin,t⟩ := forkJunction law w d rfl
  have each (i : Bool) : ∃ y, Free.Path (br i) y ∧ Wait v p M u (Cycle.config s r l) i y := by
    obtain ⟨_,_,_,path,g⟩ := t i
    obtain ⟨a,e,z⟩ := quiet g
    exact ⟨_,Debris.reach path,a,e,z,Canopy.descend law s r l i g⟩
  obtain ⟨_,a,z⟩ := each false
  obtain ⟨_,d,t⟩ := each true
  exact ⟨_,(Debris.reach (Drive.comp f b)).trans (Free.under (a.pair d) (Free.same tail)),
    _,_,_,rfl,pin,both,z,t⟩

#print axioms Relay.Forest.quiet
#print axioms Relay.Forest.silent
#print axioms Relay.Forest.prepare
end Relay.Forest
