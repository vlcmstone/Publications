import RelayRadiusBoot
import RelayPreview

/- Iterated bounded discovery. A negative local search authorizes no
   commitment. A positive certificate stops at the very first cut. -/
namespace Relay.Radius
open Bare Bare.Tree Free Contract
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms)
open Fresh (Level atLevel Develop Rim Cut)
open Early (Clear Opened Mount Seek Good)
open Intact (Reset)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids js : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r s : List Tree} {P : Tree → Prop}

open Early (search searchOK searchMore)
variable {k j B : Nat}

def height : Tree → Nat
 | S => 1
 | app f t => max (height f) (height t) + 1

theorem heightPos (x : Tree) : 0<height x := by cases x <;> simp [height]

theorem lower (h : Intact.Proper x y) : height y < height x := by
  induction h with
  | first e | second e => rw [e,height];omega
  | left _ d | right _ d => rw [height] at d;omega

inductive Visit : Tree → List Tree → Tree → Prop where
 | hit {x : Tree} {l : List Tree} {y : Tree} : search 19 (chain x l)=some y → Visit x l y
 | restart {x : Tree} {l : List Tree} {k : Nat} {a : Tree} {s : List Tree} {y : Tree} : 0<k → k≤19 → Intact.Proper x a →
    orbit x k=some (chain a s) → search k (chain x l)=none →
    Visit a (s++l) y → Visit x l y

theorem resume (e : orbit x k=some z) (m : search k x=none) (j : Nat) :
    search (k+j) x=search j z := by
  induction k generalizing x with
  | zero => cases e;rw [Nat.zero_add]
  | succ k ih =>
    rw [search] at m
    split at m
    · rename_i h
      rw [Nat.succ_add,search,ite_eq_left h]
      cases d : H x with
      | none =>
        have f : ∀ i, orbit x (i+1)=none := by
          intro i
          induction i with
          | zero => exact d
          | succ i g => rw [orbit,g];rfl
        rw [f] at e;contradiction
      | some a =>
        rw [d] at m
        rw [Free.shift d] at e
        exact ih e m
    · contradiction

theorem Visit.fuel (d : Visit x l y) : search (19 * height x) (chain x l)=some y := by
  induction d with
  | @hit x l y h => exact searchMore h (by have := heightPos x;omega)
  | @restart x l k a s y _ n h e p _ ih =>
    have u := Intact.more e l
    rw [Growth.cat] at u
    exact searchMore ((resume u p _).trans ih) (by have := lower h;omega)

theorem Visit.sound (d : Visit x l y) : Seek (chain x l) y := searchOK d.fuel

theorem discovery (h : Region P x) (f : Path x (chain z l)) (live : Live z)
    (g : Good (chain z l)) (q : Seek (chain z l) y) (m : Mount y a b r)
    (k : height z≤B) : Visit z l y := by
  induction B generalizing z l with
  | zero => have := heightPos z;omega
  | succ B ih =>
    cases t : search 19 (chain z l) with
    | some u =>
      have d := (searchOK t).unique q
      subst u;exact .hit t
    | none =>
      have clear : Clear (chain z l) := by
        rw [search] at t
        split at t
        · assumption
        · contradiction
      obtain ⟨i,w,s,i',n,o,p,_,v⟩ := strictRestart h f live g clear q m
      have off : search i (chain z l)=none := by
        cases e : search i (chain z l) with
        | none => rfl
        | some => rw [searchMore e n] at t;contradiction
      have e := Intact.more o l
      rw [Growth.cat] at e
      have d := Free.path e
      obtain ⟨j,u⟩ := q.fuel
      have seek := searchOK ((resume e off j).symm.trans (u _ (by omega)))
      exact .restart i' n p o off (ih (f.trans d) v (g.down d) seek (by have := lower p;omega))

theorem unfoldOpen (h : Region P x) (g : Good x) (m : Mount y a b r) :
    Seek x y ↔ Visit x [] y :=
  ⟨fun q => discovery (l:=[]) h (.nil _) h.live g q m (Nat.le_refl _),fun f => f.sound⟩

#print axioms Relay.Radius.lower
#print axioms Relay.Radius.resume
#print axioms Relay.Radius.Visit.fuel
#print axioms Relay.Radius.Visit.sound
#print axioms Relay.Radius.discovery
#print axioms Relay.Radius.unfoldOpen
end Relay.Radius
