import F50Ordered

/- Exactly the larger finite prefixes, including requests below stops.
   An extension uses an arbitrary prescribed legal schedule if supplied. -/
namespace Fixed50.FrontierProof
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}
open Relay.Focus (masked scheduleMask)
open Fixed50.View (W V target)
variable {P : Forest.Mask}

noncomputable def domain (n : Nat) (x : Tree) : Forest.Mask := fun s => (W n x s).isSome
def restrict (p : Fin n) (M : ROM.Machine n) (z : Word) (P : Forest.Mask) : MapAt n :=
  fun s => bif P s then target p M z s else none

theorem finite (h : Path (atInput p M z) x) : Forest.Request (domain n x) := by
  obtain ⟨y,_,r,e,_⟩ := Sites.canonical (Screen.localLaw p M z) h
  have b := h.trans r
  unfold domain
  rw [e]
  refine ⟨by change (V n y []).isSome=true; rw [View.root b]; rfl,?_,Growth.leaves y,?_⟩
  · intro a t f
    obtain ⟨_,u⟩ := Option.isSome_iff_exists.mp f
    rw [View.knows b] at u
    apply Option.isSome_iff_exists.mpr
    simp only [View.knows b]
    exact SignalPath.ancestors u
  · intro s f
    obtain ⟨_,u⟩ := Option.isSome_iff_exists.mp f
    rw [View.knows b] at u
    exact SignalPath.depth u

theorem renameMask (p : Fin n) (M : ROM.Machine n) (z : Word) (P : Forest.Mask) :
    masked (Numbering.normalized p M) (Contract.input (ROM.zero p) z) P=restrict p M z P := by
  funext t
  simp only [masked,restrict,target,Numbering.atRoot]

theorem current (h : Path (atInput p M z) x) :
    restrict p M z (domain n x)=W n x := by
  funext t
  cases d : W n x t with
  | none => simp [restrict,domain,d]
  | some e =>
    have u := (Journal.promoted (Screen.renamed p M z) h (.nil _) d).1
    simp [restrict,domain,d,u]

theorem larger (h : Path (atInput p M z) x)
    (q : Forest.Request P) (k : Forest.Includes (domain n x) P) :
    ∃ J t, Ordered n x J t ∧ Path x t ∧
      W n t=restrict p M z P ∧ V n t=W n t := by
  obtain ⟨l,r,g⟩ := Forest.shapes (finite h)
  obtain ⟨a,b,t⟩ := Forest.shapes q
  rw [← g,← t] at k
  obtain ⟨_,J,d⟩ := scheduleMask (Numbering.normalized p M) (Contract.input (ROM.zero p) z)
    (Ladder.interpolate (Forest.inclusion k)) rfl
  rw [g,t,renameMask,renameMask,current h] at d
  obtain ⟨y,f,j,r⟩ := ordered h d
  exact ⟨J,y,f,f.path,j,r.trans j.symm⟩

theorem possible (h : Path (atInput p M z) x) (q : Forest.Request P) :
    (∃ t, Path x t ∧ W n t=restrict p M z P) ↔ Forest.Includes (domain n x) P := by
  constructor
  · rintro ⟨t,r,g⟩ a d
    obtain ⟨e,j⟩ := Option.isSome_iff_exists.mp d
    have e' := (Journal.promoted (Screen.renamed p M z) h r j).2
    rw [g,restrict] at e'
    cases k : P a with
    | false => rw [k] at e';contradiction
    | true => rfl
  · intro k
    obtain ⟨_,t,_,r,d,_⟩ := larger h q k
    exact ⟨t,r,d⟩

#print axioms Fixed50.FrontierProof.finite
#print axioms Fixed50.FrontierProof.renameMask
#print axioms Fixed50.FrontierProof.current
#print axioms Fixed50.FrontierProof.larger
#print axioms Fixed50.FrontierProof.possible
end Fixed50.FrontierProof
