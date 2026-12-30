import RelayTaggedGuard

/- A fresh marker on a head step would create a closed cut. Thus an
   execution whose first observation is open cannot have such an edge. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term
open Markers (note)
open Intact (Proper)
open Early (Kept Clear Opened)
open Look (scan arms)
open Blocks (Version)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {r a b x y f g : Tree} {d t u : Term}
  {l s : List Tree} {m : List Term}

def Acceptable (x : Tree) := (scan x).2=none ∨ Opened x

theorem newField (h : Kept v (app (app (app S f) g) x)) (e : Silent l)
    (u : Acceptable (chain (app (app f x) (app g x)) l)) :
    note (app g x)≠some 8 := by
  intro k
  have i := Early.freshly h k
  have q : scan (chain (app (app f x) (app g x)) l)=(Markers.read l,some (app f x)) := by
    rw [along e,scan,k]
    simp
  rcases u with j|⟨a,b,t⟩
  · rw [q] at j;contradiction
  · simp [q,arms,i] at t

theorem stepGuard (g : Inside r d) (p : Kept v (erase d)) (h : Clear (erase d))
    (e : step d=some t) (u : Acceptable (erase t)) : Guard r t := by
  have col : chain S ((stack d).map erase)=erase d := by
    rw [columns]
    exact Contract.build (erase d) []
  unfold step at e
  unfold Inside at g
  generalize stack d=l at col g e
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil => contradiction
    | cons b l =>
      cases l with
      | nil => contradiction
      | cons x s =>
        cases e
        change chain (app (app (app S (erase a)) (erase b)) (erase x)) (s.map erase)=_ at col
        rw [← col] at p h
        obtain ⟨c,w⟩ := noneAlong h.1
        have k := (Early.missing c).2
        rw [value] at u
        have v' : note (app (erase b) (erase x))≠some 8 :=
          newField (baseKept p) w u
        have ga := g a (by simp)
        have gb := g b (by simp)
        have gx := g x (by simp)
        have j : Guard r (fresh (fresh a x) (fresh b x)) :=
          ⟨⟨ga,gx,k⟩,⟨gb,gx,k⟩,v'⟩
        exact j.chain (fun t m => g t (by simp [m])) w

theorem stepUnder (h : step d=some u) : H (erase d)=some (erase u) := by
  rw [← stepOK,h];rfl

theorem hidden (h : Guard r t) :
    scan (erase t)=(Markers.read ((outside t).map erase)++(scan (anchor t)).1,
      (scan (anchor t)).2) := by
  rw [boundary,along h.off]

theorem anchored (h : Guard r t) (g : arms (scan (erase t)).2=some (a,b)) :
    arms (scan (anchor t)).2=some (a,b) := by
  rw [hidden h] at g
  exact g

#print axioms Relay.Tagged.newField
#print axioms Relay.Tagged.stepGuard
#print axioms Relay.Tagged.stepUnder
#print axioms Relay.Tagged.hidden
#print axioms Relay.Tagged.anchored
end Relay.Tagged
