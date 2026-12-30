import RelayCache

/- The answer stored at the anchor is transported across the entire
   fresh suffix. The equivalence holds even for unrelated old answers. -/
namespace Relay.Cache
open Bare Bare.Tree
open Question (DFA Cube)
open Tagged (Term Allowed Silent anchor tail)
open Tagged.Term
open Early (Opened Clear)
open Markers (note)
open Inverse (Gate gate)
open Look (scan arms)
open Horizon (eval)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m : Nat} {x y : Tree} {d : Term} {l : List Tree}
  {A : Tree → Entry n m} {b : Message n m}

def Reads (A : Tree → Entry n m) :=
  ∀ x,(A x).gate=gate x ∧ (A x).instant=(gate x).opened

theorem Reads.visible (h : Reads A) (d : Term) :
    (eval extend A d).gate=gate (Tagged.erase d) ∧
    (eval extend A d).instant=(gate (anchor d)).opened := by
  induction d with
  | old a => exact h a
  | fresh a b i j =>
    simp only [eval,extend,Tagged.erase,anchor,i.1,j.1,i.2,Inverse.combineOK,and_self]

theorem Reads.control (h : Reads A) (t : Term) :
    go (eval extend A t)=true ↔ Clear (Tagged.erase t) := by
  rw [go,(h.visible t).1]
  exact clearGate _

def deliver (l : List Tree) (v : Message n m) :=
  l.foldl (fun w a => add (note a).toList w) v

theorem deliverLast (l : List Tree) (a : Tree) (v : Message n m) :
    deliver (l++[a]) v=add (note a).toList (deliver l v) := by
  rw [deliver,List.foldl_append];rfl

theorem Reads.transmit (h : Reads A) (d : Term) (b : Message n m) :
    (eval extend A d).offer=some b ↔
      Allowed (anchor d) (tail d) ∧
      ∃ c,(A (anchor d)).offer=some c ∧ deliver (tail d) c=b := by
  induction d generalizing b with
  | old a =>
    simp [eval,Allowed,Silent,anchor,tail,Tagged.outside,deliver]
  | fresh x y ih _ =>
    have e : tail (fresh x y)=tail x++[Tagged.erase y] := by
      simp [tail,Tagged.outside]
    rw [e,anchor,permits,eval,extend]
    dsimp only
    rw [(h.visible x).2,(h.visible y).1]
    have p : note (gate (Tagged.erase y)).tag=note (Tagged.erase y) := ShapeCode.sameLetter _
    rw [p]
    split
    · rename_i g
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨z,k,f⟩
        obtain ⟨a,c,j,rfl⟩ := (ih z).mp k
        exact ⟨⟨a,g⟩,c,j,by rw [deliverLast,f]⟩
      · rintro ⟨⟨a,_⟩,c,j,f⟩
        rw [deliverLast] at f
        exact ⟨_,(ih _).mpr ⟨a,c,j,rfl⟩,f⟩
    · rename_i g
      exact iff_of_false (by simp) (fun v => g v.1.2)

#print axioms Relay.Cache.Reads.visible
#print axioms Relay.Cache.Reads.control
#print axioms Relay.Cache.deliverLast
#print axioms Relay.Cache.Reads.transmit
end Relay.Cache
