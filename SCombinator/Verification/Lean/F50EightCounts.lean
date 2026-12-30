import F50ClockCube
import F50Faces
import F50Constants

namespace Fixed50.Eight
open Bare Relay Free Physical
open Fixed50.Cube (Layout Mask Incl Cost gap)
open Fixed50.Faces (interval)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def rank (n : Nat) (k : Nat) := decide (k=n)

def Count (f : Mask → Tree) (P : Nat → Bool) (k : Nat) :=
  ∃ r : List (Tree × Tree), r.length=k ∧ r.Nodup ∧ ∀ e, e ∈ r ↔ interval f ids P e

theorem measures :
    (file 0 table).length=68 ∧ tape.length=137 ∧
    SizeH.nodes x=1403805 ∧ height x=8427 := by
  refine ⟨lengths.1,lengths.2,?_⟩
  have h := Physical.measures tape
  rw [lengths.2] at h
  exact h

theorem count {a : Tree} {f : Mask → Tree} (l : Layout ids a f) :
    Count f (rank 0) 256 ∧ Count f (rank 1) 1024 ∧ Count f (rank 2) 1792 ∧
    Count f (fun _ => true) 6561 := by
  have h : ids.Nodup := by decide
  have r (P : Nat → Bool) (k : Nat) (e : Faces.number 8 P=k) : Count f P k := by
    rw [← e]
    exact Faces.enumerate l h P
  exact ⟨r _ _ (by rfl'),r _ _ (by rfl'),r _ _ (by rfl'),r _ _ (by rfl')⟩

theorem physicalCounts :
    SizeH.nodes x=1403805 ∧ height x=8427 ∧
    ∃ (a : Tree) (f : Mask → Tree),
      Path x a ∧ Layout ids a f ∧ LastClock.SetUp frontier a f ∧
      Subtree.Seen frontier f ∧
      Count f (rank 0) 256 ∧ Count f (rank 1) 1024 ∧ Count f (rank 2) 1792 ∧
      Count f (fun _ => true) 6561 ∧
      ∀ b c, (Path (f b) (f c) ↔ Incl ids b c) ∧
        (Incl ids b c → Cost (gap ids b c) (f b) (f c) ∧
          ∀ k, Cost k (f b) (f c) → gap ids b c ≤ k) := by
  obtain ⟨a,f,_,p,l,s,v,_,_,_,_,k⟩ := LastClock.eight
  obtain ⟨b,e,t,u⟩ := count l
  exact ⟨measures.2.2.1,measures.2.2.2,a,f,p,l,s,v,b,e,t,u,k⟩

#print axioms Fixed50.Eight.measures
#print axioms Fixed50.Eight.count
#print axioms Fixed50.Eight.physicalCounts
end Fixed50.Eight
