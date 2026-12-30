import F50Nine
import F50Functional

/- Convert acceptance to the unframed result directly, independently of
   all parity observations. Any program word suffices in the converse. -/
namespace Fixed50.Nine
open Bare Relay
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def reply (t : Tree) : Option Word :=
  if Detector.run 0 delta t = 8 then some (Standard.out (Interfaces.stream t)) else none

theorem readAt (t : Tree) (y : Word) :
    reply t = some y ↔ Beacon.On t ∧ Standard.out (Interfaces.stream t) = y := by
  by_cases e : Detector.run 0 delta t = 8
  · simp only [reply,ite_eq_left e,Option.some.injEq,(accept t).mp e,true_and]
  · have j := mt (accept t).mpr e
    simp [reply,e,j]

def seen (F : Tree → Nat → Option Tree) (a : Tree) (y : Word) :=
  ∃ i t, F a i = some t ∧ reply t = some y

theorem sameTime (a t : Tree) (i : Nat) (y : Word) :
    (orbit a i = some t ∧ reply t = some y) ↔
    (LeftmostH.iter a i = some t ∧ reply t = some y) := by
  constructor
  · rintro ⟨e,g⟩
    exact ⟨(Beacon.pull a i ((readAt t y).mp g).1).mp e,g⟩
  · rintro ⟨e,g⟩
    exact ⟨(Beacon.pull a i ((readAt t y).mp g).1).mpr e,g⟩

theorem strategies (a : Tree) (y : Word) :
    seen orbit a y ↔ seen LeftmostH.iter a y :=
  exists_congr fun i => exists_congr fun t => sameTime a t i y

theorem sample (a : Tree) (y : Word) :
    seen orbit a y ↔ ∃ w, Beacon.Answer orbit a w ∧ Standard.out w = y := by
  constructor
  · rintro ⟨i,t,h,r⟩
    obtain ⟨u,v⟩ := (readAt _ _).mp r
    exact ⟨_,⟨i,t,h,u,Interfaces.exactRead t⟩,v⟩
  · rintro ⟨w,⟨i,t,h,u,e⟩,v⟩
    rw [Interfaces.exactRead] at e
    exact ⟨i,t,h,(readAt _ _).mpr ⟨u,by rw [e,v]⟩⟩

def reports (p : Word) (f : Word →. Word) :=
  ∀ x y, y ∈ f x ↔ seen orbit (tree p x) y

/-- No hypothesis about the raw literal, loading or the source table.
    Membership in Part gives uniqueness of the decoded result. -/
theorem reverse {p : Word} {f : Word →. Word} (h : reports p f) : Partrec f :=
  Syntax.decoded (tree p) Standard.out (Result.prim p).to_comp Standard.outPrim.to_comp
    (fun x y => (h x y).trans (sample _ _))

theorem fromLiteral {p : Word} {f : Word →. Word} (g : Result.Graph p f) : reports p f := by
  intro x y
  rw [sample]
  constructor
  · intro j
    exact ⟨_,(g x _).mpr ⟨y,j,rfl⟩,Standard.recoverWord y⟩
  · rintro ⟨w,j,rfl⟩
    obtain ⟨z,k,rfl⟩ := (g x w).mp j
    rw [Standard.recoverWord]
    exact k

theorem stable {a t u : Tree} {f : Word →. Word} {x y : Word}
    (h : JointGraph.Both a (Result.literal f x))
    (p : Free.Path a t) (r : reply t = some y) (q : Free.Path t u) :
    reply u = some y ∧ y ∈ f x := by
  obtain ⟨k,g⟩ := (readAt _ _).mp r
  obtain ⟨o,w,b,d,e⟩ := (h.2 []).2.2.2.1 _ _ p k q
  refine ⟨(readAt _ _).mpr ⟨o,by rw [w,g]⟩,?_⟩
  rw [e,Standard.recoverWord] at g
  exact g ▸ d

end
#print axioms Fixed50.Nine.readAt
#print axioms Fixed50.Nine.sameTime
#print axioms Fixed50.Nine.strategies
#print axioms Fixed50.Nine.sample
#print axioms Fixed50.Nine.reverse
#print axioms Fixed50.Nine.fromLiteral
#print axioms Fixed50.Nine.stable
end Fixed50.Nine
