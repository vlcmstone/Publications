import F50Main
import F50Detector
import F50Constants

/- Erase the literal frame explicitly and use the fixed nine-state
   algebra. An empty answer is some [], never none. -/
namespace Fixed50.Observable
open Bare Relay Physical Free
open Beacon (On detect)
open Growth (leaves)
open Relay.Parity (encoded)
open Relay.JointGraph (Both)
open LinearBridge (literal)
open Fixed50.Result (tree)
open Fixed50.Main (transduce)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {a t u v : Tree} {i j : Nat} {f : Word →. Word} {x y w p : Word}

def read (t : Tree) : Option Word :=
  match detect t with
  | .yes => some (Standard.out (Interfaces.stream t))
  | _ => none

def decodeBits (b : Word) : Option Word := Character.decode (transduce b)

theorem readAt (t : Tree) (y : Word) :
    read t=some y ↔ On t ∧ Standard.out (Interfaces.stream t)=y := by
  rw [← Beacon.correct]
  unfold read
  cases detect t <;> simp

theorem absent (t : Tree) : read t=none ↔ ¬On t := by
  rw [← Beacon.correct]
  unfold read
  cases detect t <;> simp

theorem sealed (b y : Word) : decodeBits b=some y ↔ transduce b=Character.output y :=
  Character.checked _ _

theorem silent {b : Word} (h : 3 ∉ transduce b) : decodeBits b=none := by
  cases e : decodeBits b with
  | none => rfl
  | some y =>
    have u := (sealed b y).mp e
    exact (h (by rw [u,Character.output];simp)).elim

theorem dataWidth (x : Word) : (Standard.input x).length=26*(x.length+2) := by
  have t : ∀ w : Word, (Input.raw w).length=2*w.length := by
    intro w
    have e := lengthChannel w []
    unfold channel at e
    rw [List.length_append,List.length_cons,List.length_nil] at e
    omega
  rw [Standard.input,t,← LinearBridge.substitution,LinearBridge.linear]
  omega

theorem physicalSize (p x : Word) :
    SizeH.nodes (tree p x)=1315677+1296*p.length+16848*(x.length+2) ∧
    height (tree p x)=4347+60*p.length+780*(x.length+2) := by
  obtain ⟨h,r⟩ := Physical.framed p (Standard.input x)
  rw [dataWidth,← Nat.mul_assoc] at h r
  exact ⟨h,r⟩

theorem persisted (h : Both a (encoded f x)) (q : Path a t)
    (j : read t=some y) (r : Path t u) : read u=some y ∧ y ∈ f x := by
  obtain ⟨k,g⟩ := (readAt _ _).mp j
  obtain ⟨o,w,b,d,e⟩ := (h.2 []).2.2.2.1 _ _ q k r
  refine ⟨(readAt _ _).mpr ⟨o,by rw [w,g]⟩,?_⟩
  rw [e,Standard.recoverWord] at g
  exact g ▸ d

theorem freeGraph (h : Both a (encoded f x)) (y : Word) :
    y ∈ f x ↔ ∃ t, Path a t ∧ read t=some y := by
  constructor
  · intro j
    obtain ⟨b,q,o,r⟩ := (h.2 (literal y)).2.2.1.mp ⟨y,j,rfl⟩
    exact ⟨b,q,(readAt _ _).mpr ⟨o,by rw [r,Standard.recoverWord]⟩⟩
  · rintro ⟨b,q,r⟩
    exact (persisted h q r (.nil _)).2

theorem directGraph (h : Both a (encoded f x)) (y : Word) :
    y ∈ f x ↔ ∃ i t, orbit a i=some t ∧ LeftmostH.iter a i=some t ∧ read t=some y := by
  constructor
  · intro j
    obtain ⟨i,t,e,l,_,q,r,_⟩ := (BinaryLift.first h.1 (literal y)).2.2.mp ⟨y,j,rfl⟩
    exact ⟨i,t,e,l,(readAt _ _).mpr ⟨q,by rw [r,Standard.recoverWord]⟩⟩
  · rintro ⟨_,_,u,_,e⟩
    exact (freeGraph h y).mpr ⟨_,Free.path u,e⟩

theorem bitGraph (h : Numeric.sync a (encoded f x)) (y : Word) :
    y ∈ f x ↔ ∃ i, decodeBits (Witness.sample a i)=some y := by
  simp only [sealed]
  exact Stream.decoded h y

end

#print axioms Fixed50.Observable.readAt
#print axioms Fixed50.Observable.absent
#print axioms Fixed50.Observable.sealed
#print axioms Fixed50.Observable.silent
#print axioms Fixed50.Observable.dataWidth
#print axioms Fixed50.Observable.physicalSize
#print axioms Fixed50.Observable.persisted
#print axioms Fixed50.Observable.freeGraph
#print axioms Fixed50.Observable.directGraph
#print axioms Fixed50.Observable.bitGraph
end Fixed50.Observable
