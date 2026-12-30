import F50TurnCost
import F50Result

/- The core can start from any implementation satisfying the required
   future questions. Only the canonical, effectively encodable seed is
   used in the converse. Timing and growth parity require separate laws. -/
namespace Fixed50.Replacement
open Bare Relay Physical
open Fixed50.Protocol (At)
open Relay.JointGraph (Both)
open Fixed50.Result (tree literal)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Rep (s : Config) (x : Tree) := ∃ r, At rows s r x
def Entry (p z : Word) (a : Tree) :=
  ∃ k x, Beacon.Trace k a x ∧ Rep (start p z) x

variable {s u : Config} {i : Nat} {x y : Tree} {p z : Word}

theorem actual (p z : Word) : Entry p z (Safety.core (channel p z)) := by
  obtain ⟨x,g,h⟩ := Protocol.startAt p z
  exact ⟨10,x,g,_,h⟩

theorem reach (h : Entry p z x) :
    ∃ k y, Beacon.Trace k x y ∧ Rep (scan p z) y := by
  obtain ⟨n,y,tr,r,a⟩ := h
  obtain ⟨_,_,_,_,e,b⟩ := TurnCost.duration (Price.quiet (loading p z).1) a
  exact ⟨_,_,tr.comp e,_,b⟩

theorem old {a b : Rows.State} (h : Rep (.run a) x) (g : Rows.step a = some (i,b)) :
    ∃ m y, 0 < m ∧ Beacon.Trace m x y ∧ Rep (.run b) y := by
  have e : step (.run a) = some (i,.run b) := by rw [continuation,g];rfl
  obtain ⟨_,d⟩ := h
  obtain ⟨m,y,w,k,_,t,u⟩ := TurnCost.advance d e
  exact ⟨m,y,by omega,t,w,u⟩

theorem walk {a b : Rows.State} (h : Rep (.run a) x) (g : Rows.Path a b) :
    ∃ m y, Beacon.Trace m x y ∧ Rep (.run b) y := by
  induction g generalizing x with
  | nil => exact ⟨0,x,.nil _,h⟩
  | cons _ e _ ih =>
    obtain ⟨_,_,_,q,h'⟩ := old h e
    obtain ⟨_,_,r,k⟩ := ih h'
    exact ⟨_,_,q.comp r,k⟩

theorem turn {a b} (h : Rep (.run (Rows.embed a)) x) (g : Cycle.Turn false a b) :
    ∃ n y, 2 ≤ n ∧ Beacon.Trace n x y ∧ Rep (.run (Rows.embed b)) y := by
  obtain ⟨_,_,_,i,f,k⟩ := Rows.turn g
  obtain ⟨m,_,t,d,e⟩ := old h i
  obtain ⟨c,_,b,u,h'⟩ := old e f
  obtain ⟨j,_,r,w⟩ := walk h' k
  exact ⟨m+(c+j),_,by omega,d.comp (u.comp r),w⟩

def realize (h : Entry p z x) :
    Refine.Realization x (Decision.atRow .scan [] z [] [] p []) where
  rep s a := Rep (.run (Rows.embed s)) a
  init := reach h
  active _ _ a := by obtain ⟨_,u⟩ := a; exact Protocol.active u
  move _ _ _ a g _ := by
    obtain ⟨n,y,b,e,k⟩ := turn a g
    exact ⟨n,y,by omega,e,k⟩
  stop _ u _ a g d := by
    obtain ⟨_,_,_,e,_,k⟩ := turn a g
    have t : (Rows.embed u).pc = .stop := by change Rows.label u.p = _;rw [d];rfl
    obtain ⟨_,_,_,f,v⟩ := TurnCost.terminal k t
    exact Refine.prepend (e.comp f) v

theorem source {n : Nat} (q : Fin n) (M : ROM.Machine n)
    (h : Entry (file q M) z x) :
    BinaryLift.Source x (LogProof.Result (M false) (Contract.input q z)) :=
  Refine.source q M [] z (realize h)

theorem graph {R : Word → Prop} (d : BinaryLift.Source x R) : Both x R := by
  refine ⟨d,fun y => ?_⟩
  obtain ⟨h,l,e,g⟩ := BinaryLift.functional d y
  obtain ⟨a,b,c⟩ := BinaryLift.first d y
  exact ⟨h,l,e,g,a,b,c,BinaryLift.eventual d y,BinaryLift.parallel d y⟩

def Robust (f : Word →. Word) : Prop :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
    let p := file q (Blocks.twin T)
    ∀ x, Both (tree p x) (literal f x) ∧
      ∀ a, Entry p (Standard.input x) a → Both a (literal f x)

theorem substitute {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word)
    {R : Word → Prop} (d : ∀ w, LogProof.Result (M false) (Contract.input q z) w ↔ R w) :
    Both (atInput q M z) R ∧ ∀ a, Entry (file q M) z a → Both a R := by
  have eq : LogProof.Result (M false) (Contract.input q z) = R :=
    funext (fun w => propext (d w))
  rw [← eq]
  exact ⟨graph (Boot.source (source q M (actual (file q M) z))),
    fun _ h => graph (source q M h)⟩

theorem equivalence (f : Word →. Word) : Partrec f ↔ Robust f := by
  constructor
  · intro h
    obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
    refine ⟨n+n,PostBridge.compile M,PostBridge.base q,fun x => ?_⟩
    exact substitute (PostBridge.base q) (Blocks.twin (PostBridge.compile M)) (Standard.input x)
      (R:=literal f x) (fun w => (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w))
  · rintro ⟨n,T,q,h⟩
    exact Result.reverse (p:=file q (Blocks.twin T)) (fun x w => ((h x).1.2 w).1.symm)

end

#print axioms Fixed50.Replacement.actual
#print axioms Fixed50.Replacement.reach
#print axioms Fixed50.Replacement.old
#print axioms Fixed50.Replacement.walk
#print axioms Fixed50.Replacement.turn
#print axioms Fixed50.Replacement.source
#print axioms Fixed50.Replacement.graph
#print axioms Fixed50.Replacement.substitute
#print axioms Fixed50.Replacement.equivalence
end Fixed50.Replacement
