import F50Fork
import F50Cofinal

/- Discharge the journal interface on the fixed term, not on an
   observationally equivalent term chosen per address. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical
open Relay.Service (add child duo)
open Relay.Canopy (packet before opened scanStep)
open Relay.Cycle (config)
open Relay.ROM (rename little)
open Relay.Early (Tour)
open Relay.Fresh (Level atLevel)
open Relay.Occurrence (Door)
open Fixed50.Journal (Arm Done)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {z : Word} {ids : List Nat} {x y : Level} {i : Bool}

def Point (p : Fin n) (M : ROM.Machine n) (c : Tape.Cfg n) (ids : List Nat) (x : Level) :=
  ∃ a, Cycle.Represents p (file p M) c a ∧ At rows (.run (Rows.embed a)) ids x

def Next (p : Fin n) (M : ROM.Machine n) (c : Tape.Cfg n) (i : Bool) (x : Level) :=
  match M i c.q c.a with
  | none => ∃ t, Track [] [] x t ∧ Done (Cycle.result c) (atLevel t)
  | some (a,b,d) => ∃ t, Track [] (packet p a b d) x t ∧
      Point p M (Tape.move c a b d) (packet p a b d) t

theorem pre (g : Track [] [] x y) (d : Next p M c i y) :
    Next p M c i x := by
  unfold Next at d ⊢
  cases h : M i c.q c.a with
  | none => rw [h] at d;obtain ⟨_,e,t⟩ := d;exact ⟨_,g.join e,t⟩
  | some t =>
    obtain ⟨z,w,b⟩ := t
    rw [h] at d
    obtain ⟨_,e,t⟩ := d
    exact ⟨_,g.join e,t⟩

theorem routeArm (law : Simulation.Laws) (s : Fin n) (r l : Word) (i : Bool)
    (g : At rows (.run (child (before (Cycle.scan p s r l (file p M))) i)) [] x) :
    Next p M (config s r l) i x := by
  rw [opened] at g
  obtain ⟨y,z,h,q⟩ := ROM.locate p s M (Tape.top r) i []
  unfold Next
  change (match M i s (Tape.top r) with
    | none => ∃ t, Track [] [] x t ∧ Done (Cycle.result (config s r l)) (atLevel t)
    | some (a,b,d) => ∃ t, Track [] (packet p a b d) x t ∧
        Point p M (Tape.move (config s r l) a b d) (packet p a b d) t)
  cases e : M i s (Tape.top r) with
  | none =>
    rw [e,ROM.record] at q
    obtain ⟨t,z'⟩ := Events.absent r y l z
    have path := Events.Trace.join (Events.locate r l q) z'
    obtain ⟨_,f,k⟩ := routeLog law g path (by simp)
    obtain ⟨_,w,j⟩ := endAt law k rfl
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


theorem focus (law : Simulation.Laws) (g : Point p M c ids x) :
    ∃ (u : Tree) (r : Level), Track ids ids x r ∧ Door ids r (fun i => Gate.arm i u) ∧
      Tour ids ids (atLevel r) (duo (Gate.arm false u) (Gate.arm true u) r.2) ∧
      ∀ i, Next p M c i (Gate.arm i u,[]) := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,q,d⟩ := scanStep p s r l (file p M)
  have eq : add ids j=ids := ite_eq_right q
  have no : 8∉ids := by obtain ⟨_,_,_,t,_⟩ := k;exact t.2.2.2.2
  have st : step (.run (Rows.embed (Cycle.scan p s r l (file p M)))) =
      some (j,.run (before (Cycle.scan p s r l (file p M)))) := by rw [continuation,h];rfl
  obtain ⟨_,f,w⟩ := one law k st (by rw [eq];exact no)
  rw [eq] at f w
  obtain ⟨u,tail,b,door,pin,t⟩ := pair law w d rfl
  refine ⟨u,tail,f.join b,door,pin,?_⟩
  intro i
  obtain ⟨_,q,h⟩ := t i
  exact pre q (routeArm law s r l i h)

def node (p : Fin n) (M : ROM.Machine n) : Journal.Nodes n := fun c ids t =>
  ∃ x, Point p M c ids x ∧ t=atLevel x

theorem forget (g : Next p M c i x) : Arm (node p M) p M c i (atLevel x) := by
  unfold Next at g
  unfold Arm
  cases h : M i c.q c.a with
  | none =>
    rw [h] at g
    obtain ⟨_,d,t⟩ := g
    exact ⟨_,d.tour,t⟩
  | some a =>
    obtain ⟨a,b,d⟩ := a
    rw [h] at g
    obtain ⟨_,d,t⟩ := g
    exact ⟨_,d.tour,_,t,rfl⟩

theorem instanceOf (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Journal.Laws (node p M) p M z := by
  constructor
  · obtain ⟨x,q,t⟩ := atStart Result.verified p M z
    exact ⟨_,q,x,⟨_,Cycle.init p M [] z,t⟩,rfl⟩
  · intro c ids t g
    obtain ⟨x,w,rfl⟩ := g
    obtain ⟨u,r,b,h,k,f⟩ := focus Result.verified w
    obtain ⟨_,_,_,_,_,_,o,l,e,_⟩ := h
    exact ⟨e,u,r.2,b.tour.join k,o,l,fun i => forget (f i)⟩

def labels (p : Fin n) (M : ROM.Machine n) :=
  node (ROM.zero p) (Numbering.normalized p M)

theorem renamed (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Journal.Renamed (labels p M) p M z :=
  instanceOf _ _ _

theorem localLaw (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Sites.Local (atInput p M z) := Journal.unname (renamed p M z)

theorem active (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Fibre.Live (atInput p M z) := by
  have law := instanceOf p M z
  obtain ⟨_,f,t⟩ := law.start
  have d := (Journal.active law t).up f.old.path
  let w := channel (file p M) z
  exact (d.extra (extra w)).up (shell w).1.1

#print axioms Fixed50.Screen.pre
#print axioms Fixed50.Screen.routeArm
#print axioms Fixed50.Screen.focus
#print axioms Fixed50.Screen.forget
#print axioms Fixed50.Screen.instanceOf
#print axioms Fixed50.Screen.renamed
#print axioms Fixed50.Screen.localLaw
#print axioms Fixed50.Screen.active
end Fixed50.Screen
