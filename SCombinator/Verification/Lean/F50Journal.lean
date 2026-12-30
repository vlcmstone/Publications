import F50Shell
import F50Sites
import F50Isolation
import F50Gate

/- A local interface for C8-C9. A source visit relates a canonical
   cursor to its initial list of publications. The consumer sees no
   transition table. At the root the list consists of the loading 50. -/
namespace Fixed50.Journal
open Bare Bare.Tree Relay Physical Free
open Relay.Fibre (Live)
open Relay.Look (arms spot Label Hinge)
open Relay.Early (Tour Promise Mount allReady)
open Relay.Canopy (packet)
open Relay.Service (duo)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {z : Word}
  {c : Tape.Cfg n} {ids : List Nat} {x y a b : Tree} {i : Bool}

abbrev Nodes (n : Nat) := Tape.Cfg n → List Nat → Tree → Prop
variable {N : Nodes n}

/- Unfold the terminal cursor instead of invoking either historical
   simulation. There is no row and no remaining choice here. -/
def Done (w : Word) (x : Tree) :=
  (∃ z l, x=chain (app (app OutputGuard.J Beacon.flag) (Start.request z)) l ∧
        Detach.Both l [] w) ∧
  ∀ y, Path x y → Beacon.On y ∧ Interfaces.stream y=w

theorem done {w : Word} (h : Done w x) : Canopy.Done .balanced w x := h

def Arm (N : Nodes n) (p : Fin n) (M : ROM.Machine n)
    (c : Tape.Cfg n) (i : Bool) (x : Tree) :=
  match M i c.q c.a with
  | none => ∃ t, Tour [] [] x t ∧ Done (Cycle.result c) t
  | some (j,r,d) => ∃ t, Tour [] (packet p j r d) x t ∧
      N (Tape.move c j r d) (packet p j r d) t

structure Laws (N : Nodes n) (p : Fin n) (M : ROM.Machine n) (z : Word) : Prop where
  start : ∃ t, Tour [] [50] (Safety.core (channel (file p M) z)) t ∧ N (Contract.input p z) [50] t
  focus : ∀ {c ids x}, N c ids x → 8∉ids ∧
    ∃ (u : Tree) (r : List Tree),
      Tour ids ids x (duo (Gate.arm false u) (Gate.arm true u) r) ∧
      Detach.Both r (ids++[8]) [] ∧ Hinge r ids ∧
      ∀ i, Arm N p M c i (Gate.arm i u)

def Child (N : Nodes n) (p : Fin n) (M : ROM.Machine n) (x : Tree) :=
  ∃ (c : Tape.Cfg n) (i : Bool) (a : Tree), Arm N p M c i a ∧ Path a x

theorem productive (i : Bool) (u : Tree) : Live (Gate.arm i u) :=
  Isolation.write _ _ _

theorem inspect (law : Laws N p M z) (g : N c ids x) (h : Path x y) :
    (Look.scan y).1=ids ∧ (arms (Look.scan y).2=none ∨
      ∃ (u : Tree) (d : Bool → Tree), SignalPath.Next y (d false) (d true) ∧
        ∀ i, Arm N p M c i (Gate.arm i u) ∧ Path (Gate.arm i u) (d i)) := by
  obtain ⟨k,u,r,j,o,b,f⟩ := law.focus g
  rcases j.old.current h with a|⟨w,l,t,m⟩
  · have live := productive false u
    obtain ⟨d,e,s,rfl,i,j,m⟩ := Fibre.pair live a
    obtain ⟨p,q⟩ := SignalPath.stuck (live.down i) k b o m e
    refine ⟨p,.inr ⟨u,(fun v => bif v then e else d),q,?_⟩⟩
    intro bit
    cases bit;exact ⟨f _,i⟩;exact ⟨f _,j⟩
  · exact ⟨m.1.trans (t.eq_of_length_le l.length_le),.inl m.2.1⟩

theorem steady (law : Laws N p M z) (g : N c ids x) :
    Promise (Child N p M) x := by
  obtain ⟨k,u,r,f,o,s,t⟩ := law.focus g
  have m : Mount (duo (Gate.arm false u) (Gate.arm true u) r)
      (Gate.arm false u) (Gate.arm true u) r := by
    refine ⟨rfl,productive false u,?_⟩
    intro l d a b
    rw [Fibre.held k s o d,Look.fork s k]
  apply f.promise
  refine ⟨allReady (fun _ h => .inr (.inl (m.stays _ h))),?_⟩
  intro y h a b e
  obtain ⟨d,j,l,k,i,q,_⟩ := m.down h
  rw [k.read] at e
  cases e
  exact ⟨_,k,⟨c,false,_,t false,i⟩,c,true,_,t true,q⟩

theorem next (law : Laws N p M z) (g : Child N p M x) :
    Promise (Child N p M) x := by
  obtain ⟨c,i,a,h,f⟩ := g
  apply Early.Promise.down _ f
  unfold Arm at h
  split at h
  · obtain ⟨_,t,k⟩ := h
    apply t.promise
    refine ⟨allReady ?_,?_⟩
    · intro y d
      obtain ⟨j,o,_⟩ := Fibre.finish (done k) d
      exact .inr (.inr ⟨congrArg Prod.snd j,o⟩)
    · intro y d a b e
      rw [(Fibre.finish (done k) d).1] at e;contradiction
  · obtain ⟨_,t,k⟩ := h
    exact t.promise (steady law k)

theorem padded (w : Word) (law : Laws N p M z) (g : N c ids x) :
    Promise (Child N p M) (chain x (Screen.extra w)) := by
  obtain ⟨k,u,r,j,o,b,f⟩ := law.focus g
  let d := Gate.arm false u
  let e := Gate.arm true u
  have m : Mount (chain (duo d e r) (Screen.extra w)) d e (r++Screen.extra w) := by
    refine ⟨Growth.cat _ _ _,productive false u,?_⟩
    intro l h a b'
    obtain ⟨_,_,rfl,i,l'⟩ := SignalPath.strip h
    unfold duo
    rw [← Growth.cat,Screen.ignore l',Screen.ignore (w:=w) (same _)]
    exact (Fibre.held k b o i a b').trans
      (by rw [show Look.scan (chain (app d e) r)=(ids,some (app d e)) from Look.fork b k])
  apply Screen.carry w j
  refine ⟨allReady (fun _ h => .inr (.inl (m.stays _ h))),?_⟩
  intro y h a b e'
  obtain ⟨_,_,_,t,i,q,_⟩ := m.down h
  rw [t.read] at e'
  cases e'
  exact ⟨_,t,⟨c,false,_,f false,i⟩,c,true,_,f true,q⟩

theorem active (law : Laws N p M z) (g : N c ids x) : Live x := by
  obtain ⟨_,u,r,j,_⟩ := law.focus g
  exact (((productive false u).ap (Gate.arm true u)).extra r).up j.old.path

theorem site (law : Laws N p M z) (g : Sites.At (atInput p M z) x) :
    Promise (Child N p M) x := by
  induction g with
  | start d =>
    obtain ⟨t,f,k⟩ := law.start
    let w := channel (file p M) z
    exact (Screen.lift w (Screen.carry w f (padded w law k))).down d
  | arm e s j bit ih =>
    obtain ⟨_,_,a,b⟩ := ih.2 _ s.path _ _ j
    cases bit
    · exact next law a
    · exact next law b

theorem localLaw (law : Laws N p M z) : Sites.Local (atInput p M z) := by
  refine ⟨fun h => (site law h).1,?_⟩
  intro x y a b h s j
  obtain ⟨l,m,_⟩ := (site law h).2 _ s.path _ _ j
  exact ⟨l,m⟩

#print axioms Fixed50.Journal.done
#print axioms Fixed50.Journal.productive
#print axioms Fixed50.Journal.inspect
#print axioms Fixed50.Journal.steady
#print axioms Fixed50.Journal.next
#print axioms Fixed50.Journal.padded
#print axioms Fixed50.Journal.active
#print axioms Fixed50.Journal.site
#print axioms Fixed50.Journal.localLaw
end Fixed50.Journal
