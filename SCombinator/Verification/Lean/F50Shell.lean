import F50Screen

/- The second protected field is the zero pad, which is not an edit.
   Do not insert it into Markers.Detached. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical Free
open Fixed50.Placement (Initial)
open Relay.SignalPath (automatic warm split)
open Relay.Early (Promise Tour Uniform)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {x y z p d : Tree} {w : Word} {ids js : List Nat} {P : Tree → Prop}

theorem padded (g : Initial x) (h : Markers.safe x)
    (e : Rel (args (app x (Boot.pad d)) []) (args y [])) : Look.scan y=([],none) := by
  obtain ⟨_,_,rfl,u,f⟩ := split (x:=x) (l:=[Boot.pad d]) e
  cases f with
  | cons j f =>
    cases f
    obtain ⟨_,_,rfl,o,g'⟩ := Shield.pair j
    obtain ⟨_,_,rfl,t,_⟩ := Shield.pair g'
    rw [Look.cons,Markers.stiff 0 o,Shield.fixed t]
    simp only [chain,List.foldl_nil]
    rw [Look.scan,Fibre.zeroTag]
    exact unseen g h u

def StartAt (x y : Tree) :=
  Path x y ∧ ∀ z, Path x z → Path y z ∨ Look.scan z=([],none)

theorem startAt (f : Initial (Boot.seed p d)) (h : Markers.safe (Boot.seed p d)) :
    StartAt (Boot.seed p d) (app (app (BinaryShell.core p d) (BinaryShell.residue p d)) (Boot.pad d)) ∧
    Initial (BinaryShell.core p d) := by
  have a : H (Boot.seed p d)=some (app (BinaryShell.seed p d) (Boot.pad d)) := rfl
  have b : H (app (BinaryShell.seed p d) (Boot.pad d))=
      some (app (BinaryShell.mid p d) (Boot.pad d)) := rfl
  have c : H (app (BinaryShell.mid p d) (Boot.pad d))=
      some (app (app (BinaryShell.core p d) (BinaryShell.residue p d)) (Boot.pad d)) := rfl
  have e : Initial (BinaryShell.seed p d) := retainCall (h:=BinaryShell.program p)
    (y:=Boot.marker 0) (c:=BinaryShell.data d) f
  have s := Markers.closed (headStep a) h
  have w := warm p d
  have g : Initial (app (BinaryShell.core p d) (BinaryShell.residue p d)) := many w s.1 e
  refine ⟨⟨.more (headStep a) (.more (headStep b) (.more (headStep c) (.nil _))),?_⟩,g.1⟩
  intro t r
  rcases Cone.splitPath r with u|⟨_,i,j⟩
  · exact .inr (unseen f h u)
  rw [a] at i;cases i
  rcases Cone.splitPath j with u|⟨_,i,j⟩
  · exact .inr (padded e s.1 u)
  rw [b] at i;cases i
  rcases Cone.splitPath j with u|⟨_,i,j⟩
  · have step : Veil.Closed (BinaryShell.seed p d) (BinaryShell.mid p d) := by
      apply automatic rfl;right;intro i e;cases e
    exact .inr (padded (close step s.1 e) (Markers.closed step.step s.1) u)
  · rw [c] at i;cases i;exact .inl j


def extra (w : Word) :=
  [BinaryShell.residue controller (Safety.body w),Boot.pad (Safety.body w)]

theorem shell (w : Word) :
    StartAt (seed w) (chain (Safety.core w) (extra w)) ∧ Initial (Safety.core w) :=
  startAt (p:=controller) (d:=Safety.body w) (Fixed50.Origin.owner_seed w)
    (Fixed50.Guard.ownerSafe w)

theorem clean (w : Word) : Markers.safe (chain (Safety.core w) (extra w)) :=
  Fixed50.Guard.physical w (shell w).1.1

theorem ignore {r : List Tree} (g : Rel (extra w) r) (y : Tree) :
    Look.scan (chain y r) = Look.scan y := by
  have k : Markers.safe (BinaryShell.residue controller (Safety.body w)) := (clean w).1.2.1
  unfold extra at g
  cases g with
  | cons e f =>
    have plain := Markers.forever e k (by intro i t;cases t)
    cases f with
    | cons j f =>
      cases f
      obtain ⟨_,_,rfl,u,g⟩ := Shield.pair j
      obtain ⟨_,_,rfl,t,_⟩ := Shield.pair g
      rw [Look.cons,Look.cons,Markers.stiff 0 u,Shield.fixed t]
      simp only [chain,List.foldl_nil]
      rw [Look.scan,Fibre.zeroTag]
      exact Look.clear _ plain y

theorem lift (w : Word) (ans : Promise P (chain (Safety.core w) (extra w))) :
    Promise P (seed w) := by
  let p := controller
  let d := Safety.body w
  have h := Fixed50.Origin.owner_seed w
  have g := Fixed50.Guard.ownerSafe w
  have a : H (Boot.seed p d)=some (app (BinaryShell.seed p d) (Boot.pad d)) := rfl
  have b : H (app (BinaryShell.seed p d) (Boot.pad d))=
      some (app (BinaryShell.mid p d) (Boot.pad d)) := rfl
  have c : H (app (BinaryShell.mid p d) (Boot.pad d))=
      some (app (app (BinaryShell.core p d) (BinaryShell.residue p d)) (Boot.pad d)) := rfl
  have e : Initial (BinaryShell.seed p d) := retainCall (h:=BinaryShell.program p)
    (y:=Boot.marker 0) (c:=BinaryShell.data d) h
  have z := Markers.closed (headStep a) g
  have step : Veil.Closed (BinaryShell.seed p d) (BinaryShell.mid p d) := by
    apply automatic rfl;right;intro i e;cases e
  apply Promise.before a (.inl (fun _ u => congrArg Prod.snd (unseen h g u)))
  apply Promise.before b (.inl (fun _ u => congrArg Prod.snd (padded e z.1 u)))
  exact Promise.before c (.inl (fun _ u => congrArg Prod.snd
    (padded (close step z.1 e) (Markers.closed step.step z.1) u))) ans

theorem wrap (w : Word) (e : Uniform x) : Uniform (chain x (extra w)) := by
  rcases e with e|e
  · left
    intro y f
    obtain ⟨_,_,rfl,u,d⟩ := SignalPath.split f
    rw [ignore d]
    exact e _ u
  · right
    intro y f
    obtain ⟨_,_,rfl,u,d⟩ := SignalPath.split f
    unfold Early.Three
    rw [ignore d]
    exact e _ u

theorem carry (w : Word) (t : Tour ids js x y) (g : Promise P (chain y (extra w))) :
    Promise P (chain x (extra w)) := by
  induction t with
  | nil => exact g
  | go h _ t _ ih =>
    exact Promise.before (Growth.delta h _).1 (wrap w t.uniform) (ih g)

theorem walkExtra {n : Nat} {r : List Tree} (g : Rel (extra w) r) (q : Fin n) (s : Word)
    (c : Tape.Cfg n) (y : Tree) :
    Look.walk q s c (chain y r)=Look.walk q s c y := by
  cases s with
  | nil => rfl
  | cons i s => simp only [Look.walk,ignore g]

#print axioms Fixed50.Screen.padded
#print axioms Fixed50.Screen.startAt
#print axioms Fixed50.Screen.shell
#print axioms Fixed50.Screen.clean
#print axioms Fixed50.Screen.ignore
#print axioms Fixed50.Screen.lift
#print axioms Fixed50.Screen.wrap
#print axioms Fixed50.Screen.carry
#print axioms Fixed50.Screen.walkExtra
end Fixed50.Screen
