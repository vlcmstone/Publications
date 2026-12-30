import RelayOrigin
import RelayLedger

/- One and the same stack of actual arguments for short output tags and
   long source marks. No test on the contents of the other writer. -/
namespace Relay.Detach
open Bare Bare.Tree Compile Engine Growth Drive Stacks
open _root_.Relay.Ledger (selected response word marked)
open Contract (chain)
open Rows (Row)
open Blocks (Version)
open Markers (Detached safe)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {v : Version} {l : List Tree} {a : List Nat} {w : List Bool}
  {h c y p x : Tree} {b : Bool}

def Both (l : List Tree) (a : List Nat) (w : List Bool) :=
  Detached l a ∧ Beacon.Notes l w

theorem read (g : Both l a w) {r} (d : Free.Rel l r) :
    Markers.read r = a ∧ Lock.read r = w :=
  ⟨Markers.stable g.1 d,Lock.stable g.2.1 d⟩

theorem pay (h k : Tree) (f : Big c) (l : List Tree) :
    LargePath 2 1 (chain (S ⊛ h ⊛ k ⊛ c) l) (chain (h ⊛ c) ((k ⊛ c)::l)) :=
  Drive.append (y:=h ⊛ c ⊛ (k ⊛ c))
    (.go rfl (Start.wide (s:=S ⊛ h ⊛ k ⊛ c) f.2) (.nil _)) l

def carry (y p x : Tree) (b : Bool) := ret y (response p x b)
theorem safeCarry (d : safe (carry y p x b)) : Markers.Build.OK (carry y p x b) := by
  refine ⟨d,fun j e => ?_⟩
  have t := (app.inj e).2
  cases b <;> cases t

def log (i : Row) (b : Bool) (a : List Nat) :=
  if i.tag ∈ marks then bif b then a++[i.tag] else a else a

theorem output (i : Row) (h : Tree)
    (f : Big (carry y p x b)) (s : safe (carry y p x b)) (g : Both l a w) :
    ∃ r, Both r a (word i b w) ∧
      LargePath 2 (if i.note.isSome then 1 else 0)
        (chain (stamp i h ⊛ carry y p x b) l)
        (chain (marked i h ⊛ carry y p x b) r) := by
  cases t : i.note with
  | none =>
    have e : stamp i h = marked i h := by simp [stamp,marked,t]
    have o : word i b w = w := by cases b <;> simp [word,t]
    rw [e,o]
    exact ⟨_,g,.nil _⟩
  | some z =>
    have e : stamp i h = S ⊛ marked i h ⊛ Lock.tag z := by simp [stamp,marked,t]
    rw [e]
    have k : Beacon.Notes (Lock.note z (carry y p x b)::l) (word i b w) := by
      cases b
      · exact .skip z y x g.2
      · rw [word,t]
        exact .live z y p x g.2
    exact ⟨_,⟨.admin _ (Markers.Build.appOK (Markers.Build.tag z) (safeCarry s) f.2).1
      (Placement.tag (V:=.relay) z).2.2 g.1,k⟩,pay _ _ f _⟩

theorem label (i : Row) (h : Tree)
    (f : Big (carry y p x b)) (g : Both l a w) :
    ∃ r, Both r (log i b a) w ∧
      LargePath 2 (if i.tag ∈ marks then 1 else 0)
        (chain (marked i h ⊛ carry y p x b) l)
        (chain (h ⊛ carry y p x b) r) := by
  unfold marked log
  by_cases e : i.tag ∈ marks
  · simp only [e,ite_true]
    have k : Detached (Boot.tail i.tag (carry y p x b)::l)
        (bif b then a++[i.tag] else a) := by
      cases b
      · exact .skip i.tag y x g.1
      · exact .live i.tag y p x e g.1
    exact ⟨_,⟨k,.admin _ (extend (Well.mark _) f).1.1 g.2⟩,pay _ _ f _⟩
  · simp only [e,ite_false]
    exact ⟨_,g,.nil _⟩

theorem branch (v : Version) (i : Row)
    (f : Big (carry y p x b)) (s : safe (carry y p x b)) (g : Both l a w) :
    ∃ r, Both r a w ∧ LargePath 2 (if 2 ≤ i.edges.length then 1 else 0)
      (chain (pen v i ⊛ carry y p x b) l)
      (chain (selected v i ⊛ carry y p x b) r) := by
  unfold pen selected
  cases i.edges with
  | nil => exact ⟨_,g,.nil _⟩
  | cons e es =>
    cases es with
    | nil => exact ⟨_,g,.nil _⟩
    | cons j js =>
      simp only [List.length_cons,Nat.succ_le_succ_iff,Nat.zero_le,ite_true]
      have k := Markers.Build.appOK (Markers.Guard.write v i.pc j) (safeCarry s) f.2
      exact ⟨_,⟨.admin _ k.1 (Origin.write (V:=v) v i.pc j).2.2 g.1,
        .admin _ (extend (Fabric.write v i.pc j) f).1.1 g.2⟩,pay _ _ f _⟩

def cost (i : Row) := (if i.note.isSome then 1 else 0) +
  (if i.tag ∈ marks then 1 else 0) + (if 2 ≤ i.edges.length then 1 else 0)

theorem route (v : Version) (i : Row) (u : Big y) (t : Big x) (q : Big p)
    (s : safe (carry y p x b)) (g : Both l a w) :
    ∃ r, Both r (log i b a) (word i b w) ∧ LargePath 2 (cost i)
      (chain (stamp i (pen v i) ⊛ carry y p x b) l)
      (chain (selected v i ⊛ carry y p x b) r) := by
  have f : Big (carry y p x b) := bret u (Ledger.rhs t q b)
  obtain ⟨_,j,h⟩ := output i (pen v i) f s g
  obtain ⟨_,k,d⟩ := label i (pen v i) f j
  obtain ⟨r,z,m⟩ := branch v i f s k
  exact ⟨r,z,Drive.comp (Drive.comp h d) m⟩

theorem bound (i : Row) (h : i ∈ Rows.rows) : cost i ≤ 2 := by
  have z : Rows.rows.all (fun e => decide (cost e ≤ 2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp z i h)

theorem under {t : Tree} (r : List Tree) (s : safe (chain t r)) : safe t := by
  induction r generalizing t with
  | nil => exact s
  | cons j r ih => exact (ih (t:=t ⊛ j) s).1

theorem physical (v : Version) (i : Row) (m : i ∈ Rows.rows) (rom input : List Bool)
    (u : Big y) (t : Big x) (q : Big p) (g : Both l a w)
    (d : Free.Path (machine v rom input) (chain (stamp i (pen v i) ⊛ carry y p x b) l)) :
    cost i ≤ 2 ∧ ∃ r, (∀ z, Free.Rel r z →
      Markers.read z = log i b a ∧ Lock.read z = word i b w) ∧
      LargePath 2 (cost i) (chain (stamp i (pen v i) ⊛ carry y p x b) l)
        (chain (selected v i ⊛ carry y p x b) r) := by
  have s := under l (Markers.Guard.physical v rom input d)
  obtain ⟨r,j,k⟩ := route v i u t q s.2.1 g
  exact ⟨bound i m,r,fun _ e => read j e,k⟩

#print axioms Relay.Detach.read
#print axioms Relay.Detach.output
#print axioms Relay.Detach.label
#print axioms Relay.Detach.branch
#print axioms Relay.Detach.route
#print axioms Relay.Detach.bound
#print axioms Relay.Detach.physical
end Relay.Detach
