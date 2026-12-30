import F50ScreenMachine

/- Short notes and long markers are detached separately. Even the
   unused high arm on a failed test has a physical argument. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical
open Relay.Drive (Big)
open Relay.Stacks (extend)
open Relay.Detach (carry Both safeCarry)
open Relay.Ledger (response word marked)
open Relay.Rows (Row)
open Relay.Compile (marks)
open Relay.Markers (Detached safe)
open Relay.Fresh (Level)
open Trial (selected)
open Safety (metadata)
open Contract (chain)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2200000
set_option maxRecDepth 12288
variable {l : List Tree} {a d : List Nat} {w o : Word} {h c y p x : Tree} {b : Bool}

theorem detach (f : Big c) (g : Front (S ⊛ h ⊛ y ⊛ c) l a w)
    (r : Both ((y ⊛ c)::l) d o) (inc : a <+: d) (k : 8∉d) :
    Track a d ((S ⊛ h ⊛ y ⊛ c),l) ((h ⊛ c),((y ⊛ c)::l)) ∧
    Front (h ⊛ c) ((y ⊛ c)::l) d o := by
  have t := Detach.pay h y f l
  have j := Debris.safe t g.2.1
  have h' := (Clean.trace g.2.2.1 t).2
  refine ⟨?_,retainCall g.1,j,h',r,k⟩
  cases t with
  | go a b t =>
    cases t
    exact markStep g a b inc

theorem output (i : Row) (h : Tree)
    (f : Big (Relay.Detach.carry y p x b)) (s : safe (Relay.Detach.carry y p x b))
    (g : Front (Compile.stamp i h ⊛ Relay.Detach.carry y p x b) l a w) :
    ∃ r, Track a a ((Compile.stamp i h ⊛ Relay.Detach.carry y p x b),l)
        ((marked i h ⊛ Relay.Detach.carry y p x b),r) ∧
      Front (marked i h ⊛ Relay.Detach.carry y p x b) r a (word i b w) := by
  cases t : i.note with
  | none =>
    have e : Compile.stamp i h = marked i h := by simp [Compile.stamp,marked,t]
    have o : word i b w = w := by cases b <;> simp [word,t]
    rw [e] at g
    rw [e,o]
    exact ⟨_,.refl _ _,g⟩
  | some z =>
    have e : Compile.stamp i h = S ⊛ marked i h ⊛ Lock.tag z := by simp [Compile.stamp,marked,t]
    rw [e] at g ⊢
    have r := g.2.2.2.1
    have k : Beacon.Notes (Lock.note z (Relay.Detach.carry y p x b)::l) (word i b w) := by
      cases b
      · exact .skip z y x r.2
      · rw [word,t];exact .live z y p x r.2
    exact ⟨_,detach f g ⟨.admin _ (Markers.Build.appOK (Markers.Build.tag z) (safeCarry s) f.2).1
      (Fixed50.Placement.tag z).2.2 r.1,k⟩ (List.prefix_refl _) g.2.2.2.2⟩

theorem label (i : Row) (h : Tree) (f : Big (Relay.Detach.carry y p x b))
    (g : Front (marked i h ⊛ Relay.Detach.carry y p x b) l a w) (ok : 8∉Detach.log i b a) :
    ∃ r, Track a (Detach.log i b a) ((marked i h ⊛ Relay.Detach.carry y p x b),l)
        ((h ⊛ Relay.Detach.carry y p x b),r) ∧ Front (h ⊛ Relay.Detach.carry y p x b) r (Detach.log i b a) w := by
  unfold marked at g ⊢
  unfold Detach.log at ok ⊢
  by_cases e : i.tag ∈ marks
  · simp only [e,ite_true] at g ok ⊢
    have r := g.2.2.2.1
    have k : Detached (Boot.tail i.tag (Relay.Detach.carry y p x b)::l)
        (bif b then a++[i.tag] else a) := by
      cases b
      · exact .skip i.tag y x r.1
      · exact .live i.tag y p x e r.1
    have u : a <+: (bif b then a++[i.tag] else a) := by
      cases b; exact List.prefix_refl _; exact ⟨_,rfl⟩
    exact ⟨_,detach f g ⟨k,.admin _ (extend (Well.mark _) f).1.1 r.2⟩ u ok⟩
  · simp only [e,ite_false] at g ⊢
    exact ⟨_,.refl _ _,g⟩

theorem branch (i : Line)
    (f : Big (Relay.Detach.carry y p x b)) (s : safe (Relay.Detach.carry y p x b))
    (g : Front (pen i ⊛ Relay.Detach.carry y p x b) l a w) :
    ∃ r, Track a a ((pen i ⊛ Relay.Detach.carry y p x b),l)
        ((selected i ⊛ Relay.Detach.carry y p x b),r) ∧
      Front (selected i ⊛ Relay.Detach.carry y p x b) r a w := by
  unfold pen at g ⊢
  unfold selected
  cases e : i.edges with
  | nil => rw [e] at g;exact ⟨_,.refl _ _,g⟩
  | cons u es =>
    rw [e] at g
    cases es with
    | nil => exact ⟨_,.refl _ _,g⟩
    | cons j js =>
      have k := Markers.Build.appOK (Fixed50.Guard.write i.phase j) (safeCarry s) f.2
      have r := g.2.2.2.1
      exact ⟨_,detach f g ⟨.admin _ k.1 (Fixed50.Origin.write i.phase j).2.2 r.1,
        .admin _ (extend (Safety.write i.phase j).1 f).1.1 r.2⟩ (List.prefix_refl _) g.2.2.2.2⟩

theorem print (i : Line) (u : Big y) (t : Big x) (q : Big p)
    (g : Front (Physical.stamp i (pen i) ⊛ Relay.Detach.carry y p x b) l a w)
    (ok : 8∉Detach.log (metadata i) b a) :
    ∃ r, Track a (Detach.log (metadata i) b a) ((Physical.stamp i (pen i) ⊛ Relay.Detach.carry y p x b),l)
      ((selected i ⊛ Relay.Detach.carry y p x b),r) ∧
      Front (selected i ⊛ Relay.Detach.carry y p x b) r (Detach.log (metadata i) b a) (word (metadata i) b w) := by
  have f : Big (Relay.Detach.carry y p x b) := Stacks.bret u (Ledger.rhs t q b)
  have s := (Detach.under l g.2.1).2.1
  obtain ⟨_,j,h⟩ := output (metadata i) (pen i) f s g
  obtain ⟨_,k,d⟩ := label (metadata i) (pen i) f h ok
  obtain ⟨r,z,m⟩ := branch i f s d
  exact ⟨r,j.join (k.join z),m⟩

#print axioms Fixed50.Screen.detach
#print axioms Fixed50.Screen.output
#print axioms Fixed50.Screen.label
#print axioms Fixed50.Screen.branch
#print axioms Fixed50.Screen.print
end Fixed50.Screen
