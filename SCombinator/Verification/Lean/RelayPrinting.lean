import RelayCurtain

/- Expose exactly the intended column. A newly attached label can be
   seen at the endpoint of the step, never inside the preceding tour. -/
namespace Relay.SignalPath
open Bare Bare.Tree Compile Engine
open Drive (Big)
open Stacks (extend)
open Detach (carry Both safeCarry)
open _root_.Relay.Ledger (selected response word marked)
open Contract (chain)
open Rows (Row)
open Blocks (Version)
open Markers (Detached safe)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {l : List Tree} {a d : List Nat} {w o : List Bool}
  {h c y p x : Tree} {b : Bool}

theorem retainCall (g : Placement.Initial v (S ⊛ h ⊛ y ⊛ c)) :
    Placement.Initial v (h ⊛ c) := by
  refine ⟨g.1.1.2.1,g.2.1,?_,?_⟩
  · intro j k
    obtain ⟨_,e,_⟩ := g.2.2.1 j k
    cases e
  · intro j k
    obtain ⟨_,e,_⟩ := g.1.1.2.2.1 j k
    cases e

theorem detach (f : Big c) (g : Front v (S ⊛ h ⊛ y ⊛ c) l a w)
    (r : Both ((y ⊛ c)::l) d o) (inc : a <+: d) (k : 8∉d) :
    Tour a d (chain (S ⊛ h ⊛ y ⊛ c) l) (chain (h ⊛ c) ((y ⊛ c)::l)) ∧
    Front v (h ⊛ c) ((y ⊛ c)::l) d o := by
  have t := Detach.pay h y f l
  have j := Debris.safe t g.2.1
  have h' := (Clean.trace g.2.2.1 t).2
  refine ⟨?_,retainCall g.1,j,h',r,k⟩
  cases t with
  | go a b t =>
    cases t
    exact .go a inc (fun _ q => hide g b q) (.nil _ _)

theorem output (i : Row) (h : Tree)
    (f : Big (carry y p x b)) (s : safe (carry y p x b))
    (g : Front v (stamp i h ⊛ carry y p x b) l a w) :
    ∃ r, Tour a a (chain (stamp i h ⊛ carry y p x b) l)
        (chain (marked i h ⊛ carry y p x b) r) ∧
      Front v (marked i h ⊛ carry y p x b) r a (word i b w) := by
  cases t : i.note with
  | none =>
    have e : stamp i h = marked i h := by simp [stamp,marked,t]
    have o : word i b w = w := by cases b <;> simp [word,t]
    rw [e] at g
    rw [e,o]
    exact ⟨_,.nil _ _,g⟩
  | some z =>
    have e : stamp i h = S ⊛ marked i h ⊛ Lock.tag z := by simp [stamp,marked,t]
    rw [e] at g ⊢
    have r := g.2.2.2.1
    have k : Beacon.Notes (Lock.note z (carry y p x b)::l) (word i b w) := by
      cases b
      · exact .skip z y x r.2
      · rw [word,t];exact .live z y p x r.2
    exact ⟨_,detach f g ⟨.admin _ (Markers.Build.appOK (Markers.Build.tag z) (safeCarry s) f.2).1
      (Placement.tag (V:=.relay) z).2.2 r.1,k⟩ (List.prefix_refl _) g.2.2.2.2⟩

theorem label (i : Row) (h : Tree) (f : Big (carry y p x b))
    (g : Front v (marked i h ⊛ carry y p x b) l a w) (ok : 8∉Detach.log i b a) :
    ∃ r, Tour a (Detach.log i b a) (chain (marked i h ⊛ carry y p x b) l)
        (chain (h ⊛ carry y p x b) r) ∧ Front v (h ⊛ carry y p x b) r (Detach.log i b a) w := by
  unfold marked at g ⊢
  unfold Detach.log at ok ⊢
  by_cases e : i.tag ∈ marks
  · simp only [e,ite_true] at g ok ⊢
    have r := g.2.2.2.1
    have k : Detached (Boot.tail i.tag (carry y p x b)::l)
        (bif b then a++[i.tag] else a) := by
      cases b
      · exact .skip i.tag y x r.1
      · exact .live i.tag y p x e r.1
    have u : a <+: (bif b then a++[i.tag] else a) := by
      cases b; exact List.prefix_refl _; exact ⟨_,rfl⟩
    exact ⟨_,detach f g ⟨k,.admin _ (extend (Well.mark _) f).1.1 r.2⟩ u ok⟩
  · simp only [e,ite_false] at g ⊢
    exact ⟨_,.nil _ _,g⟩

theorem branch (v : Version) (i : Row)
    (f : Big (carry y p x b)) (s : safe (carry y p x b))
    (g : Front v (pen v i ⊛ carry y p x b) l a w) :
    ∃ r, Tour a a (chain (pen v i ⊛ carry y p x b) l)
        (chain (selected v i ⊛ carry y p x b) r) ∧
      Front v (selected v i ⊛ carry y p x b) r a w := by
  unfold pen at g ⊢
  unfold selected
  cases e : i.edges with
  | nil => rw [e] at g;exact ⟨_,.nil _ _,g⟩
  | cons u es =>
    rw [e] at g
    cases es with
    | nil => exact ⟨_,.nil _ _,g⟩
    | cons j js =>
      have k := Markers.Build.appOK (Markers.Guard.write v i.pc j) (safeCarry s) f.2
      have r := g.2.2.2.1
      exact ⟨_,detach f g ⟨.admin _ k.1 (Origin.write (V:=v) v i.pc j).2.2 r.1,
        .admin _ (extend (Fabric.write v i.pc j) f).1.1 r.2⟩ (List.prefix_refl _) g.2.2.2.2⟩

theorem print (v : Version) (i : Row) (u : Big y) (t : Big x) (q : Big p)
    (g : Front v (stamp i (pen v i) ⊛ carry y p x b) l a w)
    (ok : 8∉Detach.log i b a) :
    ∃ r, Tour a (Detach.log i b a) (chain (stamp i (pen v i) ⊛ carry y p x b) l)
      (chain (selected v i ⊛ carry y p x b) r) ∧
      Front v (selected v i ⊛ carry y p x b) r (Detach.log i b a) (word i b w) := by
  have f : Big (carry y p x b) := Stacks.bret u (Ledger.rhs t q b)
  have s := (Detach.under l g.2.1).2.1
  obtain ⟨_,j,h⟩ := output i (pen v i) f s g
  obtain ⟨_,k,d⟩ := label i (pen v i) f h ok
  obtain ⟨r,z,m⟩ := branch v i f s d
  exact ⟨r,j.join (k.join z),m⟩

#print axioms Relay.SignalPath.retainCall
#print axioms Relay.SignalPath.detach
#print axioms Relay.SignalPath.output
#print axioms Relay.SignalPath.label
#print axioms Relay.SignalPath.branch
#print axioms Relay.SignalPath.print
end Relay.SignalPath
