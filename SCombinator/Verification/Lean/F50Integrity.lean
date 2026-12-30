import F50Origin
import RelayAttribution

namespace Fixed50.Integrity
open Bare Bare.Tree Relay Physical Input Free
open Relay.Preserve (Rigid Fixed make aa bb gg nil cons cat binary asFixed bsFixed)
open Relay.Attribution (Proper packed)
open Relay.Projection (PartOf)
open Relay.Compile (marks)
open Relay.Birth (Fired)
open Relay.Markers (note)
open LeftmostH (Step)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

attribute [local simp] Preserve.nil Preserve.cons Preserve.cat aa bb gg asFixed bsFixed
theorem emitOK (e : Edit) : Rigid (emitter e) := by
  cases e with
  | old e => exact Attribution.emitOK .balanced e
  | two => exact Attribution.emitOK .balanced .keep

theorem asked (i : Line) (pos gap : Nat) :
    Fixed (ask i pos gap).front := by
  unfold ask
  dsimp only
  exact cons.mpr ⟨make bb (by simp),nil⟩
theorem lanes (p : Phase) (e : Edit) (n gap j : Nat) :
    Fixed (lane p e n gap j).front := by
  unfold lane
  dsimp only
  exact cons.mpr ⟨make bb (by simp [emitOK]),bsFixed _⟩

theorem guarding (q : Phase) (pos gap : Nat) (t : List Line) :
    Proper (guards q pos gap t).1 := by
  induction t generalizing pos gap with
  | nil => intro p h; cases h
  | cons i t ih =>
    rw [guards]
    split
    · intro p h
      rcases List.mem_cons.mp h with rfl|u
      · exact asked _ _ _
      · exact ih _ _ p u
    · exact ih _ _
theorem plans (p : Phase) (e : Action) : Attribution.Proper (plan p e) := by
  intro t h
  unfold plan at h
  rcases List.mem_append.mp h with u|u
  · exact (guarding _ _ _ _ t u)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    exact (lanes _ _ _ _ _)
theorem write (p : Phase) (e : Action) : Rigid (writer p e) :=
  make aa (cat.mpr (packed _ true 0 (plans p e)))
theorem fixedPen (j : Line) : Rigid (pen j) := by
  unfold pen
  split
  · exact aa
  · exact write _ _
  · exact binary (write _ _) (write _ _)

theorem unique {j k : Line} (hj : j ∈ rows) (hk : k ∈ rows) (e : j.tag=k.tag) : j=k := by
  have inj (l : List Line) (d : (l.map Line.tag).Nodup) (a : j ∈ l) (b : k ∈ l) : j=k := by
    induction l with
    | nil => cases a
    | cons h t ih =>
      rw [List.map_cons,List.nodup_cons] at d
      rcases List.mem_cons.mp a with rfl|u <;> rcases List.mem_cons.mp b with rfl|w
      · rfl
      · exact (d.1 (List.mem_map.mpr ⟨_,w,e.symm⟩)).elim
      · exact (d.1 (List.mem_map.mpr ⟨_,u,e⟩)).elim
      · exact ih d.2 u w
  exact inj rows inventory.2.1 hj hk

theorem physical (w : Word) {t a : Tree} {i : Nat}
    (p : Path (seed w) t) (u : PartOf t a) (n : note a = some i) :
    i ∈ marks ∧ ∃ j ∈ rows, j.tag=i ∧ (∀ k ∈ rows, k.tag=i → k=j) ∧
      ∃ b c x y, Path (seed w) b ∧ Fired i (pen j) x b c ∧
        Step b c ∧ Path c t ∧ a=Boot.tail i y ∧ Path x y := by
  obtain ⟨m,j,b,c,f,x,y,l,g,z,d,h,q,s,e⟩ := Fixed50.Origin.sound w p u n
  have a := fixedPen j f z
  subst f
  exact ⟨m,j,l,g,fun _ k r => unique k l (r.trans g.symm),b,c,x,y,d,h,h.actual,q,s,e⟩

#print axioms Fixed50.Integrity.write
#print axioms Fixed50.Integrity.fixedPen
#print axioms Fixed50.Integrity.unique
#print axioms Fixed50.Integrity.physical
end Fixed50.Integrity
