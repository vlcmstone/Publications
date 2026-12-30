import RelayOrigin
import RelayPreserve

/- Rigidity of the physical writers removes the last developmental
   qualification from the source-row witness. -/
namespace Relay.Attribution
open Bare Bare.Tree OutputGuard Input Rows Packets Compile Birth Free _root_.Relay.Preserve
open LeftmostH (Step)
open Blocks (Version digit)
open Projection (PartOf)
open Markers (note)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
attribute [local simp] Preserve.nil Preserve.cons Preserve.cat aa bb gg asFixed bsFixed
@[simp] theorem ma (n : Nat) : Fixed (mass A n) := copies aa n
@[simp] theorem mb (n : Nat) : Fixed (mass B n) := copies bb n
theorem leadOK (v : Version) (x : Bool) : Fixed (lead v x) := by
  have h : Rigid (op A [A,A]) := make aa (by simp)
  cases v <;> cases x <;> simp [lead,h]
theorem emitOK (v : Version) (e : Edit) : Rigid (emitter v e) := by
  cases e <;> unfold emitter <;> apply make aa <;> simp [leadOK,fixedDigit]
theorem asked (i : Row) (pos gap : Nat) : Fixed (ask i pos gap).front := by
  unfold ask
  dsimp only
  apply cons.mpr
  exact ⟨make bb (by simp),nil⟩
theorem lanes (v : Version) (old : Pc) (e : Action) (boot : Option Nat) (gap j : Nat) :
    Fixed (lane v old e boot gap j).front := by
  unfold lane
  dsimp only
  exact cons.mpr ⟨make bb (by simp [emitOK]),bsFixed _⟩

def Proper (ps : List Packet) := ∀ p ∈ ps, Fixed p.front
theorem guarding (q : Pc) (pos gap : Nat) (t : List Row) :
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
theorem plans (v : Version) (old : Pc) (e : Action) (boot : Option Nat) :
    Proper (plan v old e boot) := by
  intro p h
  unfold plan at h
  rcases List.mem_append.mp h with k|k
  · exact guarding _ _ _ _ p k
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
    exact lanes _ _ _ _ _ _
theorem padding (p : Packet) (first : Bool) (n : Nat) : Fixed (pad p first n) := by
  cases first <;> simp [pad]
theorem changeOK (p : Packet) (h : Fixed p.front) (n f : Nat) : Fixed (adjusted p n f) := by
  have v (t : Nat) := make aa (ma t)
  unfold adjusted
  dsimp only
  split <;> simp [h,v]
theorem packed (ps : List Packet) (first : Bool) (n : Nat) (h : Proper ps) :
    Fixed (pack first n ps).1 ∧ Fixed (pack first n ps).2 := by
  induction ps generalizing first n with
  | nil => exact ⟨nil,nil⟩
  | cons p t ih =>
    have k := ih false (send p t) (fun q g => h q (List.mem_cons_of_mem _ g))
    exact ⟨cat.mpr ⟨padding p first n,k.1⟩,
      cat.mpr ⟨changeOK p (h p (by simp)) n (send p t),k.2⟩⟩
theorem write (v : Version) (old : Pc) (e : Action) : Rigid (writer v old e) :=
  make aa (cat.mpr (packed _ true 0 (plans v old e .none)))

theorem fixedPen (v : Version) (j : Row) : Rigid (pen v j) := by
  unfold pen
  split
  · exact aa
  · exact write _ _ _
  · exact binary (write _ _ _) (write _ _ _)

theorem unique {j k : Row} (hj : j ∈ rows) (hk : k ∈ rows) (e : j.tag=k.tag) : j=k := by
  have inj (l : List Row) (d : (l.map Row.tag).Nodup) (a : j ∈ l) (b : k ∈ l) : j=k := by
    induction l with
    | nil => cases a
    | cons h t ih =>
      rw [List.map_cons,List.nodup_cons] at d
      rcases List.mem_cons.mp a with rfl|u <;> rcases List.mem_cons.mp b with rfl|w
      · rfl
      · exact (d.1 (List.mem_map.mpr ⟨_,w,e.symm⟩)).elim
      · exact (d.1 (List.mem_map.mpr ⟨_,u,e⟩)).elim
      · exact ih d.2 u w
  exact inj rows Rows.check.2.2.1 hj hk

theorem physical (v : Version) (r w : List Bool) {t a : Tree} {i : Nat}
    (p : Path (machine v r w) t) (u : PartOf t a) (n : note a = some i) :
    i ∈ marks ∧ ∃ j ∈ rows, j.tag=i ∧ (∀ k ∈ rows, k.tag=i → k=j) ∧
      ∃ b c x y, Path (machine v r w) b ∧ Fired i (pen v j) x b c ∧
        Step b c ∧ Path c t ∧ a=Boot.tail i y ∧ Path x y := by
  obtain ⟨m,j,b,c,f,x,y,l,g,z,d,h,q,s,e⟩ := Origin.sound v r w p u n
  have a := fixedPen v j f z
  subst f
  exact ⟨m,j,l,g,fun _ k r => unique k l (r.trans g.symm),b,c,x,y,d,h,h.actual,q,s,e⟩

#print axioms Relay.Attribution.packed
#print axioms Relay.Attribution.write
#print axioms Relay.Attribution.fixedPen
#print axioms Relay.Attribution.unique
#print axioms Relay.Attribution.physical
end Relay.Attribution
