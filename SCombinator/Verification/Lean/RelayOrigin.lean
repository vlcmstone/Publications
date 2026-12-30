import RelayPlacement

/- Every positive note in the entire free cone has a physical row opening.
   This does not yet identify a transaction or an address in the source tree. -/
namespace Relay.Origin
open Bare Bare.Tree OutputGuard Input Rows Packets Compile Placement Birth Free
open Blocks (Version digit)
open Projection (PartOf)
open Markers (note)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Version} {x : Tree} {l : List Tree}
@[simp] theorem asOK (n : Nat) : All V (a n) := reps aa n
@[simp] theorem bsOK (n : Nat) : All V (b n) := reps bb n
@[simp] theorem ma (n : Nat) : All V (mass A n) := same aa n
@[simp] theorem mb (n : Nat) : All V (mass B n) := same bb n
theorem tileOK (h s k : Nat) : All V (tile h s k) := by
  have v := make (V:=V) aa (reps aa s)
  have w := make (V:=V) bb (l:=mass B (h+s+1) ++ [G,B,op A (List.replicate s A)]) (by simp [v])
  simp [tile,w,reps bb,reps aa]
theorem digitOK (v : Version) (x : Bool) : All V (digit v x) := by
  cases v with
  | relay => cases x <;> simp [digit,letters,tileOK]
  | balanced =>
    have w : OK V (op B [B]) := make (V:=V) bb (by simp)
    have z : OK V (op B [G,B]) := make (V:=V) bb (by simp)
    have d : OK V (op B [op B [B]]) := make (V:=V) bb (by simp [w])
    have e : OK V (op A [A]) := make (V:=V) aa (by simp)
    have f : OK V (op A [op B [B]]) := make (V:=V) aa (by simp [w])
    cases x
    · exact cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨make bb (by simp [w]),empty⟩,
        reps aa _⟩,cons.mpr ⟨make aa (by simp [f]),empty⟩⟩,reps aa _⟩
    · exact cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨make aa (by simp [z]),empty⟩,
        reps aa _⟩,cons.mpr ⟨make aa (by simp [d,e]),empty⟩⟩,reps aa _⟩

theorem digits (v : Version) (w : List Bool) : All V (w.flatMap (digit v)) := by
  induction w with
  | nil => exact empty
  | cons x w ih => rw [List.flatMap_cons]; exact cat.mpr ⟨digitOK v x,ih⟩
theorem leadOK (v : Version) (x : Bool) : All V (lead v x) := by
  have h : OK V (op A [A,A]) := make (V:=V) aa (by simp)
  cases v <;> cases x <;> simp [lead,h]
theorem emitOK (v : Version) (e : Edit) : OK V (emitter v e) := by
  cases e <;> unfold emitter <;> apply make aa <;> simp [leadOK,digitOK]
theorem asked (i : Row) (pos gap : Nat) : All V (ask i pos gap).front := by
  unfold ask
  dsimp only
  apply cons.mpr
  exact ⟨make bb (by simp),empty⟩
theorem lanes (v : Version) (old : Pc) (e : Action) (boot : Option Nat) (gap j : Nat) :
    All V (lane v old e boot gap j).front := by
  unfold lane
  dsimp only
  exact cons.mpr ⟨make bb (by simp [emitOK]),bsOK _⟩

def Proper (V : Blocks.Version) (ps : List Packet) := ∀ p ∈ ps, All V p.front
theorem guarding (q : Pc) (pos gap : Nat) (t : List Row) :
    Proper V (guards q pos gap t).1 := by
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
    Proper V (plan v old e boot) := by
  intro p h
  unfold plan at h
  rcases List.mem_append.mp h with k|k
  · exact guarding _ _ _ _ p k
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
    exact lanes _ _ _ _ _ _
theorem padding (p : Packet) (first : Bool) (n : Nat) : All V (pad p first n) := by
  cases first <;> simp [pad]
theorem changeOK (p : Packet) (h : All V p.front) (n f : Nat) : All V (adjusted p n f) := by
  have v (t : Nat) := make (V:=V) aa (ma t)
  unfold adjusted
  dsimp only
  split <;> simp [h,v]
theorem packed (ps : List Packet) (first : Bool) (n : Nat) (h : Proper V ps) :
    All V (pack first n ps).1 ∧ All V (pack first n ps).2 := by
  induction ps generalizing first n with
  | nil => exact ⟨empty,empty⟩
  | cons p t ih =>
    have k := ih false (send p t) (fun q g => h q (List.mem_cons_of_mem _ g))
    exact ⟨cat.mpr ⟨padding p first n,k.1⟩,
      cat.mpr ⟨changeOK p (h p (by simp)) n (send p t),k.2⟩⟩
theorem write (v : Version) (old : Pc) (e : Action) : OK V (writer v old e) :=
  make aa (cat.mpr (packed _ true 0 (plans (V:=V) v old e .none)))
theorem boot (v : Version) (n : Nat) : All V (initial v n) := by
  have g : ∀ ps, Proper V ps → All V (ps.flatMap rawPacket) := by
    intro ps h
    induction ps with
    | nil => exact empty
    | cons p t ih =>
      rw [List.flatMap_cons]
      have k := h p (by simp)
      exact cat.mpr ⟨by simp [rawPacket,k],ih (fun q u => h q (List.mem_cons_of_mem _ u))⟩
  exact g _ (plans v .scan holds (some n))

theorem bank (v : Version) (r w : List Bool) : All V (Compile.data v r w) := by
  simp [Compile.data,front,Compile.rear,romEnd,internal,boot,digits,tileOK]
theorem probeOK (w : List Bool) : OK V (probe w) := by
  induction w with
  | nil => exact aa
  | cons b w ih =>
    cases b
    · exact appOK (unary ih) tee (by simp [T])
    · exact appOK (unary (unary ih)) eff (by simp [F])
theorem query (i : Row) (k : Nat) : OK V (question i k) := by
  unfold question
  split
  · exact make bb (by simp)
  · exact probeOK _
theorem pencil (v : Version) (i : Row) : OK V (pen v i) := by
  unfold pen
  split
  · exact aa
  · exact write _ _ _
  · exact appOK (unary (write _ _ _)) (write _ _ _) (Markers.Guard.written _ _ _)

theorem stampOK (v : Version) (i : Row) (row : i ∈ rows) (h : OK v (pen v i)) :
    OK v (stamp i (pen v i)) := by
  have z : OK v (if i.tag ∈ marks then app (app S (pen v i)) (Boot.marker i.tag)
                 else pen v i) := by
    split
    · rename_i e
      exact marked h _ ⟨_,rfl,.inr ⟨i,row,rfl,e,.nil _⟩⟩
    · exact h
  unfold stamp
  cases i.note with
  | none => exact z
  | some b => exact appOK (unary z) (tag b) (by simp [Lock.tag])
theorem saved (h : OK V x) : OK V (save x) :=
  appOK (unary (unary tee)) (unary (unary (inst h (l:=[T]) (by simp)))) (by simp [U])
theorem compiled (v : Version) (t : List Row) (sub : ∀ i ∈ t, i ∈ rows) : OK v (program v t) := by
  induction t with
  | nil => exact stop
  | cons i t ih =>
    rw [program,Compile.line]
    have right := appOK (triple atom) (unary (unary (stampOK v i (sub i (by simp)) (pencil v i)))) (by simp [U])
    apply inst (query _ _)
    exact cons.mpr ⟨atom,cons.mpr ⟨saved (ih (fun j k => sub j (List.mem_cons_of_mem _ k))),cons.mpr ⟨tee,cons.mpr ⟨atom,
      cons.mpr ⟨right,empty⟩⟩⟩⟩⟩

theorem loaded (v : Version) (r w : List Bool) :
    OK v (Blocks.body v (store v r) w) ∧ Blocks.body v (store v r) w ≠ S := by
  have g : Blocks.body v (store v r) w =
      load (Compile.data v r w) (Orientation.bottom (controller v)) :=
    (concat (front v r ++ w.flatMap (digit v)) Compile.rear (Orientation.bottom (controller v))).symm
  rw [g]
  have ne (l : List Tree) (p : Tree) : load l (Orientation.bottom p) ≠ S := by
    cases l <;> intro e <;> cases e
  exact ⟨loadOK (bottom (compiled v rows (fun _ k => k)) (Markers.Guard.compiledNe v rows)) (bank v r w),ne _ _⟩


theorem initial (v : Version) (r w : List Bool) : Initial v (machine v r w) := by
  obtain ⟨g,n⟩ := loaded v r w
  have h := compiled v rows (fun _ k => k)
  have t := appOK tee (unary h) (by simp [U])
  have b := appOK (unary (unary aa)) t (by simp)
  have f := marked b 0 ⟨_,rfl,.inl ⟨rfl,.nil _⟩⟩
  unfold machine Compile.data
  rw [concat]
  exact (appOK f (appOK tee g n) (by simp)).1

theorem physical (v : Version) (r w : List Bool) {t : Tree}
    (p : Path (machine v r w) t) : Track v (Born v (machine v r w) t) t := by
  exact Birth.descend p (.nil _) (Markers.Guard.physical v r w (.nil _))
    (Birth.map (B:=fun _ _ => False) (initial v r w) (fun _ _ f => f.elim))

theorem sound (v : Version) (r w : List Bool) {t a : Tree} {i : Nat}
    (p : Path (machine v r w) t) (u : PartOf t a) (n : note a = some i) :
    i ∈ marks ∧ ∃ (j : Row) (b c f x y : Tree), j ∈ rows ∧ j.tag=i ∧
      Path (pen v j) f ∧ Path (machine v r w) b ∧ Fired i f x b c ∧
      Path c t ∧ a=Boot.tail i y ∧ Path x y := by
  obtain ⟨m,y,rfl⟩ := found n
  have k := place (physical v r w p) u
  obtain ⟨b,c,f,z,d,g,q,owner,e⟩ := k.2.2.2 i rfl
  obtain ⟨h,hh,auth⟩ := owner
  have hf : f=h := (app.inj hh).2
  subst h
  rcases auth with ⟨rfl,_⟩|⟨j,l,w,_,z'⟩
  · simp [marks] at m
  · exact ⟨m,j,b,c,f,z,y,l,w,z',d,g,q,rfl,e⟩

#print axioms Relay.Origin.write
#print axioms Relay.Origin.stampOK
#print axioms Relay.Origin.compiled
#print axioms Relay.Origin.initial
#print axioms Relay.Origin.physical
#print axioms Relay.Origin.sound
end Relay.Origin
