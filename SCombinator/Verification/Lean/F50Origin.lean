import F50Placement

/- Every positive marker in every free descendant has a source occurrence
   of a contraction at this controller's matching writer. -/
namespace Fixed50.Origin
open Bare Bare.Tree OutputGuard Free Relay Physical Input
open Fixed50.Placement
open Fixed50.Birth (Track Born place)
open Relay.Projection (PartOf)
open Relay.Birth (Fired found)
open Relay.Markers (note)
open Relay.Compile (marks save probe)
open Relay.Packets (Packet a b rawPacket lead send pad adjusted pack)
open Relay.Blocks (Version digit)
open Safety (bootPlan)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {x : Tree}

@[simp] theorem asOK (n : Nat) : All (a n) := reps aa n
@[simp] theorem bsOK (n : Nat) : All (b n) := reps bb n
@[simp] theorem ma (n : Nat) : All (mass A n) := same aa n
@[simp] theorem mb (n : Nat) : All (mass B n) := same bb n
theorem tileOK (h s k : Nat) : All (tile h s k) := by
  have v := make aa (reps aa s)
  have w := make bb (l:=mass B (h+s+1) ++ [G,B,op A (List.replicate s A)]) (by simp [v])
  simp [tile,w,reps bb,reps aa]
theorem digitOK (v : Version) (x : Bool) : All (digit v x) := by
  cases v with
  | relay => cases x <;> simp [digit,letters,tileOK]
  | balanced =>
    have w : OK (op B [B]) := make bb (by simp)
    have z : OK (op B [G,B]) := make bb (by simp)
    have d : OK (op B [op B [B]]) := make bb (by simp [w])
    have e : OK (op A [A]) := make aa (by simp)
    have f : OK (op A [op B [B]]) := make aa (by simp [w])
    cases x
    · exact cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨make bb (by simp [w]),empty⟩,
        reps aa _⟩,cons.mpr ⟨make aa (by simp [f]),empty⟩⟩,reps aa _⟩
    · exact cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨make aa (by simp [z]),empty⟩,
        reps aa _⟩,cons.mpr ⟨make aa (by simp [d,e]),empty⟩⟩,reps aa _⟩

theorem digitList (v : Version) (w : List Bool) : All (w.flatMap (digit v)) := by
  induction w with
  | nil => exact empty
  | cons x w ih => rw [List.flatMap_cons]; exact cat.mpr ⟨digitOK v x,ih⟩
theorem leadOK (v : Version) (x : Bool) : All (lead v x) := by
  have h : OK (op A [A,A]) := make aa (by simp)
  cases v <;> cases x <;> simp [lead,h]
theorem emitOK (e : Edit) : OK (emitter e) := by
  have old (u : Rows.Edit) : OK (Packets.emitter .balanced u) := by
    cases u <;> unfold Packets.emitter <;> apply make aa <;> simp [leadOK,digitOK]
  cases e with
  | old e => exact old e
  | two => exact old .keep

def Proper (ps : List Packet) := ∀ p ∈ ps, All p.front
theorem asked (i : Line) (pos gap : Nat) :
    All (ask i pos gap).front := by
  unfold ask
  dsimp only
  exact cons.mpr ⟨make bb (by simp),empty⟩
theorem lanes (p : Phase) (e : Edit) (n gap j : Nat) :
    All (lane p e n gap j).front := by
  unfold lane
  dsimp only
  exact cons.mpr ⟨make bb (by simp [emitOK]),bsOK _⟩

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
theorem plans (p : Phase) (e : Action) : Proper (plan p e) := by
  intro t h
  unfold plan at h
  rcases List.mem_append.mp h with u|u
  · exact (guarding _ _ _ _ t u)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    exact (lanes _ _ _ _ _)
theorem padding (p : Packet) (first : Bool) (n : Nat) : All (pad p first n) := by
  cases first <;> simp [pad]
theorem changeOK (p : Packet) (h : All p.front) (n f : Nat) : All (adjusted p n f) := by
  have v (t : Nat) := make aa (ma t)
  unfold adjusted
  dsimp only
  split <;> simp [h,v]
theorem packed (ps : List Packet) (first : Bool) (n : Nat) (h : Proper ps) :
    All (pack first n ps).1 ∧ All (pack first n ps).2 := by
  induction ps generalizing first n with
  | nil => exact ⟨empty,empty⟩
  | cons p t ih =>
    have k := ih false (send p t) (fun q g => h q (List.mem_cons_of_mem _ g))
    exact ⟨cat.mpr ⟨padding p first n,k.1⟩,
      cat.mpr ⟨changeOK p (h p (by simp)) n (send p t),k.2⟩⟩
theorem write (p : Phase) (e : Action) : OK (writer p e) :=
  make aa (cat.mpr (packed _ true 0 (plans p e)))
theorem written (p : Phase) (e : Action) : writer p e ≠ S := (Safety.write p e).2
theorem boot : All Physical.initial := by
  have g : Proper bootPlan := by
    intro t h
    unfold bootPlan at h
    rcases List.mem_append.mp h with u|u
    · exact guarding _ _ _ _ t u
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
      exact lanes _ _ _ _ _
  have f : ∀ ps, Proper ps → All (ps.flatMap rawPacket) := by
    intro ps h
    induction ps with
    | nil => exact empty
    | cons p t ih =>
      rw [List.flatMap_cons]
      have k := h p (by simp)
      exact cat.mpr ⟨by simp [rawPacket,k],ih (fun q u => h q (List.mem_cons_of_mem _ u))⟩
  exact f bootPlan g
theorem bank (w : Word) : All (data w) := by
  simp [data,front,back,Compile.rear,Compile.romEnd,Compile.internal,boot,
    Physical.digits,digitList,tileOK]
theorem probeOK (w : List Bool) : OK (probe w) := by
  induction w with
  | nil => exact aa
  | cons b w ih =>
    cases b
    · exact appOK (unary ih) tee (by simp [T])
    · exact appOK (unary (unary ih)) eff (by simp [F])
theorem query (i : Line) (k : Nat) : OK (question i k) := by
  unfold question
  split
  · exact make bb (by simp)
  · exact probeOK _
theorem pencil (i : Line) : OK (pen i) := by
  unfold pen
  split
  · exact aa
  · exact write _ _
  · exact appOK (unary (write _ _)) (write _ _) (written _ _)

theorem stampOK (i : Line) (row : i ∈ rows) (h : OK (pen i)) :
    OK (stamp i (pen i)) := by
  have z : OK (if i.tag ∈ marks then app (app S (pen i)) (Boot.marker i.tag)
                 else pen i) := by
    split
    · rename_i e
      exact marked h _ ⟨_,rfl,.inr ⟨i,row,rfl,e,.nil _⟩⟩
    · exact h
  unfold stamp
  cases i.note with
  | none => exact z
  | some b => exact appOK (unary z) (tag b) (by simp [Lock.tag])
theorem saved (h : OK x) : OK (save x) :=
  appOK (unary (unary tee)) (unary (unary (inst h (l:=[T]) (by simp)))) (by simp [U])
theorem compiled (t : List Line) (sub : ∀ i ∈ t, i ∈ rows) : OK (program t) := by
  induction t with
  | nil => exact stop
  | cons i t ih =>
    rw [program,Compile.line]
    have right := appOK (triple atom) (unary (unary (stampOK i (sub i (by simp)) (pencil i)))) (by simp [U])
    apply inst (query _ _)
    exact cons.mpr ⟨atom,cons.mpr ⟨saved (ih (fun j k => sub j (List.mem_cons_of_mem _ k))),cons.mpr ⟨tee,cons.mpr ⟨atom,
      cons.mpr ⟨right,empty⟩⟩⟩⟩⟩

theorem owner_seed (w : Word) : Fixed50.Placement.Initial (seed w) := by
  have h := compiled rows (fun _ k => k)
  have g := loadOK (bottom h (Safety.prog rows).2) (bank w)
  have t := appOK tee (unary h) (by simp [U])
  have b := appOK (unary (unary aa)) t (by simp)
  have f := marked b 0 ⟨_,rfl,.inl ⟨rfl,.nil _⟩⟩
  exact (appOK f (appOK tee g (Safety.loaded w).2) (by simp)).1

theorem physical (w : Word) {t : Tree} (p : Path (seed w) t) :
    Track (Born (seed w) t) t :=
  Fixed50.Birth.descend p (.nil _) (Guard.ownerSafe w)
    (Fixed50.Birth.map (B:=fun _ _ => False) (owner_seed w) (fun _ _ f => f.elim))

theorem sound (w : Word) {t a : Tree} {i : Nat}
    (p : Path (seed w) t) (u : PartOf t a) (n : note a = some i) :
    i ∈ marks ∧ ∃ (j : Line) (b c f x y : Tree), j ∈ rows ∧ j.tag=i ∧
      Path (pen j) f ∧ Path (seed w) b ∧ Fired i f x b c ∧
      Path c t ∧ a=Boot.tail i y ∧ Path x y := by
  obtain ⟨m,y,rfl⟩ := found n
  have k := place (physical w p) u
  obtain ⟨b,c,f,z,d,g,q,owner,e⟩ := k.2.2.2 i rfl
  obtain ⟨h,hh,auth⟩ := owner
  have hf : f=h := (app.inj hh).2
  subst h
  rcases auth with ⟨rfl,_⟩|⟨j,l,w,_,z'⟩
  · simp [marks] at m
  · exact ⟨m,j,b,c,f,z,y,l,w,z',d,g,q,rfl,e⟩

#print axioms Fixed50.Origin.write
#print axioms Fixed50.Origin.stampOK
#print axioms Fixed50.Origin.compiled
#print axioms Fixed50.Origin.owner_seed
#print axioms Fixed50.Origin.physical
#print axioms Fixed50.Origin.sound
end Fixed50.Origin
