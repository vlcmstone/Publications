import F50Journal

/- A response can become visible before its canonical cursor is reached.
   Only a completed edit can be returned. The load's [50] is never
   offered as a child packet. -/
namespace Fixed50.Journal
open Bare Bare.Tree Relay Physical Free
open Relay.Look (arms spot Label walk)
open Relay.Canopy (packet)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {data : Word}
  {c : Tape.Cfg n} {ids : List Nat} {x y z a b : Tree}
  {N : Nodes n} {j : Fin n} {r d : Bool} {e : Look.Entry n}
  {s : Word} {label : Label n}

theorem running (law : Laws N p M data) (g : SignalPath.Tour [] (packet p j r d) x z)
    (m : N (Tape.move c j r d) (packet p j r d) z)
    (f : Path x y) (obs : spot p c y=some e) :
    e=.inr (Tape.move c j r d) ∧ (Path z y ∨ arms (Look.scan y).2=none) ∧
      ∀ t, Path y t → spot p c t=some (.inr (Tape.move c j r d)) := by
  have ok : ∀ t, Path z t → spot p c t=some (.inr (Tape.move c j r d)) :=
    fun _ h => SignalPath.edit (inspect law m h).1
  rcases g.progress f with a|⟨i,_,k,b,h⟩
  · exact ⟨Option.some.inj (obs.symm.trans (ok y a)),.inl a,fun _ l => ok _ (a.trans l)⟩
  · have eq := SignalPath.complete b k obs
    subst i
    refine ⟨Option.some.inj (obs.symm.trans (SignalPath.edit b.1)),.inr b.2.1,?_⟩
    intro t l
    rcases h t l with a|⟨_,d,k,b⟩
    · exact ok _ a
    · exact SignalPath.edit (b.1.trans (k.eq_of_length_le d.length_le))

theorem safeAt (law : Laws N p M data) (g : N c ids x) (h : Path x y)
    (k : Path y z) (e : walk p s c y=some label) :
    Forest.source M s c=some label ∧ walk p s c z=some label := by
  induction s generalizing c ids x y z with
  | nil => exact ⟨e,e⟩
  | cons i s ih =>
    obtain ⟨_,a|⟨br,d,t,f⟩⟩ := inspect law g h
    · rw [walk,a] at e;contradiction
    obtain ⟨l,r,j,b₀,b₁⟩ := t.2 z k
    rw [walk,t.1] at e
    rw [walk,j,Forest.source.eq_def]
    dsimp only
    have b : Path (d i) (bif i then r else l) := by cases i;exact b₀;exact b₁
    have q : (bif i then d true else d false)=d i := by cases i <;> rfl
    simp only [q] at e
    obtain ⟨a,p₀⟩ := f i
    cases a₁ : spot p c (d i) with
    | none => rw [a₁] at e;contradiction
    | some ans =>
      rw [a₁] at e
      unfold Arm at a
      cases w : M i c.q c.a with
      | none =>
        rw [w] at a
        obtain ⟨_,q,o⟩ := a
        obtain ⟨rfl,u⟩ := SignalPath.terminal q.old (done o) p₀ a₁
        rw [u _ b]
        exact ⟨by cases s <;> exact e,e⟩
      | some act =>
        obtain ⟨j,w₁,w₂⟩ := act
        rw [w] at a
        obtain ⟨_,q,o⟩ := a
        obtain ⟨rfl,caseAt,u⟩ := running law q.old o p₀ a₁
        rw [u _ b]
        change walk p s (Tape.move c j w₁ w₂) (d i)=some label at e
        rcases caseAt with r|blank
        · exact ih o r b e
        · cases s with
          | nil => exact ⟨e,e⟩
          | cons i s => rw [walk,blank] at e;contradiction

theorem whole (law : Laws N p M data)
    (h : Path (atInput p M data) y) (k : Path y z)
    (e : walk p s (Contract.input p data) y=some label) :
    Forest.source M s (Contract.input p data)=some label ∧
    walk p s (Contract.input p data) z=some label := by
  obtain ⟨t,f,g⟩ := law.start
  let w := channel (file p M) data
  have live := active law g
  have core : Fibre.Live (Safety.core w) := live.up f.old.path
  have empty (q : arms (Look.scan y).2=none) :
      Forest.source M s (Contract.input p data)=some label ∧
      walk p s (Contract.input p data) z=some label := by
    cases s with
    | nil => exact ⟨e,e⟩
    | cons i s => rw [walk,q] at e;contradiction
  rcases (Screen.shell w).1.2 y h with path|hidden
  · obtain ⟨u,l,rfl,j,r⟩ := Fibre.separate core path
    rcases f.old.current j with q|⟨_,_,_,q⟩
    · obtain ⟨_,_,rfl,b,d⟩ := Fibre.separate (core.down j) k
      rw [Screen.walkExtra r] at e
      rw [Screen.walkExtra (Cone.compose r d)]
      exact safeAt law g q b e
    · exact empty (by rw [Screen.ignore r];exact q.2.1)
  · exact empty (by rw [hidden];rfl)

def Renamed (N : Nodes n) (p : Fin n) (M : ROM.Machine n) (w : Word) :=
  Laws N (ROM.zero p) (Numbering.normalized p M) w

theorem unname (law : Renamed N p M data) : Sites.Local (atInput p M data) := by
  rw [View.normalized]
  exact localLaw law

theorem direct (law : Renamed N p M data)
    (h : Path (atInput p M data) x) (g : Path x y) (a : View.V n x s=some label) :
    View.target p M data s=some label ∧ View.V n y s=some label := by
  rw [View.knows h] at a
  rw [View.knows (h.trans g),View.target,← Numbering.atRoot]
  rw [View.normalized] at h
  exact whole law h g a

theorem retained (law : Renamed N p M data) (h : Path (atInput p M data) x)
    (g : Path x y) : View.Includes (View.V n x) (View.V n y) :=
  fun _ _ f => (direct law h g f).2

theorem promoted (law : Renamed N p M data)
    (h : Path (atInput p M data) x) (g : Path x y) (a : View.W n x s=some label) :
    View.target p M data s=some label ∧ View.W n y s=some label := by
  have v := unname law
  obtain ⟨t,f,_,eq,_⟩ := Sites.canonical v h
  have inc := Sites.increase v h g (fun _ _ d k => retained law d k)
  refine ⟨?_,inc _ _ a⟩
  rw [eq] at a
  exact (direct law (h.trans f.path) (.nil _) a).1

theorem contains (law : Renamed N p M data) (h : Path (atInput p M data) x) :
    View.Includes (View.V n x) (View.W n x) := by
  obtain ⟨_,f,_,eq,_⟩ := Sites.canonical (unname law) h
  rw [eq]
  exact retained law h f.path

#print axioms Fixed50.Journal.running
#print axioms Fixed50.Journal.safeAt
#print axioms Fixed50.Journal.whole
#print axioms Fixed50.Journal.unname
#print axioms Fixed50.Journal.direct
#print axioms Fixed50.Journal.retained
#print axioms Fixed50.Journal.promoted
#print axioms Fixed50.Journal.contains
end Fixed50.Journal
