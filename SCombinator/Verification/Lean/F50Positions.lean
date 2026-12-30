import F50RouteProof

/- A column move cannot complete an incomplete side packet.
   Equality is needed for the indicator at the empty address. -/
namespace Fixed50.PhysicalUnion
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
open Fixed50.FrontierProof (Wing direct MapAt)
open Fixed50.Residue (Ink Col Stable Parallel)
open Fixed50.Backwards (Kept)
open Relay.Fibre (Live)
open Contract (chain)
open LeftmostH (ar)
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t f g : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {ids : List Nat} {d : Level}
open Fixed50.Screen (Next Point)
variable {v : Look.Entry n} {js : List Nat}

theorem absorb (k : SignalPath.Tour ids js x y) (h : Path x a) (q : Col a b) :
    Path y a ∨ ∃ l, SignalPath.Hidden l a ∧ SignalPath.Hidden l b := by
  induction k with
  | nil => exact .inl h
  | go e _ s _ ih =>
    rcases Cone.splitPath h with r|⟨_,i,d⟩
    · exact .inr ⟨_,s _ r,s _ (Cone.compose r q)⟩
    · rw [e] at i
      cases i
      exact ih d

theorem lock (h : SignalPath.Hidden ids a) (k : SignalPath.Hidden ids b) :
    spot p c a=spot p c b := by
  by_cases e : ids=[]
  · subst ids
    rw [SignalPath.noneYet h,SignalPath.noneYet k]
  · simp [spot,h.1,k.1,e]

theorem column (g : Wing p M c i a) (q : Col a b) : spot p c a=spot p c b := by
  obtain ⟨_,h,j⟩ := g
  unfold Next at h
  split at h
  · obtain ⟨_,w,f⟩ := h
    rcases absorb w.trip.tour j q with u|⟨_,l,r⟩
    · have a := Journal.done f
      rw [Fibre.stopped a u,Fibre.stopped a (u.trans (pathOf q))]
    · exact lock l r
  · obtain ⟨t,w,f⟩ := h
    rcases absorb w.trip.tour j q with u|⟨_,l,r⟩
    · have d := (Journal.inspect (Screen.instanceOf p M []) ⟨t,f,rfl⟩ u).1
      have b := (Journal.inspect (Screen.instanceOf p M []) ⟨t,f,rfl⟩ (u.trans (pathOf q))).1
      rw [SignalPath.edit d,SignalPath.edit b]
    · exact lock l r

inductive Place (n : Nat) where
  | start (c : Tape.Cfg n)
  | arm (c : Tape.Cfg n) (i : Bool)
variable {k : Place n}

def Place.state (M : ROM.Machine n) : Place n → Tape.Cfg n
  | .start c => c
  | .arm c i =>
    match M i c.q c.a with
    | none => c
    | some (j,r,d) => Tape.move c j r d

def Place.child (M : ROM.Machine n) (k : Place n) (i : Bool) :=
  Place.arm (k.state M) i

def Place.read (p : Fin n) : Place n → Tree → MapAt n
  | .start c => direct p c
  | .arm c _ => side p c

def Now (p : Fin n) (k : Place n) (x : Tree) := ∃ e, k.read p x []=some e

def From (p : Fin n) (M : ROM.Machine n) : Place n → Tree → Prop
  | .start c => Route p M c
  | .arm c i => Wing p M c i

theorem From.down (g : From p M k x) (q : Path x y) : From p M k y := by
  cases k
  · exact Route.down g q
  · exact Wing.down g q

theorem seen (k : Place n) (x : Tree) :
    Now p k x ↔ k.read p x []≠none := by
  unfold Now
  cases k.read p x [] <;> simp

theorem available (p : Fin n) (c : Tape.Cfg n) (i : Bool) (x : Tree) :
    Now p (.arm c i) x ↔ ∃ e, spot p c x=some e := by
  rw [seen]
  change side p c x []≠none ↔ _
  unfold Ne
  rw [Fresh.atZero]
  cases spot p c x <;> simp

theorem From.preserve (g : From p M k x) (q : Path x y) : Now p k x → Now p k y := by
  cases k with
  | start c => exact fun _ => ⟨_,rfl⟩
  | arm c i =>
    rw [available,available]
    rintro ⟨_,u⟩
    exact ⟨_,Wing.stable g u _ q⟩

theorem From.columns (g : From p M k x) : Stable x (Now p k) := by
  intro y u a t
  have b : Path x y := by
    rcases u with rfl|e
    · exact .nil _
    · exact .more (headStep e) (.nil _)
  have f := g.down b
  cases k with
  | start c => exact iff_of_true ⟨_,rfl⟩ ⟨_,rfl⟩
  | arm c i =>
    rw [available,available,column f t]

def Halted (y : Tree) := ∀ t, Path y t → ¬ Clear t ∧ ¬ Opened t
def Aligned (p : Fin n) (M : ROM.Machine n) (k : Place n) (y : Tree) :=
  ∀ t, Path y t → k.read p t=direct p (k.state M) t

theorem From.arrive (g : From p M k x) (h : Seek x y) :
    Halted y ∨
      Aligned p M k y ∧ (SplitAt p M (k.state M) y ∨ Shut p M (k.state M) y) := by
  cases k with
  | start c => exact .inr ⟨fun _ _ => rfl,Route.down g h.path _ (.nil _) h.last⟩
  | arm c i =>
    obtain ⟨a,q,j⟩ := (show Wing p M c i x from g)
    unfold Next at q
    cases t : M i c.q c.a with
    | none =>
      rw [t] at q
      obtain ⟨_,w,m⟩ := q
      have u := w.trip.strict y (j.trans h.path) h.last
      left
      intro b r
      obtain ⟨l,d,_⟩ := Fibre.finish (Journal.done m) (u.trans r)
      refine ⟨fun f => f.2 d,?_⟩
      simp [Opened,l,arms]
    | some v =>
      obtain ⟨q',r,d⟩ := v
      rw [t] at q
      obtain ⟨b,w,m⟩ := q
      have u := w.trip.strict y (j.trans h.path) h.last
      have e : Place.state M (.arm c i)=Tape.move c q' r d := by simp [Place.state,t]
      right
      refine ⟨?_,?_⟩
      · intro t h
        have v := (Journal.inspect (Screen.instanceOf p M []) ⟨b,m,rfl⟩ (u.trans h)).1
        funext s
        rw [e,Place.read,side,SignalPath.edit v]
        rfl
      · rw [e]
        exact routeNode m _ u h.last

theorem From.ends (g : From p M k x) (h : Seek x y) (q : Path y t) : ¬ Clear t := by
  rcases g.arrive h with u|⟨_,⟨_,_,_,m,_⟩|r⟩
  · exact (u _ q).1
  · exact Ready.stop (.inr (.inl (m.stays _ q)))
  · exact (r.descent q).1

theorem From.blocked (g : From p M k x) (h : Seek x y) (e : ¬ Opened y) :
    Stable y Opened ∧ (∀ a b, Path y a → Path a b → Opened a → Opened b) := by
  rcases g.arrive h with u|⟨_,⟨_,_,_,m,_⟩|r⟩
  · refine ⟨?_,fun a _ q _ v => ((u a q).2 v).elim⟩
    intro b d t f
    have q : Path y b := by
      rcases d with rfl|d
      · exact .nil _
      · exact .more (headStep d) (.nil _)
    exact iff_of_false (u _ (q.trans (pathOf f))).2 (u _ q).2
  · exact (e ⟨_,_,m.read⟩).elim
  · exact ⟨r.columns,fun _ _ f j a => (r.descent f).2 a _ j⟩

#print axioms Fixed50.PhysicalUnion.absorb
#print axioms Fixed50.PhysicalUnion.lock
#print axioms Fixed50.PhysicalUnion.column
#print axioms Fixed50.PhysicalUnion.From.down
#print axioms Fixed50.PhysicalUnion.available
#print axioms Fixed50.PhysicalUnion.From.preserve
#print axioms Fixed50.PhysicalUnion.From.columns
#print axioms Fixed50.PhysicalUnion.From.arrive
#print axioms Fixed50.PhysicalUnion.From.ends
#print axioms Fixed50.PhysicalUnion.From.blocked
end Fixed50.PhysicalUnion
