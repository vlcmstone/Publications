import ArticleFactor

/- Finite labels are an assembly convenience. The simulated head always
   moves on a single one-ended binary tape. The right list starts at
   the current cell and its missing entries are implicit blanks. -/
namespace ArticleNamed
open Fixed50 Relay ArticleProducer
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
noncomputable section
variable {Q : Type}

structure Row (Q : Type) where
  dest : Q
  write : Bool
  right : Bool
  emit : Option Bool := none

abbrev Table (Q : Type) := Q → Bool → Option (Row Q)
structure Pos (Q : Type) where
  q : Q
  l : Word
  r : Word
  w : Word

def get (P : Table Q) (c : Pos Q) := P c.q (Tape.top c.r)

def move (c : Pos Q) (a : Row Q) : Pos Q :=
  let v := c.w ++ a.emit.toList
  if a.right then ⟨a.dest,a.write::c.l,c.r.tail,v⟩
  else match c.l with
    | [] => ⟨a.dest,[],a.write::c.r.tail,v⟩
    | b::u => ⟨a.dest,u,b::a.write::c.r.tail,v⟩

inductive Runs (P : Table Q) : Pos Q → Nat → Word → Prop
 | stop {c} : get P c = none → Runs P c 0 c.w
 | more {c a i y} : get P c = some a → Runs P (move c a) i y → Runs P c (i+1) y

inductive Path (P : Table Q) : Pos Q → Pos Q → Prop
 | done {c} : Path P c c
 | next {c a d} : get P c = some a → Path P (move c a) d → Path P c d

variable {P : Table Q} {c d u : Pos Q} {y : Word} {k : Nat}
theorem Path.trans (h : Path P c d) (r : Path P d u) : Path P c u := by
  induction h with
  | done => exact r
  | next e _ ih => exact .next e (ih r)

theorem undo {a} (e : get P c = some a) (h : Runs P c k y) :
    ∃ i, i+1=k ∧ Runs P (move c a) i y := by
  cases h with
  | stop v => rw [e] at v; contradiction
  | more v t => rw [e] at v; cases v;exact ⟨_,rfl,t⟩

theorem Path.pull (h : Path P c d) (r : Runs P c k y) :
    ∃ i, i ≤ k ∧ Runs P d i y := by
  induction h generalizing k with
  | done => exact ⟨k,le_rfl,r⟩
  | next e _ ih =>
    obtain ⟨i,rfl,t⟩ := undo e r
    obtain ⟨j,l,a⟩ := ih t
    exact ⟨j,by omega,a⟩

theorem Path.push (h : Path P c d) (r : Runs P d k y) :
    ∃ i, Runs P c i y := by
  induction h with
  | done => exact ⟨_,r⟩
  | next e _ ih =>
    obtain ⟨_,t⟩ := ih r
    exact ⟨_,.more e t⟩

theorem Path.iff (h : Path P c d) :
    (∃ i, Runs P c i y) ↔ ∃ i, Runs P d i y := by
  constructor
  · rintro ⟨_,r⟩
    obtain ⟨i,_,u⟩ := h.pull r
    exact ⟨i,u⟩
  · exact fun ⟨_,r⟩ => h.push r

variable [Fintype Q]
abbrev count (Q : Type) [Fintype Q] := Fintype.card Q
def number (q : Q) : Fin (count Q+1) := (Fintype.equivFin Q q).succ
def label (q : Q) : Fin (count Q+1) → Q := Fin.cases q (Fintype.equivFin Q).symm
theorem recover (z q : Q) : label z (number q) = q := by
  simp [label,number]

def lower (r : Row Q) : Action (count Q) := ⟨r.write,r.right,r.emit,number r.dest⟩
def program (A : Table Q) (z : Q) : Program (count Q) :=
  fun i b => (A (label z i) b).map lower
def place (i : Fin (count Q+1)) (v : Pos Q) : State (count Q) :=
  ⟨i,Tape.top v.r,v.l,v.r.tail,v.w⟩

theorem step (i : Fin (count Q+1)) (v : Pos Q) (r : Row Q) :
    takeStep (place i v) (lower r) = place (number r.dest) (move v r) := by
  rcases v with ⟨_,l,_,_⟩
  rcases r with ⟨_,_,a,_⟩
  cases a <;> cases l <;> rfl

omit [Fintype Q] in
theorem dest (v : Pos Q) (b : Row Q) : (move v b).q=b.dest := by
  rcases v with ⟨_,l,_,_⟩
  rcases b with ⟨_,_,a,_⟩
  cases a <;> cases l <;> rfl

theorem numbered (A : Table Q) (z : Q) (i : Fin (count Q+1))
    (v : Pos Q) (h : label z i = v.q) (w : Word) :
    Returns (program A z) (place i v) w ↔ ∃ k, Runs A v k w := by
  constructor
  · intro r
    generalize f : place i v = s at r
    induction r generalizing v i with
    | stop e =>
      subst_vars
      change (A (label z i) (Tape.top v.r)).map lower = none at e
      rw [h] at e
      exact ⟨_,.stop (Option.map_eq_none_iff.mp e)⟩
    | @more s a y e _ ih =>
      subst s
      change (A (label z i) (Tape.top v.r)).map lower = some a at e
      rw [h] at e
      cases g : A v.q (Tape.top v.r) with
      | none => rw [g] at e;contradiction
      | some b =>
        rw [g] at e
        obtain rfl : lower b = a := Option.some.inj e
        obtain ⟨_,t⟩ := ih _ (move v b) ((recover z b.dest).trans (dest v b).symm) (step i v b).symm
        exact ⟨_,.more g t⟩
  · rintro ⟨_,r⟩
    induction r generalizing i with
    | @stop v e =>
      apply Returns.stop
      change (A (label z i) (Tape.top v.r)).map lower = none
      rw [h];exact congrArg (Option.map lower) e
    | @more v b y w e _ ih =>
      refine .more (a:=lower b) ?_ ?_
      · change (A (label z i) (Tape.top v.r)).map lower = some _
        rw [h];exact congrArg (Option.map lower) e
      · rw [step];exact ih _ ((recover z b.dest).trans (dest v b).symm)

theorem compile (A : Table Q) (z : Q) (x w : Word) :
    Returns (program A z) (initial (count Q) x) w ↔
      ∃ i, Runs A ⟨z,[],Input.raw x,[]⟩ i w :=
  numbered A z 0 ⟨z,[],Input.raw x,[]⟩ rfl w

end
end ArticleNamed
#print axioms ArticleNamed.Path.iff
#print axioms ArticleNamed.numbered
#print axioms ArticleNamed.compile
