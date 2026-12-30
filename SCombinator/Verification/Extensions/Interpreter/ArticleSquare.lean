import ArticleDisplace
import ArticleDispatchEntry

/- Coordinate description of the same dispatch relation. The only
   exceptional O is at the origin. J indicates presence, even when
   the corresponding V bit is zero. U has no marker at this cut. -/
namespace ArticleSquare
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleMargin ArticleCoords
open ArticleProducer ArticleCounter ArticleDispatchEntry
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

def bit (w : Word) (i : Nat) := Tape.top (w.drop i)
def resident (w : Word) (i : Nat) := !(w.drop i).isEmpty
def fields (t p j c h : Word) (i : Nat) : Bool :=
  let a := i/8
  match i%8 with
  | 0 => false
  | 1 => bit c a
  | 2 => bit h a
  | 3 => bit t a
  | 4 => false
  | 5 => bit p a
  | 6 => resident j a
  | _ => bit j a

def board (t p j c h : Word) (i : Nat) : Bool :=
  if i=0 then true else fields t p j c h i

def sequence (k : Nat) (t p j c h : Word) :=
  false::Tape.top c::Tape.top h::ray k t p j c.tail h.tail

theorem jump (t p j c h : Word) (i : Nat) :
    fields t p j c h (8+i)=fields t.tail p.tail j.tail c.tail h.tail i := by
  unfold fields
  simp only [show (8+i)%8=i%8 by omega,show (8+i)/8=1+i/8 by omega,bit,resident,
    ← List.drop_one,List.drop_drop]

theorem column (t p j c h : Word) (k : Nat)
    (a : t.length ≤ k) (b : p.length ≤ k) (d : j.length ≤ k)
    (e : c.length ≤ k) (g : h.length ≤ k) (i : Nat) :
    bit (sequence k t p j c h) i = fields t p j c h i := by
  induction k generalizing t p j c h i with
  | zero =>
    simp only [Nat.le_zero,List.length_eq_zero_iff] at a b d e g
    subst t p j c h
    have empty : fields [] [] [] [] [] i = false := by
      unfold fields
      split <;> simp [bit,resident,Tape.top]
    rw [empty]
    change Tape.top ((List.replicate 3 false).drop i)=false
    have h0 := blank 3 i
    rw [List.drop_nil] at h0
    exact h0
  | succ k ih =>
    by_cases small : i<8
    · have h' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨m,rfl⟩ : ∃ m, i=8+m := ⟨i-8,by omega⟩
    rw [jump,bit,← List.drop_drop]
    change bit (sequence k t.tail p.tail j.tail c.tail h.tail) m = _
    apply ih <;> simp <;> omega

variable {n : Nat}
def image (P : Program n) (s : State n) :=
  board (data s) (code P) s.log (light (address P s.q).length) (light s.left.length)
def below (P : Program n) (x : Word) (s : State n) :=
  shadow (52*(code P).length+26*x.length+78) s.log

theorem equivalent (P : Program n) (x : Word) (s : State n) (u : C)
    (k : Nat) (ready : Ready P s k) :
    Match (display P s x k) u ↔ Fits (image P s) (below P x s) 96 2 u := by
  obtain ⟨a,b,d,e,g⟩ := ready
  have eq (i : Nat) : Tape.top ((display P s x k).left.drop i) = image P s (2+1+i) := by
    have v := column _ _ _ (light (address P s.q).length) (light s.left.length)
      k a b d (by simp [light,z];omega) (by simp [light,z];omega) (3+i)
    rw [bit,← List.drop_drop] at v
    unfold image board
    rw [ite_eq_right (by omega)]
    exact v
  constructor
  · intro h
    exact ⟨h.1.symm,h.2.1.symm,fun i => (h.2.2.2 i).symm.trans (eq i),h.2.2.1.symm⟩
  · intro h
    exact ⟨h.state.symm,h.bit.symm,h.right.symm,fun i => (eq i).trans (h.left i).symm⟩

theorem canonical (P : Program n) (x : Word) (s : State n) (u : C) :
    R P x s u ↔ Fits (image P s) (below P x s) 96 2 u := by
  constructor
  · rintro ⟨k,h,z⟩
    exact (equivalent P x s u k h).mp z
  · intro f
    let k := (data s).length+(code P).length+s.log.length+(address P s.q).length+s.left.length+1
    have h : Ready P s k := by unfold ArticleDispatchEntry.Ready k;omega
    exact ⟨k,h,(equivalent P x s u k h).mpr f⟩

end
end ArticleSquare
#print axioms ArticleSquare.column
#print axioms ArticleSquare.canonical
