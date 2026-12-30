import ArticlePhysical

/- A masked displacement acts on the actual unbounded tape. The hypotheses
   are read conditions on the input side of the tape alone. The conclusion
   supplies the sequence of genuine Tape.move operations, including explicit
   zero writes, and excludes both special control states in the interior. -/
namespace ArticleWalk
open ArticlePhysical ArticleTable
set_option maxHeartbeats 1600000

abbrev C := Tape.Cfg 828
def ahead (c : C) (d : Bool) := if d then c.right else c.left

def allowed : Nat → Nat → List Bool → Prop
 | 0,_,_ => True
 | j+1,m,x => (m%2=1 → Tape.top x = false) ∧ allowed j (m/2) x.tail

theorem padded (n m : Nat) (xs : List Bool) :
    allowed n m (Tape.top xs :: xs.tail) ↔ allowed n m xs := by
  cases n <;> cases xs <;> rfl

inductive Cross (d : Bool) : Nat → C → C → Prop
 | done (c) : Cross d 0 c c
 | next {c r k y} : c.q.val ≠ 96 → c.q.val ≠ 508 →
     machine c.q c.a = some (r,c.a,d) →
     Cross d k (Tape.move c r c.a d) y → Cross d (k+1) c y

theorem literal {d n c y} (p : Cross d n c y) : Tape.trace machine c n = y := by
  induction p with
  | done => rfl
  | next _ _ h _ ih => rw [Tape.trace,Tape.next,h]; exact ih

theorem advance (c : C) (q : Fin 828) (w d : Bool) :
    (Tape.move c q w d).q=q ∧
    (Tape.move c q w d).a=Tape.top (ahead c d) ∧
    ahead (Tape.move c q w d) d=(ahead c d).tail := by
  cases d <;> exact ⟨rfl,rfl,rfl⟩

theorem intermediate (d : Bool) (t n m : Nat) (c : C)
    (test : travel d.toNat t n c.q.val m=true)
    (bits : allowed n m (c.a :: ahead c d)) :
    ∃ y, Cross d n c y ∧ y.q.val=t := by
  induction n generalizing m c with
  | zero =>
    simp only [travel,decide_eq_true_eq] at test
    exact ⟨c,.done c,test.1⟩
  | succ k ih =>
    simp only [travel,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at test
    obtain ⟨⟨⟨⟨h96,h508,lt⟩,h0⟩,h1⟩,tail⟩ := test
    let r : Fin 828 := ⟨(slot (2*c.q.val)-1)/4,lt⟩
    have act : machine c.q c.a = some (r,c.a,d) := by
      apply ArticlePhysical.read
      cases a : c.a with
      | false => exact h0
      | true =>
        rcases h1 with e|e
        · have u : c.a=false := bits.1 e
          rw [a] at u
          contradiction
        · exact e
    have z := advance c r c.a d
    have e : (Tape.move c r c.a d).a :: ahead (Tape.move c r c.a d) d =
        Tape.top (ahead c d) :: (ahead c d).tail := by rw [z.2.1,z.2.2]
    have mask : allowed k (m/2) (Tape.top (ahead c d) :: (ahead c d).tail) := by
      exact (padded _ _ _).mpr bits.2
    obtain ⟨y,p,u⟩ := ih (m/2) (Tape.move c r c.a d) (by rw [z.1]; exact tail)
      (by rw [e]; exact mask)
    exact ⟨y,.next h96 h508 act p,u⟩

theorem crossing (e : PathSpec) (member : e ∈ paths) (w d : Bool) (c : C)
    (start : e.start=c.q.val) (b : e.read=c.a.toNat)
    (write : e.write=w.toNat) (dir : e.right=d.toNat)
    (bits : allowed (e.steps-1) (e.zeros/2) (ahead c d)) :
    ∃ r y, machine c.q c.a = some (r,w,d) ∧
      Cross d (e.steps-1) (Tape.move c r w d) y ∧
      y.q.val=e.target ∧ Tape.trace machine c e.steps=y := by
  have t := conforms.2.1 e member
  simp only [check,start,b,write,dir,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨_,_,_,_,pos,_,_,lt⟩,h⟩,tail⟩ := t
  let r : Fin 828 := ⟨(slot (2*c.q.val+c.a.toNat)-1)/4,lt⟩
  have act : machine c.q c.a = some (r,w,d) := ArticlePhysical.read c.q r c.a w d h
  have z := advance c r w d
  have ok : allowed (e.steps-1) (e.zeros/2)
      ((Tape.move c r w d).a :: ahead (Tape.move c r w d) d) := by
    rw [z.2.1,z.2.2]
    exact (padded _ _ _).mpr bits
  obtain ⟨y,p,g⟩ := intermediate d e.target (e.steps-1) (e.zeros/2) (Tape.move c r w d)
    (by rw [z.1]; exact tail) ok
  refine ⟨r,y,act,p,g,?_⟩
  have l : e.steps=e.steps-1+1 := by omega
  conv => lhs; arg 3; rw [l]
  rw [Tape.trace,Tape.next,act]
  exact literal p

theorem stop (b : Bool) : machine (664 : Fin 828) b = none := by
  rw [absent]
  cases b
  · exact conforms.2.2.1
  · exact conforms.2.2.2
end ArticleWalk
#print axioms ArticleWalk.crossing
#print axioms ArticleWalk.stop
