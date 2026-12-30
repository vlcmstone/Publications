import F50Render

/- Passing from one prefix to the next pays first. All subsequent
   preparations belong to the same factor. No law for arbitrary batches. -/
namespace Fixed50.SectionProof
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (side atSide)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Mount Patch)
open Relay.Fibre (Live)
open Relay.Canopy (Shape Extends)
open Relay.Forest (has)
open Fixed50.FrontierProof (MapAt Guide Wing Fixed Pair direct arrange)
open LeftmostH (Step)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {L R A B : Shape}

open Contract (chain)
open Relay.Ladder (Add)
variable {T D E : Task p M} {U : MapAt n} {S : Shape} {e : Label n}

def Instant (T : Task p M) (s : Word) (x y : Tree) :=
  ∃ z, Step x z ∧ Path z y ∧ Fixed p M z ∧ T.read z s=T.read y s

theorem immediate (T : Task p M) (a : T.read (render .leaf T) []=none) :
    Instant T [] (render .leaf T) (render (.fork .leaf .leaf) T) := by
  obtain ⟨_,_,_,_,q,_,_,h⟩ := (chooseLocal T).first
  refine ⟨_,headStep (h a),laterPaid _ _ _,q,?_⟩
  rw [render]
  generalize chooseLocal T = C
  rcases C with ⟨x,y,k,f,g⟩
  cases k with
  | endAt => rfl
  | children d e l =>
    obtain ⟨_,_,_,b⟩ := g
    exact (b _ _ (good .leaf d).path (good .leaf e).path).1.symm

theorem underList (k : Step x y) (l : List Tree) : Step (chain x l) (chain y l) := by
  induction l generalizing x y with
  | nil => exact k
  | cons _ l ih => exact ih (.left _ k)

theorem firstLeft (q : Fixed p M a) (f : Expose T a (.children D E l))
    (v : Good D L x) (w : Good D R y) (r : Good E S t)
    (ih : D.read x s=none → D.read y s=some e → Instant D s x y)
    (off : T.read (duo x t l) (false::s)=none)
    (on : T.read (duo y t l) (false::s)=some e) :
    Instant T (false::s) (duo x t l) (duo y t l) := by
  obtain ⟨p,m,_,u⟩ := f
  rw [(u _ _ v.path r.path).2.1 s] at off
  rw [(u _ _ w.path r.path).2.1 s] at on
  obtain ⟨z,k,h,o,d⟩ := ih off on
  have g : Path D.start z := v.path.trans (.more k (.nil _))
  obtain ⟨j,b⟩ := m.change g r.path
  refine ⟨duo z t l,underList (.left t k) l,under (h.pair (.nil _)) (same l),
    Fixed.build (q.1.down (p.trans b)) j o.2 r.fixed.2,?_⟩
  rw [(u _ _ g r.path).2.1 s,(u _ _ w.path r.path).2.1 s,d]

theorem firstRight (q : Fixed p M a) (f : Expose T a (.children D E l))
    (v : Good E L x) (w : Good E R y) (r : Good D S t)
    (ih : E.read x s=none → E.read y s=some e → Instant E s x y)
    (off : T.read (duo t x l) (true::s)=none)
    (on : T.read (duo t y l) (true::s)=some e) :
    Instant T (true::s) (duo t x l) (duo t y l) := by
  obtain ⟨p,m,_,u⟩ := f
  rw [(u _ _ r.path v.path).2.2 s] at off
  rw [(u _ _ r.path w.path).2.2 s] at on
  obtain ⟨z,k,h,o,d⟩ := ih off on
  have g : Path E.start z := v.path.trans (.more k (.nil _))
  obtain ⟨j,b⟩ := m.change r.path g
  refine ⟨duo t z l,underList (.right t k) l,under ((Path.nil _).pair h) (same l),
    Fixed.build (q.1.down (p.trans b)) j r.fixed.2 o.2,?_⟩
  rw [(u _ _ r.path g).2.2 s,(u _ _ r.path w.path).2.2 s,d]

theorem instant (h : Add s L R) (T : Task p M)
    (off : T.read (render L T) s=none) (on : T.read (render R T) s=some e) :
    Instant T s (render L T) (render R T) := by
  induction h generalizing T with
  | root => exact immediate T off
  | @left s u v r d ih =>
    rw [render] at off on
    rw [render,render]
    generalize chooseLocal T = C at off on ⊢
    rcases C with ⟨a,b,k,g,f⟩
    cases k with
    | endAt => have hx := off.symm.trans on; contradiction
    | children j w l =>
      exact firstLeft g.2.2.2.2.1 f (good u j) (good v j) (good r w) (ih j) off on
  | @right s u v r d ih =>
    rw [render] at off on
    rw [render,render]
    generalize chooseLocal T = C at off on ⊢
    rcases C with ⟨a,b,k,g,f⟩
    cases k with
    | endAt => have hx := off.symm.trans on; contradiction
    | children j w l =>
      exact firstRight g.2.2.2.2.1 f (good u w) (good v w) (good r j) (ih w) off on

end

#print axioms Fixed50.SectionProof.immediate
#print axioms Fixed50.SectionProof.underList
#print axioms Fixed50.SectionProof.firstLeft
#print axioms Fixed50.SectionProof.firstRight
#print axioms Fixed50.SectionProof.instant
end Fixed50.SectionProof
