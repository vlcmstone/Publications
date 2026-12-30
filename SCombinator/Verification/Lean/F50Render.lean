import F50Factors

/- The same local representative is used in all larger prefixes.
   The state brought into a child is independent of the sibling. -/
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

variable {T D E : Task p M} {U : MapAt n} {S : Shape} {e : Label n}

def Active (U : MapAt n) : Prop :=
  ∀ (s : Word) (i : Bool) e, U (s++[i])=some e → ∃ c, U s=some (c,none)

theorem Active.sub (h : Active U) (i : Bool) : Active (fun s => U (i::s)) :=
  fun s j e d => h (i::s) j e d

theorem Active.prior (h : Active U) (k : U (i::s)=some e) :
    ∃ c, U []=some (c,none) := by
  induction s generalizing U e i with
  | nil => exact h [] i e k
  | cons j s ih =>
    obtain ⟨c,w⟩ := ih (h.sub i) k
    exact h [] i (c,none) w

theorem active (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Active (View.target p M z) := by
  intro s i e h
  simp only [View.target,←Numbering.atRoot] at h ⊢
  exact Focus.origin h

def render : Shape → Task p M → Tree
  | .leaf,T => (chooseLocal T).before
  | .fork l r,T =>
    match (chooseLocal T).children with
    | .endAt => (chooseLocal T).paid
    | .children a b t => duo (render l a) (render r b) t

structure Good (T : Task p M) (S : Shape) (x : Tree) : Prop where
  path : Path T.start x
  fixed : Fixed p M x
  off : ∀ s, has S s=false → T.read x s=T.read T.start s
  on : ∀ U, Active U → View.Includes (T.read x) U →
    ∀ s e, has S s=true → U s=some e → T.read x s=some e

theorem Good.leaf (h : Start T a b) : Good T .leaf a := by
  refine ⟨h.1,h.2.1,fun s _ => congrFun h.2.2.1 s,?_⟩
  intro U _ _ s _ w
  cases w

theorem Good.finalSlot (h : Start T a b) (k : Expose T b .endAt) :
    Good T (.fork L R) b := by
  obtain ⟨d,_,_,f,g,⟨j,o⟩,r,_⟩ := h
  refine ⟨d.trans f,g,?_,?_⟩
  · rintro (_|⟨i,s⟩) u
    · simp [has] at *
    exact r _ (List.cons_ne_nil i s)
  · intro U u v s e _ w
    cases s with
    | nil =>
      rw [← w]
      exact o.trans (v [] j o).symm
    | cons i s =>
      obtain ⟨c,m⟩ := u.prior w
      obtain ⟨c',a,t⟩ := k
      have l := v [] (c',some a) (by rw [t];rfl)
      rw [m] at l
      cases l

theorem Good.pair (h : Start T a b) (k : Expose T b (.children D E l))
    (sx : Good D L x) (sy : Good E R y) : Good T (.fork L R) (duo x y l) := by
  obtain ⟨d,_,_,f,g,⟨j,o⟩,r,_⟩ := h
  obtain ⟨z,m,w,e⟩ := k
  obtain ⟨v,u⟩ := m.change sx.path sy.path
  have p := z.trans u
  obtain ⟨t,left,right⟩ := e x y sx.path sy.path
  obtain ⟨_,lo,hi⟩ := e _ _ (.nil _) (.nil _)
  refine ⟨(d.trans f).trans p,Fixed.build (g.1.down p) v sx.fixed.2 sy.fixed.2,?_,?_⟩
  · rintro (_|⟨i,s⟩) off
    · simp [has] at *
    rw [← r _ (List.cons_ne_nil i s),← w]
    cases i
    · rw [left,lo]
      exact sx.off s off
    · rw [right,hi]
      exact sy.off s off
  · intro U active incl s y₀ on found
    cases s with
    | nil =>
      have k := t.trans o
      rw [← found]
      exact k.trans (incl [] j k).symm
    | cons i s =>
      cases i
      · rw [left]
        refine sx.on _ (active.sub false) ?_ s y₀ on found
        intro u e a
        exact incl (false::u) e ((left u).trans a)
      · rw [right]
        refine sy.on _ (active.sub true) ?_ s y₀ on found
        intro u e a
        exact incl (true::u) e ((right u).trans a)

theorem good (S : Shape) (T : Task p M) : Good T S (render S T) := by
  induction S generalizing T with
  | leaf => exact Good.leaf (chooseLocal T).first
  | fork L R ih jh =>
    rw [render]
    generalize chooseLocal T = C
    rcases C with ⟨a,b,k,h,f⟩
    cases k with
    | endAt => exact Good.finalSlot h f
    | children d e l => exact Good.pair h f (ih d) (jh e)

theorem laterPaid (T : Task p M) (L R : Shape) :
    Path (chooseLocal T).paid (render (.fork L R) T) := by
  rw [render]
  generalize chooseLocal T = C
  rcases C with ⟨a,b,k,h,f⟩
  cases k with
  | endAt => exact .nil _
  | children d e l =>
    obtain ⟨z,m,_,_⟩ := f
    exact z.trans (m.change (good L d).path (good R e).path).2

theorem forward (h : Extends L R) (T : Task p M) : Path (render L T) (render R T) := by
  induction h generalizing T with
  | leaf s =>
    cases s with
    | leaf => exact .nil _
    | fork u v => exact (chooseLocal T).first.2.2.2.1.trans (laterPaid T u v)
  | fork _ _ ih jh =>
    rw [render,render]
    cases (chooseLocal T).children with
    | endAt => exact .nil _
    | children d e l => exact under ((ih d).pair (jh e)) (same l)

end

#print axioms Fixed50.SectionProof.Active.sub
#print axioms Fixed50.SectionProof.Active.prior
#print axioms Fixed50.SectionProof.active
#print axioms Fixed50.SectionProof.Good.leaf
#print axioms Fixed50.SectionProof.Good.finalSlot
#print axioms Fixed50.SectionProof.Good.pair
#print axioms Fixed50.SectionProof.good
#print axioms Fixed50.SectionProof.laterPaid
#print axioms Fixed50.SectionProof.forward
end Fixed50.SectionProof
