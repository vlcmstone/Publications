import F50Exact

/- The request is deliberately absent from the domain of chooseLocal.
   Selecting a child never changes the representative of its sibling. -/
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

structure Task (p : Fin n) (M : ROM.Machine n) where
  start : Tree
  read : Tree → MapAt n
  fixed : Fixed p M start
  origin : (∃ c, read=direct p c ∧ Guide p M c start) ∨
    (∃ c i, read=side p c ∧ Wing p M c i start)

def root (g : Guide p M c x) (q : Fixed p M x) : Task p M :=
  ⟨x,direct p c,q,.inl ⟨c,rfl,g⟩⟩
def arm (g : Wing p M c i x) (q : Fixed p M x) : Task p M :=
  ⟨x,side p c,q,.inr ⟨c,i,rfl,g⟩⟩

variable {T : Task p M}

def Start (T : Task p M) (a b : Tree) :=
  Path T.start a ∧ Fixed p M a ∧ T.read a=T.read T.start ∧
  Path a b ∧ Fixed p M b ∧ (∃ e, T.read b []=some e) ∧
  (∀ s : Word, s≠[] → T.read b s=T.read T.start s) ∧
  (T.read a []=none → H a=some b)

def Outcome (T : Task p M) (b : Tree) :=
  (∃ c w, T.read b=terminal c w) ∨
  (∃ c, Guide p M c b ∧ ∀ y, Path b y → T.read y=direct p c y)

theorem decideSide (k : T.read=side p c) (h : Wing p M c i x)
    {e} (d : spot p c x=some e) : Outcome T x := by
  cases e with
  | inl w =>
    left
    exact ⟨c,w,by funext s;rw [k,side,d]⟩
  | inr j =>
    right
    obtain ⟨g,f⟩ := h.edit d
    refine ⟨j,g,?_⟩
    intro y r
    funext s
    rw [k,side,f y r]
    rfl

theorem existing (h : ∃ e, T.read T.start []=some e) :
    Start T T.start T.start := by
  refine ⟨.nil _,T.fixed,rfl,.nil _,T.fixed,h,fun _ _ => rfl,?_⟩
  intro no
  obtain ⟨_,e⟩ := h
  rw [no] at e
  contradiction

theorem beginAt (T : Task p M) : ∃ a b, Start T a b ∧ Outcome T b := by
  rcases T.origin with ⟨c,k,h⟩|⟨c,i,k,h⟩
  · have u : T.read T.start []=some (c,none) := by rw [k];rfl
    exact ⟨_,_,existing ⟨_,u⟩,.inr ⟨c,h,fun _ _ => congrFun k _⟩⟩
  cases d : spot p c T.start with
  | some e =>
    have u : ∃ b, T.read T.start []=some b := by
      rw [k,side,d]
      cases e <;> exact ⟨_,rfl⟩
    exact ⟨_,_,existing u,decideSide k h d⟩
  | none =>
    obtain ⟨a,b,e,f,j,_,g,q,l,o,r⟩ := h.prime T.fixed d
    have path := f.trans (.more (headStep j) (.nil _))
    refine ⟨a,b,⟨f,g,?_,.more (headStep j) (.nil _),q,?_,?_,fun _ => j⟩,
      decideSide k (h.down path) o⟩
    · funext s
      simp only [k,side,d,l]
    · rw [k,side,o]
      cases e <;> exact ⟨_,rfl⟩
    · rintro (_|⟨bit,w⟩) nonempty
      · contradiction
      · cases e <;> simp [k,side,terminal,walk,d,o,r]

inductive Factors (p : Fin n) (M : ROM.Machine n) where
  | endAt
  | children (left right : Task p M) (suffix : List Tree)

def Expose (T : Task p M) (b : Tree) : Factors p M → Prop
  | .endAt => ∃ c w, T.read b=terminal c w
  | .children a d l =>
      Path b (duo a.start d.start l) ∧ Mount (duo a.start d.start l) a.start d.start l ∧
      T.read (duo a.start d.start l)=T.read b ∧
      ∀ x y, Path a.start x → Path d.start y →
        T.read (duo x y l) []=T.read b [] ∧
        (∀ s, T.read (duo x y l) (false::s)=a.read x s) ∧
        (∀ s, T.read (duo x y l) (true::s)=d.read y s)

theorem expose (q : Fixed p M b) (g : Outcome T b) : ∃ e, Expose T b e := by
  rcases g with h|⟨c,k,t⟩
  · exact ⟨.endAt,h⟩
  obtain ⟨v,a,d,l,h,r,m,f,u,w,g,j⟩ := arrange k q
  have eq := m.1
  subst v
  refine ⟨.children (arm u g) (arm w j) l,h,m,?_,?_⟩
  · change T.read (duo a d l)=T.read b
    rw [t _ h,t _ (.nil _)]
    exact (funext r).symm
  · intro x y e z
    obtain ⟨i,k⟩ := m.change e z
    change T.read (duo x y l) []=T.read b [] ∧
      (∀ s, T.read (duo x y l) (false::s)=side p c x s) ∧
      ∀ s, T.read (duo x y l) (true::s)=side p c y s
    rw [t _ (h.trans k),t _ (.nil _)]
    exact ⟨rfl,atSide i false,atSide i true⟩

structure Local (T : Task p M) where
  before : Tree
  paid : Tree
  children : Factors p M
  first : Start T before paid
  next : Expose T paid children

theorem localExists (T : Task p M) : Nonempty (Local T) := by
  obtain ⟨a,b,g,h⟩ := beginAt T
  obtain ⟨r,t⟩ := expose g.2.2.2.2.1 h
  exact ⟨a,b,r,g,t⟩

def chooseLocal (T : Task p M) : Local T := Classical.choice (localExists T)

end

#print axioms Fixed50.SectionProof.decideSide
#print axioms Fixed50.SectionProof.existing
#print axioms Fixed50.SectionProof.beginAt
#print axioms Fixed50.SectionProof.expose
#print axioms Fixed50.SectionProof.localExists
end Fixed50.SectionProof
