import F50Prime

/- A finite binary tree of requests. A mark occupies a whole factor,
   hence no descendant of a mark can be requested in the same round. -/
namespace Fixed50.FrontierProof
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}
open Relay.Fresh (side atSide atZero)
open Fixed50.Cube (Layout Mask)

inductive Request where
  | skip
  | mark (index : Nat)
  | fork (low high : Request)

def names : Request → List Nat
  | .skip => []
  | .mark j => [j]
  | .fork a b => names a ++ names b

def key : Request → Word → Option Nat
  | .skip, _ => none
  | .mark j, [] => some j
  | .mark _, _::_ => none
  | .fork _ _, [] => none
  | .fork l _, false::s => key l s
  | .fork _ r, true::s => key r s

def Fit : Request → MapAt n → Prop
  | .skip, _ => True
  | .mark _, v => v []=none
  | .fork l r, v => (∃ c, v []=some (c,none)) ∧ Fit l (fun s => v (false::s)) ∧
        Fit r (fun s => v (true::s))

def Effect (d : Request) (m : Mask) (v w : MapAt n) :=
  ∀ s, match key d s with
    | none => w s=v s
    | some j => v s=none ∧ (w s).isSome=m j

def Prepared (d : Request) (x : Tree) (read : Tree → MapAt n) :=
  ∃ f, Layout (names d) x f ∧
    ∀ m, Patch (f m) (f m) ∧ Effect d m (read x) (read (f m))

variable {d0 e : Request} {read test : Tree → MapAt n}

theorem retain (f : Patch x x) (read : Tree → MapAt n) : Prepared .skip x read := by
  refine ⟨fun _ => x,.still _,fun _ => ⟨f,?_⟩⟩
  intro s
  simp [key]

theorem Prepared.readAs (g : Prepared d0 x read)
    (e : ∀ t, Path x t → read t=test t) : Prepared d0 x test := by
  obtain ⟨f,l,k⟩ := g
  refine ⟨f,l,?_⟩
  intro m
  rw [← e _ (.nil _),← e _ (l.access m)]
  exact k m

theorem Prepared.before (g : Prepared d0 y read) (h : Path x y) (e : read x=read y) :
    Prepared d0 x read := by
  obtain ⟨f,l,k⟩ := g
  refine ⟨f,.wait h l,?_⟩
  intro m
  rw [e]
  exact k m

theorem one (k : Nat) (g : Wing p M c i x) (q : Fixed p M x) (h : spot p c x=none) :
    Prepared (.mark k) x (side p c) := by
  obtain ⟨a,b,v,f,j,u,r,t,off,on,no⟩ := g.prime q h
  refine ⟨fun m => if m k then b else a,.wait f (.last k (headStep j) u),?_⟩
  intro m
  cases e : m k with
  | false =>
    simp only [e,Bool.false_eq_true,ite_false]
    refine ⟨r.2,?_⟩
    intro w
    cases w <;> simp [key,side,h,off,e]
  | true =>
    simp only [e,ite_true]
    refine ⟨t.2,?_⟩
    intro w
    cases v <;> cases w <;> simp [key,side,h,on,terminal,walk,no,e]

theorem combine (g : Pair p M c x a b r)
    (l : Prepared d0 a (side p c)) (k : Prepared e b (side p c)) :
    Prepared (.fork d0 e) x (direct p c) := by
  obtain ⟨m,w,_⟩ := g
  obtain ⟨f,h,u⟩ := l
  obtain ⟨j,o,v⟩ := k
  have access : Path x (chain (app a b) r) := by rw [m.1];exact .nil _
  refine ⟨fun z => duo (f z) (j z) r,Gate.prepare_frontier access m.2.1 h o,?_⟩
  intro z
  obtain ⟨k,d⟩ := m.change (h.access z) (o.access z)
  refine ⟨(Fixed.build (w.down d) k (u z).1 (v z).1).2,?_⟩
  intro t
  cases t with
  | nil => simp [key,direct,walk]
  | cons bit s =>
    cases bit
    · simp only [key,direct,atSide k,atSide m,Bool.cond_false]
      exact (u z).2 s
    · simp only [key,direct,atSide k,atSide m,Bool.cond_true]
      exact (v z).2 s

def Parent (d : Request) (p : Fin n) (M : ROM.Machine n) :=
  ∀ {c x}, Guide p M c x → Fixed p M x → Fit d (direct p c x) → Prepared d x (direct p c)

def Branch (d : Request) (p : Fin n) (M : ROM.Machine n) :=
  ∀ {c x i}, Wing p M c i x → Fixed p M x → Fit d (side p c x) → Prepared d x (side p c)

theorem parents (l : Branch d0 p M) (k : Branch e p M) : Parent (.fork d0 e) p M := by
  intro c x h q fit
  obtain ⟨y,a,b,r,t,u,j⟩ := arrange h q
  have eq : direct p c x=direct p c y := funext u
  rw [eq,Fit] at fit
  obtain ⟨_,l',r'⟩ := fit
  have a' : (fun s => direct p c y (false::s))=side p c a := by
    funext s
    exact atSide j.1 false s
  have b' : (fun s => direct p c y (true::s))=side p c b := by
    funext s
    exact atSide j.1 true s
  rw [a'] at l'
  rw [b'] at r'
  obtain ⟨m,g,a0,b0,a1,b1⟩ := j
  exact (combine ⟨m,g,a0,b0,a1,b1⟩
    (l a0 a1 l') (k b0 b1 r')).before t eq

theorem branches (g : Parent (.fork d0 e) p M) : Branch (.fork d0 e) p M := by
  intro c x i h q f
  have root := f
  rw [Fit] at root
  obtain ⟨⟨b,t⟩,_⟩ := root
  cases w : spot p c x with
  | none => simp [side,w] at t
  | some z =>
    cases z with
    | inl o => simp [side,w,terminal] at t
    | inr d =>
      obtain ⟨r,u⟩ := h.edit w
      have eq (a : Tree) (k : Path x a) : direct p d a=side p c a := by
        funext s
        simp only [direct,side,u _ k]
      rw [← eq x (.nil _)] at f
      exact (g r q f).readAs eq

theorem prepare (d : Request) (p : Fin n) (M : ROM.Machine n) :
    Parent d p M ∧ Branch d p M := by
  induction d with
  | skip =>
    constructor
    · intro _ _ _ q _
      exact retain q.2 _
    · intro _ _ _ _ q _
      exact retain q.2 _
  | mark k =>
    constructor
    · intro c x _ _ h
      simp [Fit,direct,walk] at h
    · intro _ _ _ g q h
      exact one k g q (atZero.mp h)
  | fork a b ih kh =>
    have r : Parent (.fork a b) p M := parents ih.2 kh.2
    exact ⟨r,branches r⟩

#print axioms Fixed50.FrontierProof.retain
#print axioms Fixed50.FrontierProof.Prepared.readAs
#print axioms Fixed50.FrontierProof.Prepared.before
#print axioms Fixed50.FrontierProof.one
#print axioms Fixed50.FrontierProof.combine
#print axioms Fixed50.FrontierProof.parents
#print axioms Fixed50.FrontierProof.branches
#print axioms Fixed50.FrontierProof.prepare
end Fixed50.FrontierProof
