import ArticleProducer

/- A local forward simulation suffices in both directions. Count only
   real moving instructions. A putative target halt at time i bounds
   the number of source steps by i, regardless of the initialization,
   conversion cost, or growth of intermediate walks. -/
namespace ArticleDispatch
open Relay Fixed50 ArticleProducer ArticlePhysical ArticleWalk
open Fixed50.Single (Raw Realizes z)
open LinearBridge (literal)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section

inductive Walk : C → Nat → C → Prop
 | done (c) : Walk c 0 c
 | next {c r w d n y} : machine c.q c.a = some (r,w,d) →
     Walk (Tape.move c r w d) n y → Walk c (n+1) y

variable {c y t : C} {k m i : Nat} {out : Word}

theorem concat (a : Walk c k y) (b : Walk y m t) : Walk c (k+m) t := by
  induction a with
  | done => rw [Nat.zero_add]; exact b
  | next h _ ih => rw [Nat.succ_add]; exact .next h (ih b)

theorem cross {d : Bool} (a : Cross d k c y) : Walk c k y := by
  induction a with
  | done => exact .done _
  | next _ _ h _ ih => exact .next h ih

theorem byPath (e : ArticleTable.PathSpec) (member : e ∈ ArticleTable.paths)
    (w d : Bool) (start : e.start=c.q.val) (b : e.read=c.a.toNat)
    (write : e.write=w.toNat) (dir : e.right=d.toNat)
    (bits : allowed (e.steps-1) (e.zeros/2) (ahead c d)) :
    ∃ y, Walk c ((e.steps-1)+1) y ∧ y.q.val=e.target := by
  obtain ⟨_,u,f,a,g,_⟩ := crossing e member w d c start b write dir bits
  exact ⟨u,.next f (cross a),g⟩

def At (c : C) (i : Nat) (w : Word) : Prop :=
  let v := Tape.trace machine c i
  machine v.q v.a = none ∧ LogProof.readTape (v.a::v.right) = w

theorem pull (a : Walk c k y) :
    At c i out → ∃ j, k+j=i ∧ At y j out := by
  induction a generalizing i with
  | done => exact fun g => ⟨i,Nat.zero_add _,g⟩
  | next h _ ih =>
    intro g
    cases i with
    | zero =>
      unfold At at g
      simp only [Tape.trace,h] at g
      cases g.1
    | succ i =>
      unfold At at g
      rw [Tape.trace,Tape.next,h] at g
      obtain ⟨j,l,s⟩ := ih g
      exact ⟨j,by omega,s⟩

theorem push (a : Walk c k y) (g : At y i out) : At c (k+i) out := by
  induction a with
  | done => rw [Nat.zero_add]; exact g
  | next h _ ih =>
    unfold At
    rw [Nat.succ_add,Tape.trace,Tape.next,h]
    exact ih g

def End (c : C) (w : Word) : Prop :=
  c.q=(664 : Fin 828) ∧ ∃ rest, c.a::c.right = ReadoutH.frame (literal w) ++ rest

theorem terminal (e : End c out) (i : Nat) : At c i (literal out) := by
  obtain ⟨q,r,h⟩ := e
  have stop : machine c.q c.a = none := by rw [q]; exact ArticleWalk.stop _
  have f : Tape.trace machine c i=c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Tape.trace,show Tape.next machine c=c by simp [Tape.next,stop]]; exact ih
  unfold At
  rw [f]
  exact ⟨stop,by rw [h]; exact LogProof.framed _ _⟩

variable {n : Nat} {P : Program n} {x : Word} {s : State n}
def boot (P : Program n) (x : Word) : C := Contract.input 0 (z (code P) x)

structure Invariant (P : Program n) (x : Word) (R : State n → C → Prop) : Prop where
  enter : ∃ k c, Walk (boot P x) k c ∧ R (initial n x) c
  moves : ∀ s c a, R s c → P s.q s.a = some a →
    ∃ k y, Walk c (k+1) y ∧ R (takeStep s a) y
  finish : ∀ s c, R s c → P s.q s.a = none →
    ∃ k y, Walk c k y ∧ End y s.log

variable {R : State n → C → Prop}

theorem forward (h : Invariant P x R) (u : Returns P s out)
    (r : R s c) : ∃ i, At c i (literal out) := by
  induction u generalizing c with
  | stop v =>
    obtain ⟨k,y,a,g⟩ := h.finish _ _ r v
    exact ⟨_,push a (terminal g 0)⟩
  | more v _ ih =>
    obtain ⟨k,y,a,g⟩ := h.moves _ _ _ r v
    obtain ⟨i,last⟩ := ih g
    exact ⟨_,push a last⟩

theorem backward (h : Invariant P x R) (i : Nat)
    (r : R s c) (u : At c i out) : ∃ w, Returns P s w ∧ out=literal w := by
  induction i using Nat.strongRecOn generalizing s c with
  | ind i ih =>
    cases a : P s.q s.a with
    | none =>
      obtain ⟨_,y,l,g⟩ := h.finish _ _ r a
      obtain ⟨j,_,z⟩ := pull l u
      exact ⟨_,.stop a,z.2.symm.trans (terminal g j).2⟩
    | some op =>
      obtain ⟨k,_,l,g⟩ := h.moves _ _ _ r a
      obtain ⟨j,b,z⟩ := pull l u
      obtain ⟨w,v,e⟩ := ih j (by omega) g z
      exact ⟨w,.more a v,e⟩

theorem criterion (h : Invariant P x R) :
    Raw machine (code P) x out ↔ ∃ w, Returns P (initial n x) w ∧ out=literal w := by
  obtain ⟨_,_,a,r⟩ := h.enter
  constructor
  · rintro ⟨i,v⟩
    obtain ⟨j,_,u⟩ := pull a (i:=i) (out:=out) v
    exact backward h j r u
  · rintro ⟨w,v,rfl⟩
    obtain ⟨j,g⟩ := forward h v r
    exact ⟨_,push a g⟩

def Phases := ∀ n, ∀ P : Program n, ∀ x, ∃ R, Invariant P x R

theorem realization (h : Phases) : Realizes machine Halts Legal := by
  rintro v ⟨n,P,rfl⟩ x w
  constructor
  · intro r
    obtain ⟨_,s⟩ := h n P x
    obtain ⟨y,g,e⟩ := (criterion s).mp r
    exact ⟨y,⟨n,P,rfl,g⟩,e⟩
  · rintro ⟨y,⟨m,Q,e,g⟩,d⟩
    obtain ⟨_,s⟩ := h m Q x
    rw [← e]
    exact (criterion s).mpr ⟨y,g,d⟩
end
end ArticleDispatch
#print axioms ArticleDispatch.byPath
#print axioms ArticleDispatch.criterion
#print axioms ArticleDispatch.realization
