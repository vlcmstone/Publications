import F50ClockBarrier
import F50TranscriptEnd
import F50Separation

/- Information available at first validation on a single universal file.
   The future input to a decoder consists of every exact increment and
   every duplicated term, aligned at validation. There is no access to
   the absolute date or to the whole tree unless encoded in the advice. -/
namespace Fixed50.BoundaryInfo
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (frame)
open Fixed50.Result (tree)
open Fixed50.Transcript (Answers OneFile)
open Fixed50.Receipt (First)
open Fixed50.ClockBarrier (sameTail common)
open Fixed50.Histories (messages binary)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

abbrev Future := (Nat → Nat) × (Nat → Tree)
def startAt (p : Word) (c : Code) (x : Word) := tree p (frame c x)
def Copy (x : Word) := Part.some x

variable {p : Word} {c : Code} {f : Word →. Word} {x y : Word} {n : Nat} {Q : Type}

theorem uniqueTail (s : Answers p c x (f x)) (e : y ∈ f x) :
    (∃ i t, First (startAt p c x) i t) ∧
    ∀ i t, First (startAt p c x) i t → sameTail (startAt p c x) i = common := by
  obtain ⟨k,⟨t,h,v,_⟩,_⟩ := (s.2.1 y).mp e
  refine ⟨⟨k,t,h.1⟩,?_⟩
  intro j u g
  have d : j=k := (Receipt.unique g h.1).1
  subst j
  exact Prod.ext v.jumps v.arguments

def Decodes (p : Word) (c : Code) (f : Word →. Word) (advice : Word → Q) :=
  ∃ D : Q → Future → Word, ∀ x y, y ∈ f x → ∀ i t, First (startAt p c x) i t →
    D (advice x) (sameTail (startAt p c x) i) = y

theorem factors (h : ∀ x, Answers p c x (f x)) (advice : Word → Q) :
    Decodes p c f advice ↔ ∃ g : Q → Word, ∀ x y, y ∈ f x → g (advice x)=y := by
  constructor
  · rintro ⟨D,s⟩
    refine ⟨fun q => D q common,?_⟩
    intro x y e
    obtain ⟨⟨i,t,g⟩,b⟩ := uniqueTail (h x) e
    have r := s x y e i t g
    rw [b i t g] at r
    exact r
  · rintro ⟨g,b⟩
    exact ⟨fun q _ => g q,fun x y e _ _ _ => b x y e⟩

/-- At each input the retained label may be chosen arbitrarily.
    A different decoder D may be used for each length and code. -/
def Enough (p : Word) (c : Code) (n : Nat) (pool : List Q) :=
  ∃ D : Q → Future → Word, ∀ x : Word, x.length=n →
    ∃ q ∈ pool, ∃ i t, First (startAt p c x) i t ∧ D q (sameTail (startAt p c x) i)=x

theorem lower (h : ∀ x, Answers p c x (Copy x)) (pool : List Q)
    (e : Enough p c n pool) : 2^n ≤ pool.length := by
  obtain ⟨D,g⟩ := e
  apply Histories.count n (fun q => D q common) pool
  intro x b
  obtain ⟨q,m,i,t,u,d⟩ := g x b
  have r := uniqueTail (f:=Copy) (h x) (Part.mem_some x)
  rw [r.2 i t u] at d
  exact ⟨q,m,d⟩

theorem member (b : x.length=n) : x ∈ messages n := by
  subst n
  induction x with
  | nil => simp [messages]
  | cons a t ih =>
    rw [List.length_cons,messages]
    cases a
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t,ih,rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,ih,rfl⟩))

theorem sharp (h : ∀ x, Answers p c x (Copy x)) (n : Nat) :
    (∀ (α : Type) (pool : List α), Enough p c n pool → 2^n ≤ pool.length) ∧
    ∃ pool : List Word, pool.Nodup ∧ pool.length=2^n ∧ Enough p c n pool := by
  refine ⟨fun _ pool => lower h pool, messages n,(binary n).2.1,(binary n).1,
    fun x _ => x,?_⟩
  intro x b
  obtain ⟨i,t,e⟩ := (uniqueTail (f:=Copy) (h x) (Part.mem_some x)).1
  exact ⟨x,member b,i,t,e,rfl⟩

def Cost (p : Word) : Prop :=
    (∀ c f, Transcript.Denotes c f → ∀ (α : Type) (advice : Word → α),
      Decodes p c f advice ↔ ∃ g : α → Word, ∀ x y, y ∈ f x → g (advice x)=y) ∧
    (∃ c : Code, (∀ x, Answers p c x (Copy x)) ∧ ∀ n : Nat,
      (∀ (α : Type) (pool : List α), Enough p c n pool → 2^n ≤ pool.length) ∧
      ∃ pool : List Word, pool.Nodup ∧ pool.length=2^n ∧ Enough p c n pool)

theorem holds (s : OneFile p) : Cost p := by
  refine ⟨fun c f e _ advice => factors ((s.2.1 c f).mp e) advice,?_⟩
  have g : Partrec Copy := Computable.id (α:=Word)
  obtain ⟨i,h⟩ := (s.2.2.2.1 Copy).mp g
  exact ⟨i,h,sharp h⟩

def Joint :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
    let p := file q (Blocks.twin T)
    WordRoot.Program q T Index.interpreter ∧ Primrec₂ (Index.encodeAt p) ∧
    OneFile p ∧ Cost p

theorem attach (h : Transcript.Claim) : Joint := by
  obtain ⟨n,T,q,s,g,r⟩ := h.2
  exact ⟨n,T,q,s,g,r,holds r⟩

end
#print axioms Fixed50.BoundaryInfo.uniqueTail
#print axioms Fixed50.BoundaryInfo.factors
#print axioms Fixed50.BoundaryInfo.lower
#print axioms Fixed50.BoundaryInfo.member
#print axioms Fixed50.BoundaryInfo.sharp
#print axioms Fixed50.BoundaryInfo.holds
#print axioms Fixed50.BoundaryInfo.attach
end Fixed50.BoundaryInfo
