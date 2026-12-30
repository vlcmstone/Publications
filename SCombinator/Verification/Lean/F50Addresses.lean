import F50Capacity

/- Bridge from ordinary left/right addresses in an unfolded tree.
   No implicit completeness assumption on the inductively painted families. -/
namespace Fixed50.PhysicalUnion
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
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
open Fixed50.Cube (Mask)
open Fixed50.Residue (Unrestricted one)
open Fixed50.View (W)

def ExistsRedex : Tree → Word → Prop
  | t, [] => ∃ f g a, t=red f g a
  | S, _::_ => False
  | app a _, false::s => ExistsRedex a s
  | app _ b, true::s => ExistsRedex b s

abbrev Colors := Word → Option Nat

structure Independent (x : Tree) (C : Colors) : Prop where
  actual : ∀ s j, C s=some j → ExistsRedex x s
  unique : ∀ s t j, C s=some j → C t=some j → s=t
  apart : ∀ s t i j, C s=some i → C t=some j → s <+: t → s=t

def sub (C : Colors) (b : Bool) : Colors := fun s => C (b::s)

variable {C : Colors} {m : Mask} {j₀ : Nat}

theorem Independent.below (h : Independent (app x y) C) (i : Bool) :
    Independent (bif i then y else x) (sub C i) := by
  constructor
  · intro s j r
    have d := h.actual (i::s) j r
    cases i <;> exact d
  · intro s t j a b
    exact (List.cons.inj (h.unique (i::s) (i::t) j a b)).2
  · rintro s t j k a b ⟨l,rfl⟩
    exact (List.cons.inj (h.apart (i::s) (i::(s++l)) j k a b ⟨l,rfl⟩)).2

def contract : Tree → Tree
  | app (app (app S f) g) a => app (app f a) (app g a)
  | x => x

def applyAt : Tree → Colors → Mask → Tree
  | S, _, _ => S
  | app a b, C, m =>
    match C [] with
    | some j => if m j then contract (app a b) else app a b
    | none => app (applyAt a (sub C false) m) (applyAt b (sub C true) m)

def lists (C : Colors) (d : List Nat) := ∀ j, j ∈ d ↔ ∃ s, C s=some j

theorem singleMark (h : Independent x C) (k : C []=some j₀) :
    Unrestricted x (applyAt x C) [j₀] ∧ lists C [j₀] := by
  constructor
  · have u := h.actual [] _ k
    rw [ExistsRedex] at u
    obtain ⟨f,g,a,rfl⟩ := u
    have t : applyAt (red f g a) C =
        (fun m => if m j₀ then app (app f a) (app g a) else red f g a) := by
      funext m
      simp only [red,applyAt,k,contract]
    rw [t]
    exact .coin _ _ _ _
  · intro j
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨_,k⟩
    · rintro ⟨s,w⟩
      have e := h.apart [] s _ _ k w ⟨s,rfl⟩
      rw [← e,k] at w
      exact (Option.some.inj w).symm

theorem paint (h : Independent x C) :
    ∃ d, Unrestricted x (applyAt x C) d ∧ d.Nodup ∧ lists C d := by
  induction x generalizing C with
  | S =>
    refine ⟨[],.leaf,by simp,?_⟩
    intro j
    constructor
    · intro u; cases u
    rintro ⟨s,w⟩
    have u := h.actual s j w
    cases s with
    | nil => obtain ⟨_,_,_,a⟩ := u;cases a
    | cons => cases u
  | app x y ih jh =>
    cases k : C [] with
    | some j =>
      obtain ⟨p,q⟩ := singleMark h k
      exact ⟨_,p,by simp,q⟩
    | none =>
      obtain ⟨l,a,b,d⟩ := ih (h.below false)
      obtain ⟨r,j,t,e⟩ := jh (h.below true)
      have eq : applyAt (app x y) C =
          (fun m => app (applyAt x (sub C false) m) (applyAt y (sub C true) m)) := by
        funext m
        rw [applyAt,k]
      refine ⟨l++r,?_,?_,?_⟩
      · rw [eq]
        exact .fork a j (fun z => z.elim)
      · refine List.nodup_append.mpr ⟨b,t,?_⟩
        intro i u j v g
        subst j
        obtain ⟨s,f⟩ := (d _).mp u
        obtain ⟨t,g⟩ := (e _).mp v
        have := h.unique (false::s) (true::t) _ f g
        cases this
      · intro j
        rw [List.mem_append,d,e]
        constructor
        · rintro (⟨s,w⟩|⟨s,w⟩)
          · exact ⟨false::s,w⟩
          · exact ⟨true::s,w⟩
        · rintro ⟨(_|⟨i,s⟩),w⟩
          · rw [k] at w;contradiction
          · cases i
            · exact .inl ⟨s,w⟩
            · exact .inr ⟨s,w⟩

theorem physical_union (h : Path (atInput p M z) x)
    (q : Independent x C) (m : Mask) (s : Word) (e : Label n) :
    W n (applyAt x C m) s=some e ↔ W n x s=some e ∨
      ∃ (a : Word) (i : Nat), C a=some i ∧ m i=true ∧
        W n (applyAt x C (one i)) s=some e := by
  obtain ⟨d,j,f,k⟩ := paint q
  rw [union_W h j f]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,o,w,t⟩
    obtain ⟨a,u⟩ := (k i).mp o
    exact ⟨a,i,u,w,t⟩
  · rintro ⟨a,i,o,w,t⟩
    exact ⟨i,(k i).mpr ⟨a,o⟩,w,t⟩

#print axioms Fixed50.PhysicalUnion.Independent.below
#print axioms Fixed50.PhysicalUnion.singleMark
#print axioms Fixed50.PhysicalUnion.paint
#print axioms Fixed50.PhysicalUnion.physical_union
end Fixed50.PhysicalUnion
