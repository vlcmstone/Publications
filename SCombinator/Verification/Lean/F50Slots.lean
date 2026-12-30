import F50Prepare

/- Translate an arbitrary finite list of distinct admissible addresses
   into a binary tree. The rightmost request has index zero. -/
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
open Relay.Fresh (side atSide)
variable {v : MapAt n} {u₀ : Request} {l₀ : List Word}

def Slot (v : MapAt n) : Word → Prop
  | [] => v []=none
  | i::s => (∃ c, v []=some (c,none)) ∧ Slot (fun w => v (i::w)) s

def index : List Word → Word → Option Nat
  | [],_ => none
  | a::r,s => if s=a then some r.length else index r s

theorem unused (e : s∉l₀) : index l₀ s=none := by
  induction l₀ with
  | nil => rfl
  | cons a r ih =>
    simp only [List.mem_cons,not_or] at e
    rw [index,ite_eq_right e.1,ih e.2]

theorem grow (s : Word) (k : Nat) (g : Slot v s) (h : Fit u₀ v) (off : key u₀ s=none) :
    ∃ d, Fit d v ∧ (names d).Perm (k::names u₀) ∧
      ∀ t, key d t=if t=s then some k else key u₀ t := by
  induction s generalizing u₀ v with
  | nil =>
    cases u₀ with
    | mark => simp [key] at off
    | fork a b =>
      rw [Fit] at h
      obtain ⟨⟨c,e⟩,_⟩ := h
      rw [Slot,e] at g
      contradiction
    | skip =>
      refine ⟨.mark k,g,List.Perm.refl _,?_⟩
      intro t
      cases t <;> simp [key]
  | cons i s ih =>
    rw [Slot] at g
    obtain ⟨l,r,E,K,h₀⟩ : ∃ l r, names u₀=names (.fork l r) ∧
        (∀ t, key u₀ t=key (.fork l r) t) ∧ Fit (.fork l r) v := by
      cases u₀ with
      | skip =>
        refine ⟨.skip,.skip,rfl,?_,g.1,trivial,trivial⟩
        intro t
        cases t with
        | nil => rfl
        | cons i s => cases i <;> rfl
      | mark =>
        obtain ⟨c,e⟩ := g.1
        rw [Fit,e] at h
        contradiction
      | fork l r => exact ⟨l,r,rfl,fun _ => rfl,h⟩
    rw [K] at off
    rw [Fit] at h₀
    rw [E,names]
    cases i with
    | false =>
      obtain ⟨d,a,b,c⟩ := ih g.2 h₀.2.1 off
      refine ⟨.fork d r,⟨g.1,a,h₀.2.2⟩,List.Perm.append_right _ b,?_⟩
      intro t
      rw [K t]
      cases t with
      | nil => simp [key]
      | cons j w => cases j <;> simp [key,c]
    | true =>
      obtain ⟨d,a,b,c⟩ := ih g.2 h₀.2.2 off
      refine ⟨.fork l d,⟨g.1,h₀.2.1,a⟩,(List.Perm.append_left _ b).trans List.perm_middle,?_⟩
      intro t
      rw [K t]
      cases t with
      | nil => simp [key]
      | cons j w => cases j <;> simp [key,c]

theorem compile (g : l₀.Nodup) (h : ∀ s ∈ l₀, Slot v s) :
    ∃ d, Fit d v ∧ (names d).Perm (List.range l₀.length) ∧ ∀ t, key d t=index l₀ t := by
  induction l₀ with
  | nil => exact ⟨.skip,trivial,List.Perm.refl _,fun _ => rfl⟩
  | cons s l ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp g
    obtain ⟨d,a,b,c⟩ := ih tail (fun _ e => h _ (List.mem_cons_of_mem _ e))
    obtain ⟨w,i,j,k⟩ := grow s l.length (h s List.mem_cons_self) a ((c _).trans (unused no))
    refine ⟨w,i,?_,fun t => by rw [k t,c t,index]⟩
    rw [List.length_cons,List.range_succ]
    exact (j.trans (.cons _ b)).trans (List.perm_append_singleton _ _).symm

def Eligible (v : MapAt n) (s : Word) :=
  ∃ r i c, s=r++[i] ∧ v r=some (c,none) ∧ v s=none

theorem available (h : walk p s c x=some (c',none))
    (f : walk p (s++[i]) c x=none) : Slot (direct p c x) (s++[i]) := by
  induction s generalizing c x with
  | nil => exact ⟨⟨_,h⟩,f⟩
  | cons j s ih =>
    rw [List.cons_append,Slot]
    refine ⟨⟨_,rfl⟩,?_⟩
    rw [List.cons_append,walk] at f
    rw [walk] at h
    change Slot (fun w => walk p (j::w) c x) (s++[i])
    cases e : arms (Relay.Look.scan x).2 with
    | none => rw [e] at h;contradiction
    | some z =>
      obtain ⟨a,b⟩ := z
      rw [e] at h f
      dsimp only at h f
      cases k : spot p c (bif j then b else a) with
      | none => rw [k] at h;contradiction
      | some o =>
        rw [k] at h f
        cases o with
        | inl w => cases s <;> simp [terminal] at h
        | inr d =>
          have g : (fun w => walk p (j::w) c x)=direct p d (bif j then b else a) := by
            funext w
            rw [walk,e]
            dsimp only
            rw [k]
            rfl
          rw [g]
          exact ih h f

theorem admissible (g : Eligible (direct p c x) s) : Slot (direct p c x) s := by
  obtain ⟨r,i,b,rfl,h,f⟩ := g
  exact available h f

theorem requested (s : Word) (l : List Word) :
    index l s=none ↔ s∉l := by
  induction l with
  | nil => simp [index]
  | cons a r ih =>
    by_cases h : s=a
    · simp [index,h]
    · simp [index,h,ih]

#print axioms Fixed50.FrontierProof.unused
#print axioms Fixed50.FrontierProof.grow
#print axioms Fixed50.FrontierProof.compile
#print axioms Fixed50.FrontierProof.available
#print axioms Fixed50.FrontierProof.admissible
#print axioms Fixed50.FrontierProof.requested
end Fixed50.FrontierProof
