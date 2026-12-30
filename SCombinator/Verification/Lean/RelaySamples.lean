import RelayIsolated

/- Realize arbitrary increasing chains on one infinite sequence of
   genuine individual contractions. Samples may repeat their masks. -/
namespace Relay.Report
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}
open Ladder (Add Series)
open Canopy (Shape Extends)
open Forest (has)
variable {l q : Shape}

def root : Shape := .fork .leaf .leaf
theorem solo (h : Room v p M w root x) : Sequence n (seed v p M w) x := by
  apply limited (s:=[]) (.nil _) h.path
  intro t j
  have no : has root t=false := by
    cases t with
    | nil => contradiction
    | cons i t => cases i <;> rfl
  have r : observe n x t=none := by rw [h.exactAt,no];rfl
  rw [r]
  cases f : observe n (seed v p M w) t with
  | none => rfl
  | some e =>
    have u := (sound (v:=v) (p:=p) (M:=M) (w:=w) (.nil _) f).2 x h.path
    rw [r] at u;contradiction

theorem positive (g : Sequence n x y) (h : Room v p M w q y) :
    ∃ d : Nat, 0<d ∧ ∃ f : Nat → Tree,
      f 0=x ∧ (∀ j, j<d → Small n (f j) (f (j+1))) ∧ Room v p M w q (f d) := by
  have start : ∃ t z, Small n x t ∧ Sequence n t z ∧ Room v p M w q z := by
    cases g with
    | nil =>
      obtain ⟨_,e,w⟩ := h.delay
      exact ⟨_,_,⟨e,[],fun _ _ => by rw [h.exactAt,w.exactAt]⟩,.nil _,w⟩
    | more f t => exact ⟨_,_,f,t,h⟩
  obtain ⟨a,b,e,t,k⟩ := start
  obtain ⟨d,f,j,v,q⟩ := t.enumerate
  subst b
  refine ⟨d+1,Nat.succ_pos _,(fun t => match t with | 0 => x | i+1 => f i),rfl,?_,k⟩
  intro i p
  cases i with
  | zero => change Small n x (f 0);rw [j];exact e
  | succ i => exact v i (Nat.lt_of_succ_lt_succ p)

def Stage (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits)
    (Q : Nat → Mask) : Nat → Tree → Prop
  | 0,x => x=seed v p M w
  | i+1,x => ∃ a, has a=Q i ∧ Room v p M w a x

theorem next (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits)
    (Q : Nat → Mask) (g : ∀ i, Request (Q i)) (inc : ∀ i, Includes (Q i) (Q (i+1))) :
    Views.Extend (Small n) (Stage v p M w Q) := by
  intro i t h
  obtain ⟨l,r,a⟩ := Forest.shapes (g i)
  have f : ∃ z, Sequence n t z ∧ Room v p M w (.fork l r) z := by
    cases i with
    | zero =>
      change t=seed v p M w at h
      subst t
      obtain ⟨_,u⟩ := room v p M w .leaf .leaf
      have j : Extends root (.fork l r) := .fork (.leaf _) (.leaf _)
      obtain ⟨_,s,k⟩ := series u (Ladder.interpolate j)
      exact ⟨_,(solo u).trans s,k⟩
    | succ i =>
      obtain ⟨q,b,u⟩ := h
      have j : Extends q (.fork l r) := Forest.inclusion (by rw [a,b];exact inc i)
      exact series u (Ladder.interpolate j)
  obtain ⟨z,m,u⟩ := f
  obtain ⟨d,q,f,b,c,r⟩ := positive m u
  exact ⟨d,q,f,b,c,_,a,r⟩

theorem samples (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits)
    (Q : Nat → Mask) (g : ∀ i, Request (Q i)) (inc : ∀ i, Includes (Q i) (Q (i+1))) :
    ∃ (f : Nat → Tree) (t : Nat → Nat), f 0=seed v p M w ∧
      (∀ j, Small n (f j) (f (j+1))) ∧ StrictMono t ∧
      ∀ i s, observe n (f (t i)) s=(bif Q i s then Forest.source M s (Contract.input p w) else none) := by
  obtain ⟨f,t,b,k,h,a⟩ := Views.chain (s:=seed v p M w) rfl (next v p M w Q g inc)
  refine ⟨f,t,b,k,h,?_⟩
  intro i s
  obtain ⟨q,e,d⟩ := a i
  rw [← e,d.exactAt]

#print axioms Relay.Report.solo
#print axioms Relay.Report.positive
#print axioms Relay.Report.next
#print axioms Relay.Report.samples
end Relay.Report
