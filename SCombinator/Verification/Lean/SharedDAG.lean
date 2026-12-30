import BeaconOnce

namespace SharedDAG
open Bare Bare.Tree Contract
inductive Node where
 | leaf
 | pair (left right : Nat)
abbrev Heap := List Node
abbrev Stack := List Nat
abbrev State := Heap × Stack
inductive Ref (h : Heap) : Nat → Tree → Prop
 | leaf {i : Nat} : h[i]? = some .leaf → Ref h i S
 | pair {i j k : Nat} {a b : Tree} : h[i]? = some (.pair j k) → j<i → k<i →
     Ref h j a → Ref h k b → Ref h i (app a b)
inductive Refs (h : Heap) : Stack → List Tree → Prop
 | nil : Refs h [] []
 | cons {i : Nat} {a : Tree} {s : Stack} {w : List Tree} :
     Ref h i a → Refs h s w → Refs h (i::s) (a::w)
def Represents (v : State) (t : Tree) := Refs v.1 v.2 (args t [])

variable {h : Heap} {s : Stack} {w : List Tree} {i j k n : Nat} {a b t : Tree}

theorem Ref.lt (g : Ref h i t) : i<h.length := by
  cases g <;> apply Nat.lt_of_not_ge <;> intro e <;>
    simp_all

theorem Ref.keep (g : Ref h i t) (v : Heap) : Ref (h++v) i t := by
  have a := g.lt
  induction g with
  | leaf e => exact .leaf (by rw [List.getElem?_append_left a,e])
  | pair e l r x y p q =>
    exact .pair (by rw [List.getElem?_append_left a,e]) l r (p x.lt) (q y.lt)
theorem Refs.keep (g : Refs h s w) (v : Heap) : Refs (h++v) s w := by
  induction g with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.keep _) ih

/-- Descending to the left never visits a child of equal or higher index. -/
def descend (h : Heap) : Nat → Nat → Stack → Option Stack
 | 0,_,_ => none
 | n+1,i,s =>
   match h[i]? with
   | some .leaf => some s
   | some (.pair j k) => descend h n j (k::s)
   | none => none

theorem walk (u : Ref h i t) (v : Refs h s w) (b : i<n) :
    ∃ r, descend h n i s = some r ∧ Refs h r (args t w) ∧ r.length ≤ s.length+i := by
  induction u generalizing n s w with
  | leaf e =>
    cases n with
    | zero => omega
    | succ => exact ⟨s,by simp [descend,e],v,by omega⟩
  | @pair i j k a c e l r x y ih _ =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨t,d,u,f⟩ := ih (.cons y v) (n:=n) (by omega)
      exact ⟨t,by simp [descend,e,d],u,by rw [List.length_cons] at f; omega⟩

def step : State → Option State
 | (h,f::g::x::s) =>
    let h' := h ++ [.pair g x]
    (descend h' h.length f (x::h.length::s)).map (fun r => (h',r))
 | _ => none

theorem one (p : Represents (h,s) a) (e : H a = some b) :
    ∃ w : State, step (h,s) = some w ∧ Represents w b ∧
      w.1.length=h.length+1 ∧ w.2.length ≤ s.length+h.length := by
  change Refs h s (args a []) at p
  unfold H at e
  generalize args a [] = l at p e
  match l with
  | [] | [_] | [_,_] => contradiction
  | f::g::x::r =>
    cases e
    cases p with | @cons i _ _ _ a p =>
     cases p with | @cons j _ _ _ b p =>
      cases p with | @cons k _ s _ c d =>
       let ext := [Node.pair j k]
       have g : Ref (h++ext) h.length (app g x) :=
         .pair (by simp [ext]) b.lt c.lt (b.keep _) (c.keep _)
       obtain ⟨z,u,p,q⟩ := walk (a.keep ext) (.cons (c.keep _) (.cons g (d.keep _))) a.lt
       refine ⟨(h++ext,z),?_,?_,by simp [ext],?_⟩
       · simp [step,ext] at u ⊢
         exact u
       · change Refs _ z (args (chain (app (app f x) (app _ x)) r) [])
         rw [argsChain,List.append_nil]; exact p
       · have := a.lt
         simp only [List.length_cons] at q ⊢; omega
theorem stopped (p : Represents (h,s) a) (e : H a = none) : step (h,s) = none := by
  change Refs h s (args a []) at p
  unfold H at e
  generalize args a [] = l at p e
  cases p with
  | nil => rfl
  | cons _ p =>
    cases p with
    | nil => rfl
    | cons _ p =>
      cases p with
      | nil => rfl
      | cons => contradiction

def run (v : State) : Nat → Option State
 | 0 => some v
 | n+1 => (run v n).bind step

theorem simulation (p : Represents (h,s) a) (e : orbit a n = some b) :
    ∃ w : State, run (h,s) n = some w ∧ Represents w b ∧
      w.1.length=h.length+n ∧ w.2.length ≤ s.length+n*(h.length+n) := by
  induction n generalizing b with
  | zero => cases e; exact ⟨_,rfl,p,rfl,by simp⟩
  | succ n ih =>
    rw [orbit] at e
    cases u : orbit a n with
    | none => rw [u] at e; contradiction
    | some c =>
      rw [u] at e
      obtain ⟨⟨g,r⟩,m,v,l,z⟩ := ih u
      obtain ⟨w,d,f,j,k⟩ := one v (show H c = some b from e)
      refine ⟨w,by rw [run,m]; exact d,f,by simp only at l; omega,?_⟩
      simp only at l z
      rw [Nat.succ_mul n]
      have := Nat.mul_le_mul_left n (show h.length+n ≤ h.length+(n+1) by omega)
      omega

theorem reverse {v : State} (p : Represents (h,s) a) (e : run (h,s) n = some v) :
    ∃ t, orbit a n = some t ∧ Represents v t := by
  induction n generalizing v with
  | zero => cases e; exact ⟨a,rfl,p⟩
  | succ n ih =>
    rw [run] at e
    cases d : run (h,s) n with
    | none => rw [d] at e; contradiction
    | some y =>
      rw [d] at e
      rcases y with ⟨g,r⟩
      obtain ⟨t,k,f⟩ := ih d
      change step (g,r) = some v at e
      rw [orbit,k]; change ∃ a, H t = some a ∧ Represents v a
      cases u : H t with
      | none => rw [stopped f u] at e; contradiction
      | some b =>
        obtain ⟨_,x,h,_⟩ := one f u
        rw [x] at e; cases e; exact ⟨b,rfl,h⟩
/-- Canonical input encoding by postorder. The graph need not be shared at entry. -/
def load : Tree → Heap → State
 | S,h => (h++[.leaf],[h.length])
 | app a b,h =>
   let left := load a h
   let right := load b left.1
   (right.1++[.pair (left.2.headD 0) (right.2.headD 0)],[right.1.length])

theorem loaded (a : Tree) (h : Heap) :
    ∃ v i, load a h = (h++v,[i]) ∧ Ref (h++v) i a ∧ v.length = SizeH.nodes a := by
  induction a generalizing h with
  | S => exact ⟨[.leaf],h.length,rfl,.leaf (by simp),rfl⟩
  | app a b ih kh =>
    obtain ⟨u,i,l,p,x⟩ := ih h
    obtain ⟨v,j,r,q,y⟩ := kh (h++u)
    refine ⟨(u++v)++[.pair i j],((h++u)++v).length,?_,?_,?_⟩
    · simp [load,l,r]
    · rw [← List.append_assoc,← List.append_assoc]
      have g := p.keep v
      exact .pair (by simp) g.lt q.lt (g.keep _) (q.keep _)
    · simp [SizeH.nodes,x,y,Nat.add_assoc]

def start (a : Tree) : Option State :=
  let v := load a []
  (descend v.1 v.1.length (v.2.headD 0) []).map fun s => (v.1,s)
theorem init (a : Tree) :
    ∃ v, start a = some v ∧ Represents v a ∧ v.1.length = SizeH.nodes a ∧
      v.2.length ≤ SizeH.nodes a := by
  obtain ⟨v,i,u,p,z⟩ := loaded a []
  simp only [List.nil_append] at u p
  obtain ⟨r,d,h,q⟩ := walk p .nil p.lt
  refine ⟨(v,r),?_,h,z,?_⟩
  · simp [start,u,d]
  · change r.length ≤ SizeH.nodes a
    have := p.lt; simp only [List.length_nil] at q; omega
#print axioms init
#print axioms one
#print axioms stopped
#print axioms simulation
#print axioms reverse
end SharedDAG
