import Nested47
namespace Return47.Legacy
open Head45 Head45.Term
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
def base (a b x : Term) := cell j (cell o (plain b (cell o (plain (cell pop a) x))))
def list (a b x : Term) : Nat → Term
  | 0 => base a b x
  | n+1 => cell o (list a b x n)
def wrap (a b : Term) := [T,t (S ⬝ cell pop a)] ++ row o ++ [T,t (S ⬝ b)] ++ row o ++ row j
def launch (c a b : Term) (m : Nat) := cell (install (init c m) (wrap a b)) b
def src (c a b x : Term) (m : Nat) := plain c (list a b x m)
def backs (a b x v : Term) := lastArg 253 (base a b x ⬝ s v)
theorem backsEq (a b x v : Term) : Go (base a b x ⬝ s v) (a) (t (backs a b x v)) := ⟨253,fun _xs => ⟨_,rfl⟩⟩
theorem backsVia (a b x v : Term) : Via (backs a b x v) (x) := by
  exact ⟨fun v => ⟨27,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨25,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨23,fun _xs => ⟨_,rfl⟩⟩⟩
def backt (a b x v : Term) := lastArg 251 (base a b x ⬝ t v)
theorem backtEq (a b x v : Term) : Go (base a b x ⬝ t v) (a) (t (backt a b x v)) := ⟨251,fun _xs => ⟨_,rfl⟩⟩
theorem backtVia (a b x v : Term) : Via (backt a b x v) (x) := by
  exact ⟨fun v => ⟨27,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨25,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨23,fun _xs => ⟨_,rfl⟩⟩⟩
def escd (a b x y : Term) := lastArg 182 (cell j x ⬝ d (req a b y))
theorem escdEq (a b x y : Term) : Go (cell j x ⬝ d (req a b y)) (b) (t (escd a b x y)) := ⟨182,fun _xs => ⟨_,rfl⟩⟩
def esce (a b x y : Term) := lastArg 181 (cell j x ⬝ e (req a b y))
theorem esceEq (a b x y : Term) : Go (cell j x ⬝ e (req a b y)) (b) (t (esce a b x y)) := ⟨181,fun _xs => ⟨_,rfl⟩⟩
inductive Live (p x : Term) : Nat → Term → Prop where
  | nil {y f} : Via y (cell j f) → (∀ v, Out (y ⬝ s v) p x) → Live p x 0 y
  | cons {y z n} : Via y (cell o z) → Live p x n z → Sweep z p x → Live p x (n+1) y

variable {p b x y z : Term} {n : Nat}
theorem trans (r : Via z y) (l : Live p x n y) : Live p x n z := by
  cases l with
  | nil f h => exact .nil (r.chain f) (fun v => beforeOut (r.rs v) (h _))
  | cons f h k => exact .cons (r.chain f) h k
theorem flush (l : Live p x n y) (v : Term) : Out (y ⬝ s v) p x := by
  cases l with
  | nil _ h => exact h _
  | @cons _ z _ f _ k => exact beforeOut ((f.rs v).thenGo (osEq z v)) (k _)
theorem raw (p b x : Term) (n : Nat) :
    Live p x n (list p b x n) ∧ Sweep (list p b x n) p x := by
  induction n with
  | zero =>
    exact ⟨.nil (ident _) (fun v => ⟨_,backsEq p b x v,backsVia p b x v⟩),
      fun v => ⟨_,backtEq p b x v,backtVia p b x v⟩⟩
  | succ n ih =>
    exact ⟨.cons (ident _) ih.1 ih.2,fun v => beforeOut (otEq _ v) (ih.2 _)⟩
theorem boot (c a b y : Term) (m : Nat) :
    Go (launch c a b m ⬝ t y) c (t (src c a b (view b (t y)) m)) := by
  let x := view b (t y)
  have f : Go (launch c a b m ⬝ t y) (init c m) (base a b x) :=
    ⟨29,fun _xs => ⟨_,rfl⟩⟩
  have g : ∀ i k, Go (init c i ⬝ list a b x k) c (t (src c a b x (k+i))) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨14,fun _xs => ⟨_,rfl⟩⟩
    | succ i ih =>
      intro k
      have l : Go (init c (i+1) ⬝ list a b x k) (init c i) (list a b x (k+1)) :=
        ⟨6,fun _xs => ⟨_,rfl⟩⟩
      rw [show k+(i+1) = k+1+i by omega]
      exact l.thenGo (ih _)
  have i := g m 0
  rw [Nat.zero_add] at i
  exact f.thenGo i

inductive Op where | up | down | look
open Op
def ok : List Op → Nat → Bool
  | [],_ => true
  | up::r,n => ok r (n+1)
  | down::_,0 | look::_,0 => false
  | down::r,n+1 => ok r n
  | look::r,n+1 => ok r (n+1)
def program (b : Term) : List Op → Term
  | [] => stop b
  | up::r => inc (program b r) b
  | down::r => dec (program b r) b
  | look::r => test (program b r) b
def Spec (u p b x : Term) (q : Bool) :=
  if q then Out u p x else ∃ v, Go u b (t v)
theorem prep {u a v : Term} {q : Bool} (k : Go u a v) (l : Spec (a ⬝ v) p b x q) :
    Spec u p b x q := by
  cases q
  · obtain ⟨z,f⟩ := (show ∃ z, Go (a ⬝ v) b (t z) from l)
    exact ⟨z,k.thenGo f⟩
  · exact beforeOut k l
theorem body (ops : List Op) (b : Term) (h : Live p x n y) :
    Spec (program b ops ⬝ t y) p b x (ok ops n) := by
  induction ops generalizing n y with
  | nil => exact beforeOut (afterStopEq b y) (flush h _)
  | cons op r ih =>
    let a := program b r
    cases op with
    | up =>
      have v := viewVia b y
      have h' : Live p x (n+1) (added a b y) := .cons (addedVia a b y)
        (trans ((kVia _).chain v) h)
        (fun j1 => beforeOut ((afterKEq _ j1).thenGo (v.rs _)) (flush h _))
      exact prep (addedEq a b y) (ih h')
    | down =>
      cases h with
      | @nil _ f l _ =>
        exact ⟨_,((decCut a b y).thenGo (l.rd _)).thenGo (escdEq a b f y)⟩
      | @cons _ u _ l tail _ =>
        exact prep (((decCut a b y).thenGo (l.rd _)).thenGo (decYesEq a b y u))
          (ih (trans (decYesVia a b y u) tail))
    | look =>
      cases h with
      | @nil _ f l _ =>
        exact ⟨_,((testCut a b y).thenGo (l.re _)).thenGo (esceEq a b f y)⟩
      | @cons _ u _ l tail sw =>
        exact prep (((testCut a b y).thenGo (l.re _)).thenGo (testYesEq a b y u))
          (ih (.cons ((testYesVia a b y u).chain l) tail sw))

theorem restore (ops : List Op) (p b y : Term) (m : Nat) :
    Spec (launch (program b ops) p b m ⬝ t y) p b y (ok ops m) := by
  let a := program b ops
  have h := body ops b (trans (plainVia a _) (raw p b (view b (t y)) m).1)
  have g := prep (boot a p b y m) h
  unfold Spec at *
  split at g <;> rename_i eq
  · rw [ite_eq_left eq]
    obtain ⟨z,k,l⟩ := g
    exact ⟨z,k,l.chain (viewVia b y)⟩
  · rw [ite_eq_right eq]; exact g
#print axioms restore
end Return47.Legacy
