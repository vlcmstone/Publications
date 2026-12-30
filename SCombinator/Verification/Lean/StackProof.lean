import Std
namespace StackProof
variable {Q A : Type}
abbrev Rule (Q A : Type) := Q → A → Option (Q × List A)
abbrev Table (Q A : Type) := Q → A → Option (Option Q)
variable (δ : Rule Q A)
-- none denotes a hit, some p a return at the bottom in state p.
inductive Run : Q → List A → Option Q → Prop where
 | done (q) : Run q [] (some q)
 | hit {q a w} : δ q a = none → Run q (a::w) none
 | step {q a w p v z} : δ q a = some (p,v) → Run p (v++w) z → Run q (a::w) z
variable {δ} {q p : Q} {a : A} {w v : List A} {o z : Option Q}
def After (δ : Rule Q A) (w : List A) (z : Option Q) (o : Option Q) : Prop := match o with
    | none => z = none
    | some p => Run δ p w z
theorem tail (h : Run δ q v o) (k : After δ w z o) : Run δ q (v++w) z := by
  induction h with
  | done => exact k
  | hit e => change z=none at k; subst z; exact .hit e
  | step e _ ih => exact .step e (by simpa only [List.append_eq,List.append_assoc] using ih k)
def join (x : Option (Option Q)) (k : Q → Option (Option Q)) :=
  match x with
  | none => none
  | some none => some none
  | some (some p) => k p
def scan (t : Table Q A) : Q → List A → Option (Option Q)
  | q,[] => some (some q)
  | q,a::w => join (t q a) (fun p => scan t p w)
theorem cat (t : Table Q A) (q : Q) (v w : List A) :
    scan t q (v++w) = join (scan t q v) (fun p => scan t p w) := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih =>
    simp only [List.cons_append,scan]
    match t q a with
    | none | some none => rfl
    | some (some p) => exact ih p
def tick (δ : Rule Q A) (t : Table Q A) : Table Q A := fun q a =>
  match δ q a with
  | none => some none
  | some (p,v) => scan t p v
def tab (δ : Rule Q A) : Nat → Table Q A
 | 0 => fun _ _ => none
 | n+1 => tick δ (tab δ n)
def Sound (δ : Rule Q A) (t : Table Q A) := ∀ q a z, t q a = some z → Run δ q [a] z
theorem sound {t : Table Q A} (h : Sound δ t) (e : scan t q w = some z) : Run δ q w z := by
  induction w generalizing q with
  | nil => simp [scan] at e; subst z; exact .done _
  | cons a w ih =>
    rw [scan] at e
    cases f : t q a with
    | none => simp [f,join] at e
    | some o =>
      apply tail (w:=w) (h q a o f)
      cases o with
      | none => simpa [After,f,join] using e.symm
      | some p => exact ih (q:=p) (by simpa [f,join] using e)
theorem valid (δ : Rule Q A) (n : Nat) : Sound δ (tab δ n) := by
  induction n with
  | zero => intro q a z h; contradiction
  | succ n ih =>
    intro q a z e
    cases h : δ q a with
    | none =>
      simp [tab,tick,h] at e
      subst z; exact .hit h
    | some y =>
      obtain ⟨p,v⟩ := y
      apply Run.step h
      rw [List.append_nil]
      exact sound ih (by simpa only [tab,tick,h] using e)
def Extends (t u : Table Q A) := ∀ q a z, t q a = some z → u q a = some z
theorem more {t u : Table Q A} (h : Extends t u) (e : scan t q w = some z) :
    scan u q w = some z := by
  induction w generalizing q with
  | nil => exact e
  | cons a w ih =>
    rw [scan] at e ⊢
    cases f : t q a with
    | none => simp [f,join] at e
    | some o =>
      rw [h _ _ _ f]
      rw [f] at e
      cases o with
      | none => exact e
      | some p => exact ih (q:=p) e
theorem grows (δ : Rule Q A) (n : Nat) : Extends (tab δ n) (tab δ (n+1)) := by
  induction n with
  | zero => intro q a z h; contradiction
  | succ n ih =>
    intro q a z e
    change tick δ (tab δ n) q a = some z at e
    change tick δ (tab δ (n+1)) q a = some z
    unfold tick at e ⊢
    cases f : δ q a with
    | none => rw [f] at e; exact e
    | some y =>
      obtain ⟨p,v⟩ := y
      rw [f] at e
      exact more (q:=p) (w:=v) ih e
def missing (δ : Rule Q A) (keys : List (Q × A)) (n : Nat) :=
  keys.filter (fun x => (tab δ n x.1 x.2).isNone)
theorem shrink (δ : Rule Q A) (keys : List (Q × A)) (n : Nat) :
    (missing δ keys (n+1)).Sublist (missing δ keys n) := by
  induction keys with
  | nil => exact .slnil
  | cons x xs ih =>
    unfold missing at *
    rw [List.filter_cons,List.filter_cons]
    cases h : tab δ n x.1 x.2 with
    | none =>
      simp only [Option.isNone_none,↓reduceIte]
      split
      · exact .cons_cons _ ih
      · exact .cons _ ih
    | some z =>
      rw [grows δ n _ _ _ h]
      exact ih
variable {keys : List (Q × A)}
def Covers (keys : List (Q × A)) := ∀ q a, (q,a) ∈ keys
theorem stable (δ : Rule Q A) (all : Covers keys) (n : Nat) (k : Nat)
    (bound : (missing δ keys n).length ≤ k) :
    tab δ (n+k) = tab δ (n+k+1) := by
  have stay (e : missing δ keys (n+1) = missing δ keys n) :
      tab δ (n+k) = tab δ (n+k+1) := by
    have same : tab δ n = tab δ (n+1) := by
      funext q a
      cases h : tab δ n q a with
      | some z => exact (grows δ n _ _ _ h).symm
      | none =>
        have m : (q,a) ∈ missing δ keys (n+1) := by rw [e]; exact List.mem_filter.mpr ⟨all q a,by simp [h]⟩
        have r := (List.mem_filter.mp m).2
        exact (show tab δ (n+1) q a = none by simpa using r).symm
    clear bound
    induction k with
    | zero => exact same
    | succ k ih => exact congrArg (tick δ) ih
  have s := shrink δ keys n
  by_cases e : (missing δ keys (n+1)).length = (missing δ keys n).length
  · exact stay (s.eq_of_length e)
  have f := s.length_le
  cases k with
  | zero => omega
  | succ k =>
    rw [show n+(k+1)=n+1+k by omega]
    exact stable δ all (n+1) k (by omega)
termination_by k
theorem complete {t : Table Q A} (h : t = tick δ t) (r : Run δ q w z) :
    scan t q w = some z := by
  induction r with
  | done => rfl
  | @hit q a w e =>
    have k : t q a = some none := by rw [h]; simp [tick,e]
    rw [scan,k]; rfl
  | @step q a w p v z e _ ih =>
    have k : t q a = scan t p v := by
      have l := congrFun (congrFun h q) a
      simpa [tick,e] using l
    rw [scan,k,← cat]; exact ih
theorem decideRun (δ : Rule Q A) (all : Covers keys) (q : Q) (w : List A) (z : Option Q) :
    scan (tab δ keys.length) q w = some z ↔ Run δ q w z := by
  have h := stable δ all 0 keys.length (List.length_filter_le _ _)
  rw [Nat.zero_add] at h
  exact ⟨sound (valid δ _),complete h⟩
#print axioms decideRun
end StackProof
