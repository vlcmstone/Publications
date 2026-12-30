import Multi
import Recover
namespace Reflection
open Head45 Head45.Term Return47 Multi
abbrev W := List Term
variable {a b c d : Term} {l r pre : W}
inductive Pair : W → W → Prop
| nil : Pair [] []
| cons {a b : Term} {l r : W} : Par a b → Pair l r → Pair (a::l) (b::r)
theorem pairPlug (p : Par a b) (h : Pair l r) : Par (plug a l) (plug b r) := by
  induction h generalizing a b with
  | nil => exact p
  | cons f _ ih => exact ih (.app p f)
theorem compose (p : Steps a b) (q : Steps b c) : Steps a c := by
  induction p with
  | refl => exact q
  | step f g x t _ ih => exact .step f g x t (ih q)
theorem sp (a : Term) (l : W) : spine (plug a l) [] = spine a l := by
  suffices ∀ t, spine (plug a l) t = spine a (l++t) by simpa using this []
  induction l generalizing a with
  | nil => exact fun _ => rfl
  | cons b l ih => exact fun t => ih (a ⬝ b) t
theorem peel (p : Par a b) (q : Pair l r) (e : plug b r = plug S pre) :
    ∃ t, Steps (plug a l) (plug S t) ∧ Pair t pre := by
  induction p generalizing l r with
  | leaf =>
    have h := congrArg (fun z => spine z []) e
    simp only [sp,spine,Prod.mk.injEq] at h
    exact ⟨l,.refl _,h.2 ▸ q⟩
  | atm i =>
    have h := congrArg (fun z => spine z []) e
    simp [sp,spine] at h
  | app _ g ih _ => exact ih (.cons g q) e
  | @fire f g x f' g' x' _ j k ih _ _ =>
    obtain ⟨t,h,v⟩ := ih (.cons k (.cons (.app j k) q)) e
    exact ⟨t,.step f g x l h,v⟩
theorem expose (p : Par a (plug S pre)) : ∃ t, Steps a (plug S t) ∧ Pair t pre :=
  peel p .nil rfl
def Origin (z : Term) := ∀ {x}, Par x z → x = z
def Fixed (pre : W) := ∀ z ∈ pre, Origin z
def Hit (R : Term → Term → Prop) (pre : W) (x : Term) :=
  ∃ tail, R x (plug S (pre ++ tail))
theorem pin (h : Fixed pre) (p : Pair l (pre ++ r)) : ∃ t, l = pre ++ t := by
  induction pre generalizing l with
  | nil => exact ⟨_,rfl⟩
  | cons a rest ih =>
    cases p with
    | cons f q =>
      obtain ⟨t,e⟩ := ih (fun z k => h z (List.mem_cons_of_mem _ k)) q
      rw [h a (by simp) f,e]
      exact ⟨t,rfl⟩
theorem backward (h : Fixed pre) (p : Steps b (plug S (pre ++ r))) (f : Par a b) :
    Hit Steps pre a := by
  generalize eq : plug S (pre ++ r) = z at p
  induction p generalizing a with
  | refl =>
    rw [← eq] at f
    obtain ⟨t,k,m⟩ := expose f
    obtain ⟨u,rfl⟩ := pin h m
    exact ⟨u,k⟩
  | step x y z l _ ih =>
    obtain ⟨t,k,m⟩ := expose (pre:=x::y::z::l) f
    cases m with
    | cons fx m =>
      cases m with
      | cons fy m =>
        cases m with
        | cons fz v =>
          obtain ⟨w,q⟩ := ih (pairPlug (.app (.app fx fz) (.app fy fz)) v) eq
          exact ⟨w,compose k (.step _ _ _ _ q)⟩
theorem reflectHit (h : Fixed pre) : Hit Reach pre a ↔ Hit Steps pre a := by
  constructor
  · rintro ⟨r,p⟩
    suffices ∀ {x y}, Reach x y → Hit Steps pre y → Hit Steps pre x from
      this p ⟨r,.refl _⟩
    intro x y g
    induction g with
    | refl => exact id
    | step f _ ih =>
      intro e
      obtain ⟨t,k⟩ := ih e
      exact backward h k f
  · rintro ⟨t,k⟩
    exact ⟨t,liftHead k⟩
def F := S ⬝ S ⬝ S
def A := S ⬝ F ⬝ F ⬝ F
inductive Good : Term → Prop
| base : Good F
| pair {a b : Term} : Good a → Good b → Good (S ⬝ a ⬝ b)
| more {a b : Term} : Good a → Good b → Good (a ⬝ b)
inductive Mid : Term → Prop
| full {a : Term} : Good a → Mid a
| part {a : Term} : Good a → Mid (S ⬝ a)
inductive Safe : W → Prop
| main {x y z : Term} {t : W} : Good x → Mid y → Good z → Safe (x::y::z::t)
| aux {x y : Term} {t : W} : Good x → Good y → Safe (S::S::x::y::t)
theorem safePush (h : Good a) (f : Good b) (g : Good c) (l : W) :
    ∃ r, spine a (b::c::l) = (S,r) ∧ Safe r := by
  induction h generalizing b c l with
  | base => exact ⟨_,rfl,.aux f g⟩
  | pair h i => exact ⟨_,rfl,.main h (.full i) f⟩
  | more _ j ih _ => exact ih j f (c::l)
theorem trap (h : Safe (a::b::c::l)) :
    ∃ r, spine a (c::(b ⬝ c)::l) = (S,r) ∧ Safe r := by
  cases h with
  | main i j k =>
    apply safePush i k
    cases j with
    | full f => exact .more f k
    | part f => exact .pair f k
  | aux i j => exact ⟨_,rfl,.main i (.part i) j⟩
def mark : Nat → Term
| 0 => S
| 1 => S ⬝ S
| _ => S ⬝ (S ⬝ S)
def target (i : Nat) := [A,mark i]
def flag (i : Nat) := S ⬝ A ⬝ mark i
theorem notSingle (h : Good a) : a ≠ S ∧ ∀ x, a ≠ S ⬝ x := by
  induction h with
  | base => exact ⟨(by intro e;cases e),fun _ e => by cases e⟩
  | pair => exact ⟨(by intro e;cases e),fun _ e => by cases e⟩
  | more _ _ ih _ =>
    exact ⟨(by intro e;cases e),fun _ e => ih.1 (Term.ap.inj e).1⟩
theorem notMark (i : Nat) : ¬ Mid (mark i) := by
  intro h
  match i with
  | 0 => cases h with | full f => exact (notSingle f).1 rfl
  | 1 =>
    cases h with
    | full f => exact (notSingle f).2 _ rfl
    | part f => exact (notSingle f).1 rfl
  | _+2 =>
    cases h with
    | full f => exact (notSingle f).2 _ rfl
    | part f => exact (notSingle f).2 _ rfl
theorem avoid {z : Term} {i : Nat} (h : Steps z (plug S (target i ++ l))) :
    ¬ ∃ t, spine z [] = (S,t) ∧ Safe t := by
  generalize e : plug S (target i ++ l) = u at h
  induction h with
  | refl =>
    rw [← e,sp]; rintro ⟨t,k,m⟩
    change (S,A::mark i::l) = (S,t) at k
    cases k
    cases m with
    | main _ j _ => exact notMark i j
  | step a b c r _ ih =>
    rintro ⟨t,k,m⟩
    rw [sp] at k
    change (S,a::b::c::r) = (S,t) at k
    cases k
    apply ih e
    rw [sp]
    exact trap m
theorem noLater (i j : Nat) (x : Term) (xs : W) :
    ¬ Hit Steps (target j) (plug (A ⬝ x ⬝ (mark i ⬝ x)) xs) := by
  rintro ⟨l,h⟩
  exact avoid h ⟨_,sp _ _,.main .base (.full .base) .base⟩
theorem rigid (i : Nat) : Fixed (target i) := by
  intro z h
  simp only [target,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro x e
    unfold A F at e
    repeat first | cases ‹Par _ _›
    rfl
  · intro x e
    match i with
    | 0 => cases e; rfl
    | 1 => cases e with | app f g => cases f; cases g; rfl
    | _+2 =>
      simp only [mark] at e
      repeat first | cases ‹Par _ _›
      rfl
theorem comparable (h : Steps a b) (k : Steps a c) : Steps b c ∨ Steps c b := by
  induction h with
  | refl => exact .inl k
  | step f g x t _ ih =>
    generalize e : plug (S ⬝ f ⬝ g ⬝ x) t = v at k
    cases k with
    | refl => rw [← e]; exact .inr (.step _ _ _ _ (by assumption))
    | step f' g' x' t' m =>
      have q := congrArg (fun z => spine z []) e
      simp only [sp,spine,Prod.mk.injEq,List.cons.injEq] at q
      rcases q with ⟨_,rfl,rfl,rfl,rfl⟩
      exact ih m
theorem once {i j : Nat} (h : Steps (plug S (target i ++ l)) (plug S (target j ++ r))) :
    mark i = mark j := by
  generalize e : plug S (target i ++ l) = v at h
  generalize u : plug S (target j ++ r) = z at h
  cases h with
  | refl =>
    have q := congrArg (fun z => spine z []) (e.trans u.symm)
    simp only [sp,spine,target,List.cons_append,List.nil_append,Prod.mk.injEq,List.cons.injEq] at q
    exact q.2.2.1
  | step f g x t m =>
    have q := congrArg (fun z => spine z []) e
    simp only [sp,spine,target,List.cons_append,List.nil_append,Prod.mk.injEq,List.cons.injEq] at q
    rcases q with ⟨_,rfl,rfl,rfl⟩
    subst z
    exact False.elim (noLater i j x t ⟨r,m⟩)
theorem unique {i j : Nat} (h : Hit Reach (target i) a) (k : Hit Reach (target j) a) :
    mark i = mark j := by
  obtain ⟨_,v⟩ := (reflectHit (rigid i)).mp h
  obtain ⟨_,u⟩ := (reflectHit (rigid j)).mp k
  rcases comparable v u with m|m
  · exact once m
  · exact (once m).symm
open Registers
def seed (w : List Edit) := both w (flag 0) (flag 1) (flag 2)
def answer (m n : Nat) := if n = 0 then 0 else if m = 0 then 1 else 2
theorem correct {w : List Edit} {m n : Nat} (h : Run w m n) (l : W) :
    Hit Steps (target (answer m n)) (plug (seed w) l) := by
  obtain ⟨v,⟨k,j⟩,_⟩ := joint h (flag 0) (flag 1) (flag 2)
  obtain ⟨tail,e⟩ := j l
  have b := sound e
  rw [treeSp,treeSp] at b
  refine ⟨v::tail,?_⟩
  unfold answer
  split <;> simp_all only [↓reduceIte]
  · exact b
  · split <;> simp_all only [↓reduceIte] <;> exact b
theorem classify {w : List Edit} {m n : Nat} (h : Run w m n) (l : W) (i : Nat) :
    Hit Reach (target i) (plug (seed w) l) ↔ mark i = mark (answer m n) := by
  have a := (reflectHit (rigid _)).mpr (correct h l)
  constructor
  · exact fun b => unique b a
  · intro e; unfold target at *; rw [e]; exact a
#print axioms reflectHit
#print axioms classify
open Routes60
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
theorem pureSeed (w : List Edit) : Indexed.pure (seed w) = true := by
  let base0 := cells (Indexed.os 9) (base (flag 0) (flag 1))
  have aux (u : List Edit) : Indexed.pure (cells (u.flatMap code ++ Indexed.os 9)
      (base (flag 0) (flag 1))) = true := by
    induction u with
    | nil => decide
    | cons e u ih =>
      have k (l : W) : Indexed.pure (cells (l ++ (u.flatMap code ++ Indexed.os 9))
          (base (flag 0) (flag 1))) = Indexed.pure (cells l S) := by
        induction l with
        | nil => exact ih
        | cons a l i => simp only [List.cons_append,cells,cell,t,Indexed.pure,i]
      rw [List.flatMap_cons,List.append_assoc,k]
      cases e <;> decide
  simp only [seed,both,readY,Callback.checkpoint,store,K,s,data,cells,cell,t,tape,Indexed.pure,aux,Bool.and_true]
  decide
theorem missed (i j : Nat) (x : Term) (xs : W) :
    ∃ z, Reach (plug (flag i) (x::xs)) z ∧ ¬ Hit Reach (target j) z :=
  ⟨_,liftHead (.step A (mark i) x xs (.refl _)),
    fun h => noLater i j x xs ((reflectHit (rigid j)).mp h)⟩
#print axioms pureSeed
#print axioms missed
end Reflection
