import VaultRow
namespace Vault
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

open Lock (Notes)
open LogProof (Trace Dup noDup)
variable {E : Env} {x y z p q : Term} {l : Wd} {n i d : Nat} {s t₁ u : Tree} {w w' : List Bool}

open Stride
variable {vs ws : List (Update d)} {c : Store d} {r : Table d}
abbrev Labels (d : Nat) := Fin d → Option Bool
variable (lab : Labels d)
def assign : Table d → Env
 | [] => fun _ => (.S,false)
 | (k,ws)::r => fun i =>
    if i = r.length then (Bare.strip (ink ws),(lab k).getD false) else assign r i
def Agrees (lab : Labels d) (E : Env) (r : Table d) :=
 ∀ i, i < r.length → E i = assign lab r i
theorem smaller {k : Fin d} (a : Agrees lab E ((k,ws)::r)) : Agrees lab E r := by
 intro j h
 rw [a j (by simp; omega)]
 simp [assign,Nat.ne_of_lt h]
theorem topFit {k : Fin d} (a : Agrees lab E ((k,ws)::r)) : Fits E r.length ws (lab k) := by
 intro bit b
 simp [a r.length (by simp),assign,b]
def code : Table d → Term
 | [] => atom 0
 | (k,ws)::r => codedLine r.length (lab k) k ws (code r)
def pulse (c : Store d) : Table d → List Bool
 | [] => []
 | (k,_)::r => if c k=0 then (lab k).toList else pulse c r
def boot (r : Table d) (vs : List (Update d)) :=
 Routes60.seed (code lab r) (cap (code lab r) S) [] (mem vs)
def compiled (r : Table d) (vs : List (Update d)) := put (assign lab r) (boot lab r vs)

theorem well (r : Table d) : Well (assign lab r) := by
 induction r with
 | nil => exact fun _ => Lock.init
 | cons a r ih =>
   obtain ⟨k,w⟩ := a
   intro i; simp only [assign]; split
   · have h : Well (fun _ => (.S,false)) := fun _ => Lock.init
     rw [← ground (fun _ => (.S,false)) (ink w) (inkGround _)]
     exact fit h (inkOK _)
   · exact ih i
theorem codeOK (r : Table d) : Ok (code lab r) := by
 induction r with
 | nil => exact .hole _
 | cons a r ih =>
   obtain ⟨k,w⟩ := a
   have q : Ok (query k) := opOK B (by simp [pad])
   have b : Ok (token r.length w (lab k)) := by
     cases lab k with
     | none => exact inkOK _
     | some => exact .hole _
   have f : Ok (install (query k) (rows (token r.length w (lab k)))) := inst q (by
     rw [rows]
     exact cons.mpr ⟨.one,cons.mpr ⟨.leaf,cons.mpr
       ⟨pair (single .one) (single (single b)) (by intro _; exact unaryFree _),Vault.nil⟩⟩⟩)
   exact .app (pair .leaf (single (single f)) (by intro _ E i; simp [put,Lock.core])) (pair .leaf ih (by intro _ E i; simp [put,Lock.core])) (by simp [t])
theorem bootOK (r : Table d) (vs : List (Update d)) : Ok (boot lab r vs) := by
 have b := codeOK lab r
 have f : Ok (Head45.d S) := single (.two (single .one) (unaryFree _))
 have a : Ok (cap (code lab r) S) := pair (.two (single .one) (unaryFree _))
   (single (.app (single (pair .leaf b (by intro _ E i; simp [put,Lock.core]))) f (by simp [Head45.d]))) (by simp)
 have e : Ok (cells (mem vs) (cap (code lab r) S)) := cellsOK a (cat.mpr ⟨streamOK' _ _,O _⟩)
 exact .app oo (.app (pair .leaf (single b) (by simp)) (pair .leaf e (by intro _ E i; simp [put,Lock.core])) (by simp [t])) (by simp [plain,t])

theorem selectRow (a : Agrees lab E r) (h : Saved p vs x) (g : Models c vs)
 (e : choose c r = some ws) :
 ∃ z n, 14 ≤ n ∧ Pass E n (code lab r ⬝ t x) (p ⬝ t z) (pulse lab c r) ∧ Saved p (ws++vs) z := by
 induction r with
 | nil => cases e
 | cons b r ih =>
   obtain ⟨k,w⟩ := b
   obtain ⟨y,n,f,b,l,j⟩ := rowPass (q:=code lab r) k w _ (topFit lab a) h g
   by_cases hk : c k = 0
   · simp [choose,hk] at e
     subst ws
     simp only [ite_eq_left hk] at b l
     rw [pulse,ite_eq_left hk]
     exact ⟨y,n,f,b,l⟩
   · simp only [choose,ite_eq_right hk] at e b
     have eq := j hk
     subst y
     obtain ⟨z,m,_,s1,l1⟩ := ih (smaller lab a) e
     rw [pulse,ite_eq_right hk]
     exact ⟨z,n+m,by omega,b.comp s1,l1⟩
theorem finishRows (a : Agrees lab E r) (h : Saved p vs x) (g : Models c vs)
 (e : choose c r = none) : ∃ n, Pass E n (code lab r ⬝ t x) (atom 0 ⬝ t x) [] := by
 induction r with
 | nil => exact ⟨0,plainPass E (show Pre 0 (atom 0 ⬝ t x) (atom 0) (t x) from fun _ => ⟨_,rfl⟩)⟩
 | cons b r ih =>
   obtain ⟨k,w⟩ := b
   obtain ⟨y,n,f,b,l,j⟩ := rowPass (q:=code lab r) k w _ (topFit lab a) h g
   by_cases hk : c k = 0
   · simp [choose,hk] at e
   · simp only [choose,ite_eq_right hk] at e b
     have eq := j hk
     subst y
     obtain ⟨m,u⟩ := ih (smaller lab a) e
     exact ⟨n+m,b.comp u⟩
def history (r : Table d) (s : Nat → Store d) : Nat → List Bool
 | 0 => []
 | i+1 => history r s i ++ pulse lab (s i) r

variable {s : Nat → Store d}
theorem advance (g : Models (s 0) vs) (h : Legal r s) (i : Nat)
 (b : ∀ j, j<i → choose (s j) r ≠ none) :
 ∃ z n arch, i ≤ n ∧ Pass (assign lab r) n (boot lab r vs) (code lab r ⬝ t z) (history lab r s i) ∧
 Saved (code lab r) arch z ∧ Models (s i) arch := by
 induction i with
 | zero =>
   obtain ⟨x,f,k,e⟩ := start (code lab r) (cap (code lab r) S) [] (mem vs)
   obtain ⟨n,t1⟩ := f.thenGo (k x)
   exact ⟨x,n,vs,by omega,plainPass _ t1,⟨k,e⟩,g⟩
 | succ i ih =>
   obtain ⟨x,n,a,hn,f,k,e⟩ := ih (fun j hj => b j (by omega))
   cases eq : choose (s i) r with
   | none => exact (b i (by omega) eq).elim
   | some w =>
     obtain ⟨y,m,hm,j,l⟩ := selectRow lab (E:=assign lab r) (fun _ _ => rfl) k e eq
     exact ⟨y,n+m,w++a,by omega,f.comp j,l,applyAll e (h i w eq)⟩

theorem deposit (g : Models (s 0) vs) (h : Legal r s) (i : Nat)
 (b : ∀ j, j<i → choose (s j) r ≠ none) (endAt : choose (s i) r = none) :
 ∃ n l, Notes l (history lab r s i) ∧
   Trace n (compiled lab r vs) (chain OutputGuard.J l) := by
 obtain ⟨x,n,a,_,f,k,e⟩ := advance lab g h i b
 obtain ⟨m,j⟩ := finishRows lab (E:=assign lab r) (fun _ _ => rfl) k e endAt
 obtain ⟨u,v,z,t₀⟩ := (f.comp j) (well lab r) (init (bootOK lab r vs) [] (by simp [tail])) .nil
 have o : Ok (t x) := v.2.1 _ (by simp [spine])
 have skip := neutral (well lab r) o
 simp only [List.append_nil,List.nil_append] at z
 exact ⟨n+m,_,.admin _ skip z,t₀⟩
end Vault
