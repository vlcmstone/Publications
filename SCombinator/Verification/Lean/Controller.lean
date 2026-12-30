import Stride
namespace Stride
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {d : Nat} {u p q x z : Term} {c : Store d} {vs ws : List (Update d)}
abbrev Table (d : Nat) := List (Fin d × List (Update d))
def choose (c : Store d) : Table d → Option (List (Update d))
 | [] => none
 | (k,w)::r => if c k=0 then some w else choose c r
def ctrl : Table d → Term
 | [] => atom 0
 | (k,w)::r => line k w (ctrl r)
def raw (r : Table d) (vs : List (Update d)) :=
 Routes60.seed (ctrl r) (cap (ctrl r) S) [] (mem vs)
def encode (r : Table d) (vs : List (Update d)) := Seal145.close (raw r vs)
theorem dispatch (h : Saved p vs x) (g : Models c vs) {r : Table d}
 (e : choose c r = some ws) :
 ∃ z n, 14 ≤ n ∧ Pre n (ctrl r ⬝ t x) p (t z) ∧ Saved p (ws++vs) z := by
 induction r with
 | nil => cases e
 | cons a r ih =>
   obtain ⟨k,w⟩ := a
   obtain ⟨y,n,f,b,l,j⟩ := testLine (q:=ctrl r) k w h g
   by_cases hk : c k = 0
   · simp [choose,hk] at e
     subst ws
     simp only [ite_eq_left hk] at b l
     exact ⟨y,n,f,b,l⟩
   · simp only [choose,ite_eq_right hk] at e b
     have eq := j hk
     subst y
     obtain ⟨z,m,_,s1,l1⟩ := ih e
     exact ⟨z,n+m,by omega,Preserve.timed b s1,l1⟩
theorem stop (h : Saved p vs x) (g : Models c vs) {r : Table d}
 (e : choose c r = none) : Go (ctrl r ⬝ t x) (atom 0) (t x) := by
 induction r with
 | nil => exact ⟨0,fun _ => ⟨_,rfl⟩⟩
 | cons a r ih =>
   obtain ⟨k,w⟩ := a
   obtain ⟨y,n,f,b,l,j⟩ := testLine (q:=ctrl r) k w h g
   by_cases hk : c k = 0
   · simp [choose,hk] at e
   · simp only [choose,ite_eq_right hk] at e b
     have eq := j hk
     subst y
     exact Go.thenGo (show Go (ctrl ((k,w)::r) ⬝ t x) (ctrl r) (t x) from ⟨n,b⟩) (ih e)
open Seal145
theorem streamOK (m : Nat) (v : List Digit) : clean (stream m v) := by
 induction v with
 | nil => exact Seal145.nil
 | cons n v ih =>
   have a : Ok (give n.val) := opOK A (O _)
   have b : Ok (Pn m n) := opOK B (by simp [mid,X,U,a])
   rw [stream,List.flatMap_cons]
   exact Seal145.cat.mpr ⟨by simp [tile,b],ih⟩
theorem ctrlOK (r : Table d) : Ok (ctrl r) := by
 induction r with
 | nil => exact .hole
 | cons a r ih =>
   obtain ⟨k,w⟩ := a
   have q : Ok (query k) := opOK B (by simp [pad])
   have b : Ok (ink w) := opOK A (Seal145.cat.mpr ⟨O _,streamOK _ _⟩)
   have f : Ok (install (query k) (rows (ink w))) := inst q (by
     rw [rows]
     exact Seal145.cons.mpr ⟨.one,Seal145.cons.mpr ⟨.leaf,Seal145.cons.mpr
       ⟨Seal145.pair (single .one) (single (single b)),Seal145.nil⟩⟩⟩)
   exact .app (Seal145.pair .leaf (single (single f))) (Seal145.pair .leaf ih) (by simp [t])
theorem ok (r : Table d) (vs : List (Update d)) : Ok (raw r vs) := by
 have b := ctrlOK r
 have f : Ok (Head45.d S) := single (.two (single .one))
 have a : Ok (cap (ctrl r) S) := Seal145.pair (.two (single .one))
   (single (.app (single (Seal145.pair .leaf b)) f (by simp [Head45.d])))
 have e : Ok (cells (mem vs) (cap (ctrl r) S)) := cellsOK a (Seal145.cat.mpr ⟨streamOK _ _,O _⟩)
 exact .app oo (.app (Seal145.pair .leaf (single b)) (Seal145.pair .leaf e) (by simp [t])) (by simp [plain,t])
#print axioms ok
variable {r : Table d} {s : Nat → Store d}
def Legal (r : Table d) (s : Nat → Store d) :=
 ∀ i w, choose (s i) r = some w → Changes (s i) w (s (i+1))
theorem simulate (g : Models (s 0) vs) (h : Legal r s) (i : Nat)
 (b : ∀ j, j<i → choose (s j) r ≠ none) :
 ∃ z n arch, i ≤ n ∧ Pre n (raw r vs) (ctrl r) (t z) ∧ Saved (ctrl r) arch z ∧ Models (s i) arch := by
 induction i with
 | zero =>
   obtain ⟨x,f,k,e⟩ := start (ctrl r) (cap (ctrl r) S) [] (mem vs)
   obtain ⟨n,t1⟩ := f.thenGo (k x)
   exact ⟨x,n,vs,by omega,t1,⟨k,e⟩,g⟩
 | succ i ih =>
   obtain ⟨x,n,a,hn,f,k,e⟩ := ih (fun j hj => b j (by omega))
   cases eq : choose (s i) r with
   | none => exact (b i (by omega) eq).elim
   | some w =>
     obtain ⟨y,m,hm,j,l⟩ := dispatch k e eq
     exact ⟨y,n+m,w++a,by omega,Preserve.timed f j,l,applyAll e (h i w eq)⟩
theorem exactOrbit (g : Models (s 0) vs) (h : Legal r s) :
 detects (encode r vs) ↔ ∃ i, choose (s i) r = none := by
 rw [encode,sealing (ok r vs)]
 constructor
 · rintro ⟨i,l,a⟩
   apply Classical.byContradiction
   intro no
   obtain ⟨y,m,_,b,f,_⟩ := simulate g h (i+1) (fun j _ t1 => no ⟨j,t1⟩)
   obtain ⟨xs,t1⟩ := f []
   rw [show m=i+((m-i-1)+1) by omega,seq,a] at t1
   simp [Head45.run] at t1
 · rintro ⟨i,hi⟩
   suffices ∀ n, (∃ i, i ≤ n ∧ choose (s i) r = none) → Sweep145.calls (raw r vs) from
     this i ⟨i,Nat.le_refl _,hi⟩
   intro n
   induction n using Nat.strongRecOn with
   | ind n ih =>
     rintro ⟨j,hj,e⟩
     by_cases b : ∃ k, k<j ∧ choose (s k) r = none
     · obtain ⟨k,hk,h1⟩ := b
       exact ih k (by omega) ⟨k,Nat.le_refl _,h1⟩
     obtain ⟨y,m,_,_,f,t1,a⟩ := simulate g h j (fun k hk eq => b ⟨k,hk,eq⟩)
     obtain ⟨n',f1⟩ := stop t1 a e
     obtain ⟨xs,b1⟩ := Preserve.timed f f1 []
     exact ⟨m+n',t y::xs,b1⟩
#print axioms exactOrbit
end Stride
