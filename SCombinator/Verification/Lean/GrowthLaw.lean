import OpenPrefix
namespace Growth
open Bare Bare.Tree Contract
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {u v t : Tree} {i j k P : Nat}
theorem positive (t : Tree) : 1 ≤ leaves t := by
  induction t <;> simp only [leaves] <;> omega
theorem nodes (t : Tree) : SizeH.nodes t+1=2*leaves t := by
  induction t <;> simp only [SizeH.nodes,leaves] <;> omega
theorem rest (u : Tree) (r : List Tree) :
    leaves (chain u r) = leaves u + (r.map leaves).sum := by
  induction r generalizing u with
  | nil => simp [chain]
  | cons a r ih =>
    change leaves (chain (app u a) r) = _
    rw [ih,leaves,List.map_cons,List.sum_cons]; omega
theorem cat (u : Tree) (r s : List Tree) : chain (chain u r) s=chain u (r++s) := by
  simp [chain]
theorem delta (h : H u = some v) (r : List Tree) :
    H (chain u r) = some (chain v r) ∧ third (chain u r) = third u ∧
    leaves (chain v r) + 1 = leaves (chain u r) + leaves (third u) := by
  have b : chain S (args u []) = u := Contract.build u []
  have a : args (chain u r) [] = args u [] ++ r := by
    rw [argsChain,List.append_nil,← List.nil_append r,BinaryShell.argCat,List.nil_append]
  unfold H at h
  unfold H third
  rw [a]
  generalize args u []=l at h b ⊢
  match l with
  | [] | [_] | [_,_] => contradiction
  | f::g::x::z =>
    change some (chain (app (app f x) (app g x)) z) = some v at h
    cases h
    refine ⟨?_,rfl,?_⟩
    · rw [cat]; rfl
    · rw [← b,rest,rest,rest,rest]
      simp only [leaves,List.map_cons,List.sum_cons]; omega

def broad (P : Nat) (s : Tree) := P ≤ leaves (third s)
inductive LargePath (P : Nat) : Nat → Tree → Tree → Prop
 | nil (s : Tree) : LargePath P 0 s s
 | go {x y z n} : H x = some y → broad P x → LargePath P n y z →
     LargePath P (n+1) x z
theorem suffix (h : front i u = some v) : ∃ r, u=chain v r := by
  induction i generalizing u with
  | zero => exact ⟨[],by cases h; rfl⟩
  | succ i ih =>
    cases u with
    | S => contradiction
    | app t r =>
      obtain ⟨l,rfl⟩ := ih h
      exact ⟨l++[r],by rw [← cat]; rfl⟩

theorem sound (h : Check P i u v) (r : List Tree) :
    ∃ extra, LargePath P i (chain u r) (chain v (extra++r)) := by
  induction h with
  | done _ h =>
    obtain ⟨l,rfl⟩ := suffix h
    exact ⟨l,by rw [cat]; exact .nil _⟩
  | go g e _ ih =>
    obtain ⟨extra,d⟩ := ih
    obtain ⟨a,b,_⟩ := delta g r
    exact ⟨extra,.go a (by unfold broad; rwa [b]) d⟩
theorem lower (h : H u = some v) (b : broad P u) :
    P-1 ≤ leaves v - leaves u := by
  have d := (delta h []).2.2
  simp only [chain,List.foldl_nil] at d
  unfold broad at b
  omega
theorem upper (h : H u = some v) : leaves v ≤ 2*leaves u := by
  have b : chain S (args u []) = u := Contract.build u []
  unfold H at h
  generalize args u []=l at h b
  match l with
  | [] | [_] | [_,_] => contradiction
  | f::g::x::z =>
    change some (chain (app (app f x) (app g x)) z) = some v at h
    cases h
    rw [← b,rest,rest]
    simp only [leaves,List.map_cons,List.sum_cons]; omega
theorem line (h : H u = some v) (a : third u=app (app S S) t) :
    leaves v - leaves u = leaves t + 1 := by
  have d := (delta h []).2.2
  simp only [chain,List.foldl_nil,a,leaves] at d
  omega
#print axioms delta
#print axioms sound
#print axioms lower
#print axioms upper
#print axioms line
end Growth
