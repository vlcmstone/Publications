import BeaconController
namespace Beacon
open Bare Bare.Tree OutputGuard LeftmostH Free Contract
variable {a b c t : Tree} {i n : Nat} {r l : List Tree} {w : List Bool}
theorem fixed : Lock.hard flag := Lock.one (Lock.hk _)
theorem rigid (p : Path a b) : a = flag ↔ b = flag := by
 cases p with
 | nil => rfl
 | more e g =>
   constructor
   · intro k; subst a; exact (fixed.1 _ e).elim
   · intro k; subst b
     have aux {x y : Tree} (p : Path x y) (z : y=flag) : x = flag := by
       induction p with
       | nil => exact z
       | more e _ ih => have t := ih z; subst_vars; exact (fixed.2 _ e).elim
     have := aux g rfl
     subst_vars
     exact (fixed.2 _ e).elim
theorem transport (p : Rel r l) (k : Nat) :
 flag ∈ r.drop k ↔ flag ∈ l.drop k := by
 induction p generalizing k with
 | nil => simp
 | cons e _ ih =>
   cases k with
   | zero => simp only [List.drop_zero,List.mem_cons]; exact or_congr (by rw [eq_comm,rigid e,eq_comm]) (ih 0)
   | succ k => exact ih k
theorem high (h : On a) : 3 ≤ ar a := by
 have b := width S (args a [])
 rw [show chain S (args a []) = a from build a []] at b
 have z := List.length_pos_of_mem h
 rw [List.length_drop] at z
 simp only [ar] at b
 omega
theorem pull (a : Tree) (i : Nat) (g : On b) :
 orbit a i = some b ↔ iter a i = some b := atTime a i b (high g)
theorem suffixOn (h : 3 ≤ ar a) (l : List Tree) : On (chain a (flag::l)) := by
 have b := width S (args a [])
 rw [show chain S (args a []) = a from build a []] at b
 simp only [ar] at b
 have aux (x : Tree) (r s : List Tree) : args x (r++s) = args x r ++ s := by
   induction x generalizing r with
   | S => rfl
   | app x y ih _ => exact ih (y::r)
 rw [On,argsChain,List.append_nil,show args a (flag::l) = _ from aux a [] (flag::l),List.drop_append_of_le_length (by omega)]
 exact List.mem_append_right _ (by simp)
theorem remain (p : Path (chain J (flag::l)) t) : On t := by
 obtain ⟨i,y,h,e⟩ := Cone.factorAll p
 apply (transport e 2).mp
 have aux (n : Nat) : ∃ v, Durable.Stage v [] ∧ iter (chain J (flag::l)) n = some (chain v (flag::l)) := by
   induction n with
   | zero => exact ⟨J,.inr ⟨[],.nil,.inl rfl⟩,rfl⟩
   | succ n ih =>
     obtain ⟨v,f,g⟩ := ih
     obtain ⟨z,k,d⟩ := Durable.tick f
     have a : 3 ≤ ar v := by
       apply Nat.le_of_not_gt; intro h
       rw [(inactive v h).1] at k; contradiction
     obtain ⟨_,r,s⟩ := active v a
     rw [k] at r; cases r
     exact ⟨z,d,by rw [iter,g]; exact carry _ _ a s _⟩
 obtain ⟨v,f,g⟩ := aux i
 have a : 3 ≤ ar v := by
   obtain ⟨z,k,_⟩ := Durable.tick f
   apply Nat.le_of_not_gt; intro h
   rw [(inactive v h).1] at k; contradiction
 have u := suffixOn a l
 rw [(pull _ _ u).mpr g] at h; cases h
 exact u
theorem Trace.before (h : Trace n a b) (lt : i<n) (e : iter a i = some c) : ¬ On c := by
 induction h generalizing i with
 | nil => omega
 | @step _ src dst _ v g _ ih =>
   cases i with
   | zero => simp [iter] at e; subst c; exact v.2.2
   | succ i =>
     have sh (i : Nat) : iter src (i+1) = iter dst i := by
       induction i with
       | zero => exact g
       | succ i ih => rw [iter,ih]; rfl
     rw [sh] at e
     exact ih (by omega) e
theorem done (h : Trace n a (chain J (flag::l))) (p : Path a b) (g : On b) :
 Path (chain J (flag::l)) b := by
 obtain ⟨i,y,e,k⟩ := Cone.factorAll p
 have f : On y := (transport k 2).mpr g
 have o := (pull _ _ f).mp e
 have le : n ≤ i := Nat.le_of_not_gt fun lt => h.before lt o f
 have start := (LeftmostH.transfer _ _ _).mpr ⟨h.base.endAt,(unique _).1⟩
 have sh (j : Nat) : orbit a (n+j) = orbit (chain J (flag::l)) j := by
   induction j with
   | zero => exact start.1
   | succ j ih => rw [Nat.add_succ,orbit,ih]; rfl
 rw [← Nat.add_sub_of_le le,sh] at e
 exact (path e).trans (Cone.rebuildPath k)
end Beacon
