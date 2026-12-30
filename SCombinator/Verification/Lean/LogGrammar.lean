import SharpH
namespace LogProof
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

-- Open grammar adapted from Seal145. Every row may now have its own opaque head.
inductive Ok : Term → Prop where
 | leaf : Ok S
 | hole (i : Nat) : Ok (atom i)
 | one : Ok (S ⬝ S)
 | two {f : Term} : Ok f → Ok (S ⬝ f ⬝ S)
 | app {f g : Term} : Ok f → Ok g → g ≠ S → Ok (f ⬝ g)
abbrev St := Term × List Term
def valid (v : St) :=
 (v.1 = S ∨ ∃ i, v.1 = atom i) ∧ (∀ t ∈ v.2, Ok t) ∧ (∀ t ∈ v.2.drop 2, t ≠ S)
def tail (l : List Term) := ∀ t ∈ l, Ok t ∧ t ≠ S
theorem init {u : Term} (h : Ok u) (l : List Term) (b : tail l) : valid (spine u l) := by
 have o (t) (e : t ∈ l) := (b t e).1
 have n (t) (e : t ∈ l) := (b t e).2
 induction h generalizing l with
 | leaf => exact ⟨Or.inl rfl,o,fun t e => n t (List.mem_of_mem_drop e)⟩
 | hole i => exact ⟨Or.inr ⟨i,rfl⟩,o,fun t e => n t (List.mem_of_mem_drop e)⟩
 | one =>
   refine ⟨Or.inl rfl,?_,?_⟩
   · simpa [spine,Ok.leaf] using (show Ok S ∧ ∀ t ∈ l, Ok t from ⟨.leaf,o⟩)
   · exact fun t e => n t (List.mem_of_mem_drop (show t ∈ l.drop 1 from e))
 | two k =>
   refine ⟨Or.inl rfl,?_,n⟩
   simp only [spine,List.forall_mem_cons]
   exact ⟨k,.leaf,o⟩
 | @app _ y f g ne ih _ =>
   have c : tail (y :: l) := by
     simp only [tail,List.forall_mem_cons]
     exact ⟨⟨g,ne⟩,b⟩
   exact ih _ c (fun t e => (c t e).1) (fun t e => (c t e).2)
theorem single {x : Term} (h : Ok x) : Ok (S ⬝ x) := by
 cases x with
 | S => exact .one
 | _ => exact .app .leaf h (by simp)
theorem pair {x y : Term} (a : Ok x) (b : Ok y) : Ok (S ⬝ x ⬝ y) := by
 cases y with
 | S => exact .two a
 | _ => exact .app (single a) b (by simp)
def clean (l : Wd) := ∀ x ∈ l, Ok x
@[simp] theorem cons {x : Term} {l : Wd} : clean (x::l) ↔ Ok x ∧ clean l := by simp [clean]
@[simp] theorem cat {r l : Wd} : clean (r++l) ↔ clean r ∧ clean l := by simp [clean]; grind
@[simp] theorem nil : clean [] := by simp [clean]
theorem inst {k : Term} {l : Wd} (a : Ok k) (b : clean l) : Ok (install k l) := by
 induction l with
 | nil => exact a
 | cons _ l ih => exact pair (single (ih (cons.mp b).2)) (cons.mp b).1
theorem cellsOK {k : Term} {l : Wd} (a : Ok k) (b : clean l) : Ok (cells l k) := by
 induction l with
 | nil => exact a
 | cons _ l ih =>
   exact pair (single (single (cons.mp b).1)) (pair .leaf (single (ih (cons.mp b).2)))
theorem makeOK {k : Term} {l : Wd} (a : Ok k) (b : clean l) : Ok (make l k) := by
 induction l generalizing k with
 | nil => exact a
 | cons x l ih =>
   rw [make]
   apply ih _ (cons.mp b).2
   exact inst a (cons.mpr ⟨.leaf,cons.mpr ⟨.one,cons.mpr ⟨single (single (single (cons.mp b).1)),nil⟩⟩⟩)
@[simp] theorem oo : Ok o := pair (.two .leaf) .one
theorem opOK {l : Wd} (i : Dir) (b : clean l) : Ok (op i l) := by
 apply makeOK _ b
 cases i with
 | A => exact oo
 | B => exact inst (pair (.two .one) .leaf) (cons.mpr ⟨single (single .one),nil⟩)
 | C => exact inst (pair (.two .one) .leaf) (cons.mpr ⟨single (.two .leaf),nil⟩)
@[simp] theorem bb : Ok b0 := opOK B nil
@[simp] theorem gg : Ok g0 := opOK C nil
@[simp] theorem aa : Ok a0 := oo
@[simp] theorem L (n : Nat) : clean (ls n) := by induction n <;> simp [ls,List.replicate_succ,clean,bb] at *
@[simp] theorem O (n : Nat) : clean (Indexed.os n) := by induction n <;> simp [Indexed.os,List.replicate_succ,clean,aa] at *
abbrev Env := Nat → Tree × Bool
def wrap (a : Tree) (b : Bool) := Tree.app (.app .S a) (ReadoutH.bitTag b)
def put (E : Env) : Term → Tree
 | S => .S
 | atom 0 => OutputGuard.J
 | atom (i+1) => wrap (E i).1 (E i).2
 | ap a b => .app (put E a) (put E b)
variable {E : Env} {x y : Term} {l : Wd}
theorem nn (E : Env) (h : x ≠ S) : put E x ≠ .S := by
 cases x with
 | S => contradiction
 | ap => intro e; contradiction
 | atom i => cases i <;> intro e <;> contradiction
theorem ground (E : Env) (x : Term) (h : Closed x) : put E x = Bare.strip x := by
 induction x with
 | S => rfl
 | atom => cases h
 | ap _ _ a b => rw [put,Bare.strip,a h.1,b h.2]
def showSt (E : Env) (v : St) (r : List Tree) :=
 chain (put E v.1) (v.2.map (put E) ++ r)
theorem sp (E : Env) (x : Term) (l : Wd) (r : List Tree) :
 showSt E (spine x l) r = chain (put E x) (l.map (put E) ++ r) := by
 induction x generalizing l with
 | ap _ _ ih _ => exact ih (_::l)
 | _ => rfl
theorem sp0 (E : Env) (x : Term) (r : List Tree) :
 showSt E (spine x []) r = chain (put E x) r := sp E x [] r

theorem reject (E : Env) (v : valid (S,l)) : Bare.D (chain .S (l.map (put E))) ≠ .yes := by
 intro h
 obtain ⟨r,e⟩ := (Contract.yes _).mp h
 have a := congrArg (fun t => Bare.args t []) e
 simp only [Contract.argsChain,List.append_nil,Bare.args] at a
 match l with
 | [] | [_] | [_,_] => simp at a
 | f::g::z::xs =>
   simp at a
   exact nn E (v.2.2 z (by simp)) a.2.2.1

theorem deadWrap (E : Env) (i : Nat) (r : List Tree) :
 Bare.D (chain (put E (atom (i+1))) r) = .dead := by
 apply OutputGuard.deadTail
 change Bare.join (Bare.join .s (Bare.D (E i).1)) (Bare.D (ReadoutH.bitTag (E i).2)) = _
 cases (E i).2 <;> cases Bare.D (E i).1 <;> rfl
theorem onJ (r : List Tree) : ReadoutH.test (chain OutputGuard.J r) = none := by
 have b : ∀ a, ReadoutH.test a ≠ none →
   ∃ x z, Bare.args a [] = [.S,.S,.S,x,z] := by
   intro a h; unfold ReadoutH.test at h; split at h
   · exact ⟨_,_,rfl⟩
   · exact ⟨_,_,rfl⟩
   · contradiction
 cases r with
 | nil => rfl
 | cons t r =>
   apply Classical.byContradiction; intro g
   obtain ⟨x,z,h⟩ := b _ g
   simp [Contract.argsChain,OutputGuard.J,OutputGuard.M,OutputGuard.F,OutputGuard.T,Bare.args] at h

theorem notRecord (E : Env) (x : Term) (k : Ok x) : ReadoutH.test (put E x) = none := by
 have a : ∀ u, Bare.D u ≠ .yes → ReadoutH.test u = none := by
   intro u h
   unfold ReadoutH.test
   split
   · exact (h ((Contract.yes _).mpr ⟨[_,_],rfl⟩)).elim
   · exact (h ((Contract.yes _).mpr ⟨[_,_],rfl⟩)).elim
   · rfl
 have v := init k [] (by simp [tail])
 have b : showSt E (spine x []) [] = put E x := sp0 _ _ []
 rw [← b]
 generalize spine x [] = w at v ⊢
 rcases w with ⟨u,l⟩
 rcases v.1 with h|⟨i,h⟩
 · change u = S at h; subst u
   simp only [showSt,List.append_nil]
   exact a _ (reject E v)
 · change u = atom i at h; subst u
   cases i with
   | zero => exact onJ _
   | succ i => apply a; rw [showSt,deadWrap]; simp
end LogProof
