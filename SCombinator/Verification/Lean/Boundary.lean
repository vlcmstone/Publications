import Walk
namespace Boundary
open Head45 Head45.Term Return47 Routes60 Preserve Indexed
set_option maxHeartbeats 6000000
-- Both passes can be destructive. The returned payloads are existential.
def Returns (q : Term) (r : Wd) (g : Term) :=
  ∀ x, Right q r x → ∃ j, Go (g ⬝ x) x (t j)
-- A fixed update handler. Its output instructions are determined on the route interface.
def Writes (q : Term) (r : Wd) (k : Term) (out : Wd) :=
  ∀ x, Right q r x → ∃ z, Go (k ⬝ x) x (t z) ∧ Right q (out ++ r) z
def guardRead (g k : Term) := install (retry g) (rows k)
theorem reset {q g k x : Term} {r out : Wd}
    (read : Returns q r g) (write : Writes q r k out) (src : Right q r x) :
    ∃ z, Go (guardRead g k ⬝ x) x (t z) ∧ Right q (out ++ r) z := by
  let a := K k x
  have t0 : Go (guardRead g k ⬝ x) g (first g a) := ⟨80,fun _ => ⟨_,rfl⟩⟩
  have sa := passR (kv k x) src
  obtain ⟨j,f⟩ := read _ (passR (fwd g a) sa)
  obtain ⟨m,l⟩ := read _ (passR (hv a j) sa)
  have f1 : Go (Bank49.H a j ⬝ t m) k (Bank49.H x m) := ⟨20,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨z,z1,z2⟩ := write _ (passR (hv x m) src)
  exact ⟨z,(((((t0.thenGo f).thenGo ⟨_,again _ _ _⟩).thenGo l).thenGo f1).thenGo z1).thenGo
    (Bank49.ht x m z),z2⟩
theorem movingReturns (w : Bits) (i : Nat) (h : i ≤ w.length) :
    Returns S (Moving.buf w i) Moving.scan := by
  intro x a
  obtain ⟨_,z,g,j⟩ := Moving.readReturn h a
  exact ⟨z,g.thenGo j⟩
theorem replayReturns (es : Events) (h : valid es) :
    Returns Replay.machine (Replay.archive es) Replay.scan := by
  intro x a
  obtain ⟨_,z,g,j⟩ := Replay.readReturn h a
  exact ⟨z,g.thenGo j⟩
theorem writesMark (q : Term) (r : Wd) : Writes q r Moving.mark [a0,loan 5] := by
  intro x a
  obtain ⟨z,g,_,f⟩ := Moving.installMark x
  exact ⟨z,g,passR f ⟨_,ident _,_,ident _,a⟩⟩
-- At an active phase, even identical lengths and phases can demand different blocks.
theorem distinct (a : Nat → Bits) (i : Nat) (ha : a i ≠ []) (r : Bits) :
    (Cursor.tick a (i,false::r)).2 ≠ (Cursor.tick a (i,true::r)).2 := by
  simp [Cursor.tick,Cursor.write]
  exact ha
theorem noFixedBlock (a : Nat → Bits) (i : Nat) (ha : a i ≠ []) :
    ¬ ∃ u : Bits, ∀ b : Bool, ∀ r : Bits, (Cursor.tick a (i,b::r)).2 = r ++ u := by
  rintro ⟨u,h⟩
  exact distinct a i ha [] ((h false []).trans (h true []).symm)
#print axioms reset
#print axioms noFixedBlock
end Boundary
namespace Moving
open Head45 Head45.Term Return47 Routes60 Indexed Preserve
def seedAt (w : Bits) (i : Nat) := o ⬝ plain machine (cells (buf w i) S)
theorem fromOffset (w : Bits) (i j : Nat) (h : i+j ≤ w.length+1) :
    ∃ x m, 83*j ≤ m ∧ Pre m (seedAt w i) machine (t x) ∧ Ready w (i+j) x := by
  induction j with
  | zero =>
    have a := pushR (buf w i) (show Right S [] S from ident _)
    rw [List.append_nil] at a
    exact ⟨plain machine (cells (buf w i) S),10,by omega,fun _ => ⟨_,rfl⟩,plainT _ _,passR (plainVia _ _) a⟩
  | succ j ih =>
    obtain ⟨x,m,l,f,r⟩ := ih (by omega)
    obtain ⟨a,b,c,z,g,u,k,d0,e0,s0⟩ := turn (by omega) r
    obtain ⟨n,t0⟩ := ((u.thenGo k).thenGo d0).thenGo e0
    exact ⟨z,m+83+n,by omega,timed (timed f g) t0,s0⟩
theorem queueScan (es : Events) (h : valid es) (j : Nat)
    (hj : j ≤ ((history es).drop (jobs es)).length) :
    ∃ x m y, 83*j ≤ m ∧ Pre m (seedAt (history es) (jobs es)) machine (t x) ∧
      Ready (history es) (jobs es+j) x ∧
      Go (machine ⬝ t x) (action (((history es).drop (jobs es))[j]?)) y := by
  have v := h es [] (by simp)
  rw [List.length_drop] at hj
  obtain ⟨x,m,b,f,r⟩ := fromOffset (history es) (jobs es) j (by omega)
  obtain ⟨a,_,_,_,g,k,_⟩ := turn (by omega) r
  rw [List.getElem?_drop]
  exact ⟨x,m,a,b,f,r,Go.thenGo ⟨_,g⟩ k⟩
theorem closedAt (w : Bits) (i : Nat) : Indexed.pure (seedAt w i) = true := by
  have aux : Indexed.pure (cells (buf w 0) S) = true := by
    have h := closed w
    simp only [seed,plain,t,Indexed.pure,Bool.and_eq_true] at h
    exact h.2.2.2
  have all (j : Nat) : Indexed.pure (cells (buf w j) S) = true := by
    induction j with
    | zero => exact aux
    | succ j ih =>
      change Indexed.pure (cell a0 (cell (loan 5) (cells (buf w j) S))) = true
      simp only [cell,t,Indexed.pure,ih,Bool.and_true];decide
  simp only [seedAt,plain,t,Indexed.pure,all,Bool.and_true];decide
#print axioms queueScan
#print axioms closedAt
end Moving
