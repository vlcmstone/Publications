import SharedObserve
namespace SharedDAG
open Bare Bare.Tree
def height : Tree → Nat
 | S => 0
 | app x y => max (height x) (height y) + 1
theorem grow {a b} (e : LeftmostH.Step a b) : height b ≤ height a + 1 := by
  induction e <;> simp only [height] <;> omega
theorem bound (a : Tree) : height a ≤ SizeH.nodes a := by
  induction a <;> simp only [height,SizeH.nodes] <;> omega
theorem depth {a b n} (e : orbit a n = some b) : height b ≤ height a + n := by
  induction n generalizing b with
  | zero => cases e; omega
  | succ n ih =>
    rw [orbit] at e
    cases z : orbit a n with
    | none => rw [z] at e; contradiction
    | some t =>
      rw [z] at e
      have := grow (Free.headStep (show H t = some b from e))
      have := ih z
      omega
theorem length {v a} (p : Represents v a) : v.2.length ≤ height a := by
  have aux {h s r} (u : Refs h s r) : s.length = r.length := by
    induction u <;> simp_all
  rw [aux p]
  suffices ∀ r, (args a r).length ≤ height a + r.length from this []
  clear p
  induction a with
  | S => simp [args,height]
  | app f x ih _ =>
    intro r
    have d := ih (x::r)
    simp only [args,height,List.length_cons] at d ⊢
    omega

/-- Count actual descents. The fuel bounds recursion, it is not the price. -/
inductive Meter (h : Heap) : Nat → Nat → Stack → Stack → Nat → Prop
 | done {n i : Nat} {s : Stack} : h[i]?=some .leaf → Meter h (n+1) i s s 0
 | more {n i j k d : Nat} {s t : Stack} : h[i]?=some (.pair j k) →
    Meter h n j (k::s) t d → Meter h (n+1) i s t (d+1)
theorem metered {h n i s t} (e : descend h n i s = some t) :
    ∃ d, Meter h n i s t d ∧ t.length = s.length+d := by
  induction n generalizing i s with
  | zero => contradiction
  | succ n ih =>
    rw [descend] at e
    cases p : h[i]? with
    | none => rw [p] at e; contradiction
    | some v =>
      cases v with
      | leaf => rw [p] at e; cases e; exact ⟨0,.done p,rfl⟩
      | pair j k =>
        rw [p] at e
        obtain ⟨d,h,q⟩ := ih (i:=j) (s:=k::s) e
        exact ⟨_,.more p h,by rw [List.length_cons] at q; omega⟩

inductive Work : State → Nat → State → Nat → Prop
 | nil {v : State} : Work v 0 v 0
 | cons {v : State} {h : Heap} {s t : Stack} {n i j k c d : Nat} :
     Work v n (h,i::j::k::s) c →
     Meter (h++[.pair j k]) h.length i (k::h.length::s) t d →
     Work v (n+1) (h++[.pair j k],t) (c+d)
theorem telescope {u v n} (p : run u n = some v) :
    ∃ c, Work u n v c ∧ u.2.length+c = n+v.2.length := by
  induction n generalizing v with
  | zero => cases p; exact ⟨_,.nil,by simp⟩
  | succ n ih =>
    rw [run] at p
    cases e : run u n with
    | none => rw [e] at p; contradiction
    | some w =>
      obtain ⟨c,d,l⟩ := ih e
      rw [e] at p
      rcases w with ⟨h,s⟩
      change step (h,s) = some v at p
      match s with
      | [] | [_] | [_,_] => contradiction
      | i::j::k::s =>
        rw [step] at p
        cases z : descend (h++[.pair j k]) h.length i (k::h.length::s) with
        | none => rw [z] at p; contradiction
        | some t =>
          rw [z] at p; cases p
          obtain ⟨_,m,q⟩ := metered z
          refine ⟨_,.cons d m,?_⟩
          simp only [List.length_cons] at l q ⊢
          omega
theorem linear {a b n} (e : orbit a n = some b) :
    ∃ u v c, start a = some u ∧ run u n = some v ∧ Represents v b ∧
       Work u n v c ∧ v.1.length = SizeH.nodes a + n ∧ v.2.length ≤ SizeH.nodes a + n ∧
       u.2.length+c = n+v.2.length ∧ u.2.length+c ≤ SizeH.nodes a + 2*n ∧
       (flat v = true ↔ BareEvent.flat b) ∧ (accept v = true ↔ Beacon.On b) ∧
       output v = Interfaces.stream b := by
  obtain ⟨⟨h,s⟩,g,p,l,_⟩ := init a
  obtain ⟨v,q,r,t,_⟩ := simulation p e
  obtain ⟨c,d,z⟩ := telescope q
  have f := length r
  have b1 := depth e
  have g1 := bound a
  simp only at l
  exact ⟨_,_,_,g,q,r,d,by omega,by omega,z,by omega,event r,observed r,decoded r⟩
#print axioms telescope
#print axioms linear
end SharedDAG
