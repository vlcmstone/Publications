import RelayEmission

namespace Relay.Numeric
open Bare Compile Emission Pace Schedule
open Blocks (Version twin trailer)
open Witness (sample)
open Bank (Reads Writes)
open Product (small)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Words := List Bool
def observe (x : Tree) (n : Nat) := Product.read small 1 (sample x n)
def agrees (x : Tree) (n : Nat) :=
  Product.read Product.large 1 (sample x n) = observe x n ∧
  Product.read Product.word 1 (sample x n) = (observe x n).map Product.erase
def answer (x : Tree) (w : Words) := ∃ n, pay (observe x n) = w.map digit ++ [3]
def timed (x : Tree) (w : Words) (j : Nat) :=
  (∀ i, i<j → 3 ∉ observe x i) ∧ (∀ i, j≤i → pay (observe x i)=w.map digit ++ [3])
def sync (x : Tree) (R : Words → Prop) :=
  (∀ j, agrees x j) ∧
  (∀ w, R w ↔ answer x w) ∧
  (∀ w, R w → ∃ j y, orbit x j = some y ∧ BareEvent.flat y ∧ timed x w j) ∧
  ((¬∃ w, R w) → ∀ j, 3 ∉ observe x j)

variable {x : Tree} {i j : Nat} {w : Words} {o : List Nat}
theorem atEnd (h : Envelope.Walk 0 0 (sample x j) o) :
    agrees x j ∧ observe x j=o := by
  obtain ⟨a,b,c⟩ := Envelope.signals h
  exact ⟨⟨b.trans a.symm,by rw [c]; exact congrArg (List.map Product.erase) a.symm⟩,a⟩
theorem earlier (h : Envelope.Walk 0 0 (sample x j) o) (e : i≤j) :
    agrees x i ∧ observe x i=o.take i := by
  have g := Envelope.prefixes h i
  rw [Witness.cut,show min j i=i by omega] at g
  obtain ⟨a,b,c⟩ := g
  exact ⟨⟨b.trans a.symm,c.trans (congrArg (List.map Product.erase) a.symm)⟩,a⟩

theorem located (h : Halt x w) :
    (∀ i, agrees x i) ∧ ∃ j y, orbit x j = some y ∧ BareEvent.flat y ∧ timed x w j := by
  obtain ⟨j,y,o,r,b,len,k,g⟩ := h
  have stop : Envelope.Walk 0 0 (sample x j) (o++[3]) := by
    simpa only [Nat.add_zero,sample,List.map_nil,List.append_nil] using g 0
  have all (i) : agrees x i := (earlier (g i) (by omega : i ≤ j+i)).1
  refine ⟨all,j,y,r,b,?_,?_⟩
  · intro i e m
    have le : i≤o.length := by simp only [List.length_append,List.length_cons,List.length_nil] at len; omega
    rw [(earlier stop (Nat.le_of_lt e)).2,List.take_append_of_le_length le] at m
    exact soundPrefix (member (List.mem_of_mem_take m)) k
  · intro i e
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
    have l : (sample y n).map (fun _ => (0 : Nat)) = List.replicate (sample y n).length 0 := by
      exact congrFun (show List.map (fun _ : Bool => (0 : Nat)) = _ from List.map_const_fun) (sample y n)
    rw [(atEnd (g n)).2,payAppend,payAppend,k,l,empty,List.append_nil]
    rfl

theorem digitInj (a b : Bool) (p : digit a = digit b) : a=b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem compileSync {R : Words → Prop}
    (yes : ∀ w, R w → Halt x w)
    (no : (¬∃ w, R w) → ∀ i, ∃ j o, i ≤ j ∧ Covered x j o ∧ 3 ∉ o) :
    sync x R := by
  have neg (h : ¬∃ w, R w) (i : Nat) : agrees x i ∧ 3 ∉ observe x i := by
    obtain ⟨j,p,e,⟨g,_⟩,m⟩ := no h i
    obtain ⟨a,k⟩ := earlier g e
    exact ⟨a,by rw [k]; exact fun b => m (List.mem_of_mem_take b)⟩
  refine ⟨?_,?_,fun w h => (located (yes w h)).2,fun e i => (neg e i).2⟩
  · by_cases s : ∃ w, R w
    · obtain ⟨w,h⟩ := s
      exact (located (yes w h)).1
    · exact fun i => (neg s i).1
  intro w
  constructor
  · intro h
    obtain ⟨j,_,_,_,_,e⟩ := (located (yes w h)).2
    exact ⟨j,e j (Nat.le_refl _)⟩
  · rintro ⟨i,k⟩
    have m : 3 ∈ observe x i := by
      have f : 3 ∈ pay (observe x i) := by rw [k]; simp
      exact (List.mem_filter.mp f).1
    by_cases h : ∃ z, R z
    · obtain ⟨z,d⟩ := h
      obtain ⟨j,_,_,_,a,b⟩ := (located (yes z d)).2
      have u : j ≤ i := Nat.le_of_not_gt fun t => a i t m
      have e : w.map digit = z.map digit := List.append_cancel_right (k.symm.trans (b i u))
      exact (List.map_inj_right digitInj |>.mp e).symm ▸ d
    · exact ((neg h i).2 m).elim

theorem tape (v : Version) (q : Reads v) (p : Writes v) {n : Nat}
    (T : Tape.TM n) (a : Fin n) (z : Words) {R : Words → Prop}
    (e : ∀ w, LogProof.Result T (Contract.input a z) w ↔ R w) :
    sync (machine v (rom T a) z) R := by
  have k : Journey.Run v (Journey.start v (rom T a) z)
      (Rows.embed (Cycle.launch a (twin T) (trailer a) z)) 0 := Journey.initial _ _ _
  apply compileSync
  · intro w d
    have g := (Cycle.graph a (twin T) (trailer a) z w).mp ((e w).mpr d)
    obtain ⟨y,h⟩ := Journey.finish q p k g
    exact release h
  · intro d i
    have ng : ¬ ∃ w, LogProof.Result T (Contract.input a z) w :=
      fun ⟨w,b⟩ => d ⟨w,(e w).mp b⟩
    obtain ⟨u,h,_⟩ := Cycle.productive a (twin T) (trailer a) z ng i
    have r := Journey.live q p k h
    rw [Nat.zero_add] at r
    exact running r

#print axioms Relay.Numeric.atEnd
#print axioms Relay.Numeric.earlier
#print axioms Relay.Numeric.located
#print axioms Relay.Numeric.compileSync
#print axioms Relay.Numeric.tape
end Relay.Numeric
