import RelayLanguage
import RelayOpening

/- Consume only the variation of the number of leaves. A missing step
   yields a shorter list. Trace guarantees the requested steps exist. -/
namespace Relay.Witness
open Bare Growth Language Product
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def sample (t : Tree) : Nat → List Bool
  | 0 => []
  | n+1 => match H t with
    | none => []
    | some u => Delta.inc t u :: sample u n

def bits (xs : List Tree) := xs.map fun x => !Delta.odd x
theorem physical {x y : Tree} {d : List Tree} (h : Trace x d y) (n : Nat) :
    sample x (d.length+n) = bits d ++ sample y n := by
  induction h with
  | nil => simp [bits]
  | next e f _ ih =>
    rw [List.length_cons,Nat.succ_add,sample,e]
    simp only [Opening.complement e,f,ih,bits,List.map_cons,List.cons_append]

theorem cut (t : Tree) (n k : Nat) :
    (sample t n).take k = sample t (min n k) := by
  induction n generalizing t k with
  | zero => simp [sample]
  | succ n ih =>
    cases k with
    | zero => simp [sample]
    | succ k =>
      rw [show min (n+1) (k+1)=min n k+1 by omega,sample,sample]
      cases H t <;> simp [ih]

def link (s c t d : Nat) (bs : List Bool) (os : List Nat) : Prop :=
  ∀ {u v}, Walk t d u v → Walk s c (bs++u) (os++v)
theorem compose {s c t d i j : Nat} {b o b' o'} (h : link s c t d b o)
    (g : link t d i j b' o') : link s c i j (b++b') (o++o') := by
  intro u v a
  rw [List.append_assoc,List.append_assoc]
  exact h (g a)
theorem arc {s c : Nat} (a : Arc) (h : c ≠ 3) (e : a ∈ offers s) :
    link s c a.1 (count c a.2.1) a.2.2 (cues c a.2.1 0 a.2.2) :=
  fun p => Walk.step h e p

def opening (a b : Nat) := (Opening.pattern a b).map (fun n => !(decide (n=1)))
theorem first (a b : Nat) (pa : a < 2) (pb : b < 2) :
    link 0 0 7 0 (opening a b) (List.replicate 13 0) := by
  intro bs os p
  have ha : a=0 ∨ a=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (Walk.step (s:=0) (c:=0) (a:=(1,0,[true])) (by decide) (by decide)
      (Walk.step (s:=1) (c:=0) (a:=(10,0,[true,false])) (by decide) (by decide)
      (Walk.step (s:=10) (c:=0) (a:=(2,0,[false,false,false])) (by decide) (by decide)
      (Walk.step (s:=2) (c:=0) (a:=(7,0,[true,false,false,true,true,false,false])) (by decide) (by decide)
      p))))
  · exact (Walk.step (s:=0) (c:=0) (a:=(1,0,[false])) (by decide) (by decide)
      (Walk.step (s:=1) (c:=0) (a:=(10,0,[false,true])) (by decide) (by decide)
      (Walk.step (s:=10) (c:=0) (a:=(2,0,[true,true,true])) (by decide) (by decide)
      (Walk.step (s:=2) (c:=0) (a:=(7,0,[false,true,true,true,true,false,true])) (by decide) (by decide)
      p))))
  · exact (Walk.step (s:=0) (c:=0) (a:=(1,0,[true])) (by decide) (by decide)
      (Walk.step (s:=1) (c:=0) (a:=(10,0,[true,true])) (by decide) (by decide)
      (Walk.step (s:=10) (c:=0) (a:=(2,0,[true,true,true])) (by decide) (by decide)
      (Walk.step (s:=2) (c:=0) (a:=(7,0,[true,true,true,true,true,true,true])) (by decide) (by decide)
      p))))
  · exact (Walk.step (s:=0) (c:=0) (a:=(1,0,[false])) (by decide) (by decide)
      (Walk.step (s:=1) (c:=0) (a:=(10,0,[false,false])) (by decide) (by decide)
      (Walk.step (s:=10) (c:=0) (a:=(2,0,[false,false,false])) (by decide) (by decide)
      (Walk.step (s:=2) (c:=0) (a:=(7,0,[false,false,false,true,true,true,false])) (by decide) (by decide)
      p))))

theorem beginTrace (p r : Tree) (n : Nat) :
    sample (Boot.seed p r) (13+n) = opening (leaves p%2) (leaves r%2) ++
      sample (Opening.finish p r) n := by
  have h := physical (Opening.trace p r) n
  rw [show (Opening.dups p r).length=13 by rfl] at h
  rw [h,opening,← Opening.letters,List.map_map]
  rfl

theorem transport (p r : Tree) (n : Nat) {os}
    (h : Walk 7 0 (sample (Opening.finish p r) n) os) :
    Walk 0 0 (sample (Boot.seed p r) (13+n)) (List.replicate 13 0 ++ os) := by
  rw [beginTrace]
  exact first _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h

theorem silence (p r : Tree) (k : Nat) (hk : k ≤ 13) :
    let b := sample (Boot.seed p r) k
    Product.read small 1 b = List.replicate k 0 ∧
    Product.read Product.large 1 b = List.replicate k 0 ∧
    Product.read word 1 b = List.replicate k 0 := by
  have h := prefixes (transport p r 0 (Walk.nil 7 0)) k
  rw [cut,show min (13+0) k = k by omega] at h
  simpa only [List.append_nil,List.take_replicate,show min k 13=k by omega,List.map_replicate,
    show Product.erase 0 = 0 by decide] using h

#print axioms Relay.Witness.physical
#print axioms Relay.Witness.cut
#print axioms Relay.Witness.compose
#print axioms Relay.Witness.arc
#print axioms Relay.Witness.first
#print axioms Relay.Witness.beginTrace
#print axioms Relay.Witness.transport
#print axioms Relay.Witness.silence
end Relay.Witness
