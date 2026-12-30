import RelayProjectBirth

/- Project the particular prefix certified by the existing open rule.
   The exterior suffix is related in order, even after duplication. -/
namespace Relay.Fresh
open Bare Bare.Tree Free Contract
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Env} {t u a b f x z : Form} {y d e j : Tree} {i n : Nat} {m l : List Nat}
variable {r s : List Tree}

theorem noPrefix (c : clean t=t) (p : takePrefix n t=some u) : clean u=u := by
  induction n generalizing t with
  | zero => cases p;exact c
  | succ n ih =>
    cases t with
    | atom | hole => contradiction
    | pair => exact ih (plain c).2.1 p

theorem append (h : Rel r s) (p : Path y d) : Rel (r++[y]) (s++[d]) := by
  induction h with
  | nil => exact .cons p .nil
  | cons g _ ih => exact .cons g ih

theorem Mirror.extract (h : Mirror v t y) (p : takePrefix n t=some u) (k : alive u=true) :
    ∃ r s d, r.length=n ∧ Rel r s ∧ erase v t=chain (erase v u) r ∧
      y=chain d s ∧ Mirror v u d := by
  induction n generalizing t y with
  | zero => cases p;exact ⟨[],[],_,rfl,.nil,rfl,rfl,h⟩
  | succ n ih =>
    cases t with
    | atom | hole => contradiction
    | pair m f x =>
      cases h with
      | zone c =>
        rw [noLabel (noPrefix (n:=n+1) c p)] at k;contradiction
      | link _ a b =>
        obtain ⟨r,s,d,len,q,g,rfl,z⟩ := ih a p
        refine ⟨r++[erase v x],s++[_],d,by simp [len],append q b.path,?_,?_,z⟩
        · rw [erase,g,← Growth.cat];rfl
        · rw [← Growth.cat];rfl

inductive Rim : Tree → Tree → Prop where
  | keep {a b d t : Tree} : Path a d → Path b t → Rim (app a b) (app d t)

theorem Rim.path (h : Rim y d) : Path y d := by
  cases h with
  | keep a b => exact a.pair b

theorem Mirror.rim (g : Mirror v t y) (k : alive t=true) : Rim (erase v t) y := by
  cases g with
  | zone c => rw [noLabel c] at k; contradiction
  | link _ a b => exact .keep a.path b.path

theorem start (p : clean t=t) (g : Rim (erase v t) y) : Mirror v (mark t) y := by
  cases t with
  | atom => cases g
  | hole => exact .zone rfl g.path
  | pair m a b =>
    rw [erase] at g
    cases g with
    | keep i j => exact .link _ (.zone (plain p).2.1 i) (.zone (plain p).2.2 j)

#print axioms Relay.Fresh.Mirror.extract
#print axioms Relay.Fresh.Mirror.rim
#print axioms Relay.Fresh.start
end Relay.Fresh
