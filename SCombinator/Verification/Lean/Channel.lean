import Boundary
namespace Channel
open Head45 Head45.Term Return47 Routes60 Indexed Preserve
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def ask (x : Term) := s (pack (K o x))
def slot (h y : Term) := cell pop (plain h y)
def saved (h y x : Term) := lastArg 85 (slot h y ⬝ ask x)
theorem select (h y x : Term) :
    Pre 85 (slot h y ⬝ ask x) h (t (saved h y x)) := fun _ => ⟨_,rfl⟩
theorem retained (h y x : Term) : Via (saved h y x) x :=
  ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
theorem returns (h y x : Term) : Next (saved h y x) h :=
  fun _ => ⟨30,fun _ => ⟨_,rfl⟩⟩
def entry (h y x : Term) := install (slot h y) (rows o ++ [S,S,T,S]) ⬝ x
theorem direct (h y x : Term) : Pre 99 (entry h y x) h (t (saved h y x)) :=
  fun _ => ⟨_,rfl⟩
def handle (k : Term) (b : Bool) := cell (if b then pay 1 else give 3) k
def output (b : Bool) := if b then [loan 1] else Indexed.os 3
theorem commit (k y x : Term) (b : Bool) :
    ∃ z, Go (entry (handle k b) y x) k (t z) ∧ Next z k ∧
      ∃ w, Via w x ∧ Via z (cells (output b) w) := by
  let v := saved (handle k b) y x
  let w := view k (t v)
  have f : Go (entry (handle k b) y x) (if b then pay 1 else give 3) w :=
    (show Go _ (handle k b) (t v) from ⟨_,direct _ _ _⟩).thenGo ⟨3,fun _ => ⟨_,rfl⟩⟩
  have a : Next w k := Bank49.vt k v
  have j : Via w x := (viewVia k v).chain (retained _ _ _)
  cases b with
  | false =>
    obtain ⟨z,g,bk,via⟩ := Preserve.refill w
    exact ⟨z,(f.thenGo g).thenGo (a z),fun i => (bk i).thenGo (a i),w,j,via⟩
  | true =>
    obtain ⟨z,g,bk,via⟩ := Preserve.post w
    exact ⟨z,(f.thenGo g).thenGo (a z),fun i => (bk i).thenGo (a i),w,j,via⟩
end Channel
namespace Channel
open Head45 Head45.Term Return47 Routes60 Indexed Preserve
theorem commitProgram {q x : Term} {r : Wd} (src : Right q r x) (k y : Term) (b : Bool) :
    ∃ z, Go (entry (handle k b) y x) k (t z) ∧ Next z k ∧ Right q (output b ++ r) z := by
  obtain ⟨z,f,n,w,j,v⟩ := commit k y x b
  exact ⟨z,f,n,passR v (pushR _ (passR j src))⟩
theorem routed {p h y : Term} (route : Via p (slot h y)) (x : Term) :
    ∃ z, Go (p ⬝ ask x) h (t z) ∧ Next z h ∧ Via z x :=
  ⟨_,(route.rs (pack (K o x))).thenGo ⟨_,select h y x⟩,returns h y x,retained h y x⟩
#print axioms commitProgram
#print axioms routed
end Channel
