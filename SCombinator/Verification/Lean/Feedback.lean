import ReturnLog
namespace Feedback
open Head45 Head45.Term Return47 Routes60 Indexed Bank49 Preserve
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def guard (zero pos x : Term) := K zero (K pos x)
def branch (scan zero pos : Term) := install scan (rows pos ++ rows zero)
def Safe (zero x : Term) := ∀ y, Via y x → ∃ j, Go (zero ⬝ y) y (t j)
theorem via (zero pos x : Term) : Via (guard zero pos x) x :=
  (kv zero _).chain (kv pos _)
theorem timedChoice (scan zero pos x c h z : Term) (b : Bool) (back : Next x c)
    (probe : Go (scan ⬝ guard zero pos x) (guard zero pos x)
      (if b then rho c h z else t z))
    (safe : Safe zero x) :
    ∃ y n, 12 ≤ n ∧ Pre n (branch scan zero pos ⬝ x) (if b then zero else pos) y ∧
      Next y c ∧ Via y x := by
  have st : Pre 12 (branch scan zero pos ⬝ x) scan (guard zero pos x) :=
    fun _ => ⟨_,rfl⟩
  cases b
  · let arg := H (K pos x) z
    have f : Go (guard zero pos x ⬝ t z) zero arg := ⟨11,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨j,g⟩ := safe arg ((hv _ _).chain (kv _ _))
    have r : Go (arg ⬝ t j) pos (H x j) := ⟨20,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨n,k⟩ := ((probe.thenGo f).thenGo g).thenGo r
    exact ⟨H x j,12+n,by omega,timed st k,fun v => (ht x j v).thenGo (back v),hv _ _⟩
  · let arg := s (K pos x) ⬝ rho c h z
    have f : Go (guard zero pos x ⬝ rho c h z) zero arg := ⟨13,fun _ => ⟨_,rfl⟩⟩
    have va : Via arg (K pos x) :=
      ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,
       fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
    obtain ⟨n,k⟩ := probe.thenGo f
    exact ⟨arg,12+n,by omega,timed st k,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩,va.chain (kv _ _)⟩
theorem choose (scan zero pos x c h z : Term) (b : Bool) (back : Next x c)
    (probe : Go (scan ⬝ guard zero pos x) (guard zero pos x)
      (if b then rho c h z else t z))
    (safe : Safe zero x) :
    ∃ y, Go (branch scan zero pos ⬝ x) (if b then zero else pos) y ∧
      Next y c ∧ Via y x := by
  obtain ⟨y,n,_,g,f⟩ := timedChoice scan zero pos x c h z b back probe safe
  exact ⟨y,⟨n,g⟩,f⟩
#print axioms choose
end Feedback
