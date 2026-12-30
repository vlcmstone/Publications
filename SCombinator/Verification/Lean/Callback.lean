import Transfer
namespace Callback
open Head45 Head45.Term Return47 Routes60 Dir
set_option maxHeartbeats 6000000
def checkpoint (z : Term) := f0 ⬝ (w ⬝ z)
def msg (z v : Term) := d z ⬝ d v
def resume (z x v : Term) := s x ⬝ msg z v
theorem keep (z v : Term) : Pre 8 (checkpoint z ⬝ t v) z (t v) := by intro; exact ⟨_,rfl⟩
theorem request (z v : Term) : Pre 16 (checkpoint z ⬝ d v) v (msg z v) := by intro; exact ⟨_,rfl⟩
theorem guard (z v x h : Term) : Pre 14 (K h x ⬝ msg z v) h (resume z x v) := by
 intro; exact ⟨_,rfl⟩
theorem returnTo (z v x a : Term) : Pre 12 (resume z x v ⬝ t a) z (t a) := by
 intro; exact ⟨_,rfl⟩
theorem forward (z v x : Term) : Via (resume z x v) x :=
 ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
def extend (g : Term) := install o (row g ++ [w,f0])
theorem more (g x : Term) : Pre 21 (extend g ⬝ x) (cell g x) (t (checkpoint (cell g x))) := by
 intro; exact ⟨_,rfl⟩
def stage (g : Term) := install pop (rows (extend g))
theorem trigger (g x y : Term) (h : Via x (checkpoint y)) :
    ∃ z, Go (stage g ⬝ x) (cell g z) (t (checkpoint (cell g z))) ∧ Next z y := by
 let u := K (extend g) x
 have a : Go (stage g ⬝ x) x (d u) := ⟨43,fun _ => ⟨_,rfl⟩⟩
 have b : Go (checkpoint y ⬝ d u) u (msg y u) := ⟨_,request _ _⟩
 have c : Go (u ⬝ msg y u) (extend g) (resume y x u) := ⟨_,guard _ _ _ _⟩
 exact ⟨resume y x u,(((a.thenGo (h.rd u)).thenGo b).thenGo c).thenGo ⟨_,more _ _⟩,
    fun j => ⟨_,returnTo _ _ _ _⟩⟩
end Callback
