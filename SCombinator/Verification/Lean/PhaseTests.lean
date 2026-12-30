import Phase
namespace PhaseTests
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi Branch Phase Cycle
set_option maxHeartbeats 6000000
def control (i : Nat) : Bool := i == 1
def test (w : Bits) := Routes60.seed (flag 0) (flag 1)
  (L (w.map Bool.not)) (Branch.R 0 (mask 3 control 0 w.length))
theorem three (b c e : Bool) :
    Strict.stops Strict.A (0,[b,c,e]) ↔ scan 3 control 0 ([b,c,e].map Bool.not) = false := by
  cases b <;> cases c <;> cases e <;> first
    | exact ⟨fun _ => rfl,fun _ => ⟨5,rfl⟩⟩
    | exact ⟨fun h => False.elim (Strict.liveA h),fun h => by contradiction⟩
    | exact ⟨fun ⟨n,h⟩ => by
        cases n with
        | zero => contradiction
        | succ n =>
          rw [Strict.tailRun] at h
          cases n with
          | zero => contradiction
          | succ n =>
            rw [Strict.tailRun] at h
            exact False.elim (Strict.liveA ⟨n+2,by rw [Strict.tailRun,Strict.tailRun]; exact h⟩),
        fun h => by contradiction⟩
theorem outputA (b c e : Bool) (r : W) :
    Hit Serial (target 1) (plug (test [b,c,e]) r) ↔ Strict.stops Strict.A (0,[b,c,e]) := by
  let w := [b,c,e]
  obtain ⟨x,_,g⟩ := Phase.read (yes:=0) (no:=1) (u:=test w) 3 control 0 (w.map Bool.not)
    (by rw [List.length_map]; exact start _ _ _ _)
  obtain ⟨l,path⟩ := g r
  have v := Return47.sound path
  rw [treeSp,treeSp] at v
  have t : Hit Steps (target (if scan 3 control 0 (w.map Bool.not) then 0 else 1)) (plug (test w) r) := ⟨x::l,v⟩
  rw [serialHit (rigid 1),three]
  change _ ↔ scan 3 control 0 (w.map Bool.not) = false
  cases h : scan 3 control 0 (w.map Bool.not) with
  | false => rw [h] at t; exact ⟨fun _ => rfl,fun _ => t⟩
  | true =>
    rw [h] at t
    constructor
    · intro j
      have z := unique ((reflectHit (rigid _)).mpr j) ((reflectHit (rigid _)).mpr t)
      contradiction
    · intro j; contradiction
theorem noMask (p : Nat) (f : Nat → Bool) :
    ¬ ∀ w : Bits, w.length = 4 → (scan p f 0 w = true ↔ Strict.stops Strict.A (0,w)) := by
  intro t
  have h := (t [true,true,true,true] rfl).mpr ⟨11,rfl⟩
  have k : scan p f 0 [false,false,true,true] = true := by
    simp [scan] at h ⊢
    exact h.2.2
  have j := (t _ rfl).mp k
  have g : Strict.stops Strict.A (0,Strict.a) :=
    (stepStop _ _ _).mp ((stepStop _ _ _).mp ((stepStop _ _ _).mp j))
  exact Strict.liveA g
theorem cs (a x : Term) : size (cell a x) = size a + size x + 13 := by
  simp only [cell,delta,t,size]; omega
theorem leftSize (w : Bits) :
    size (cells (L w) (flag 1)) ≤ 72*w.length + size (flag 1) := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    rw [List.length_cons]
    change size (cells (ask b ++ L w) (flag 1)) ≤ _
    have hl : size b0 = 23 := by decide
    have hg : size g0 = 23 := by decide
    cases b <;> simp only [ask,List.cons_append,List.nil_append,cells,cs,hl,hg] <;> omega
theorem rightSize (w : Bits) :
    size (cells (Branch.R 0 w) (flag 0)) ≤ 60*w.length + size (flag 0) := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    rw [List.length_cons]
    have hl : size (loan 0) = 23 := by decide
    have ho : size a0 = 11 := by decide
    change size (cells (slot 0 b ++ Branch.R 0 w) (flag 0)) ≤ _
    cases b <;> simp only [slot,Indexed.os,List.replicate_zero,List.cons_append,List.nil_append,cells,cs,hl,ho] <;> omega
theorem linear (p : Nat) (a : Nat → Bits) (i : Nat) (w : Bits) :
    size (seedP p a i w) ≤ 71 + 132*w.length := by
  have l := leftSize w
  have r := rightSize (key p a i w.length)
  rw [show (key p a i w.length).length = w.length from width _ _ _ _] at r
  have cost : size o + size (flag 1) + size (flag 0) = 59 := by decide
  simp only [seedP,Routes60.seed,plain,t,size]
  omega
#print axioms linear
#print axioms outputA
#print axioms noMask
end PhaseTests
