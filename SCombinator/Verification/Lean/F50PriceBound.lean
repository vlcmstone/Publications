import F50Residence
import F50Result
import F50Constants

/- A bound inside the actual trajectory. No assumed clock, and no
   assertion that arbitrarily chosen reductions have the same cost. -/
namespace Fixed50.Price
open Bare Bare.Tree Relay Physical Boundaries Engine Drive Stacks
open Safety (cursor)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def depth (w : Word) := 375+10*w.length
theorem initialMass (w : Word) : (data w).length=depth w := by
  have g : (digits w).length=10*w.length := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      unfold digits at *
      have w₁ : (Blocks.digit .balanced b).length=10 := Blocks.width .balanced b
      rw [List.flatMap_cons,List.length_append,w₁,ih,List.length_cons]
      omega
  rw [data,List.length_append,List.length_append,g,lengths.1,lengths.2,depth]
  omega

theorem startAt (p z : Word) : ∃ x, Beacon.Trace 10 (Safety.core (channel p z)) x ∧
    At rows (start p z) (data (channel p z)) x := by
  let w := channel p z
  have b := Safety.prog rows
  have g := Safety.loaded w
  have k := Safety.head w
  have m : Stack .right (Orientation.bottom controller) (data w) (Safety.body w) :=
    Machine.load (Stacks.bottom b) (Safety.large w)
  obtain ⟨l,c,t,h⟩ := Safety.beginAt w
  exact ⟨_,t,_,l,.init w (positive p z),m.shift k
    ⟨fun _ a => ⟨_,move7 b g a⟩,fun _ a => ⟨_,move8 b g a⟩⟩,c,h,rfl⟩

def wrapped (w : Word) (y : Tree) :=
  app (app y (BinaryShell.residue controller (Safety.body w))) (Boot.pad (Safety.body w))

theorem actualPrefix {p z : Word} {js : List Nat} {s : Config}
    (j : Journey (start p z) js s) :
    ∃ k y r, 13 + amount (depth (channel p z)) js ≤ k ∧
      Beacon.Trace k (seed (channel p z)) (wrapped (channel p z) y) ∧ At rows s r y := by
  obtain ⟨_,a,t⟩ := startAt p z
  obtain ⟨m,y,r,b,e,u⟩ := duration Result.verified j t
  rw [initialMass] at b
  have ar := Simulation.active u.forget
  have g := BinaryShell.liftTrace controller (Safety.body (channel p z)) (a.comp e) ar
  have ar' : 3 ≤ LeftmostH.ar (app y (BinaryShell.residue controller (Safety.body (channel p z)))) :=
    Nat.le_trans ar (Nat.le_succ _)
  exact ⟨1+(2+(10+m)),y,r,by omega,Boot.liftTrace g ar',u⟩

theorem earliest {p z : Word} {js : List Nat} {s : Config} {i : Nat} {x : Tree}
    (j : Journey (start p z) js s)
    (e : orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x)
    (h : Beacon.On x) :
    13 + amount (depth (channel p z)) js ≤ i := by
  obtain ⟨n,y,_,b,t,_⟩ := actualPrefix j
  have v := e.elim (Beacon.pull _ _ h).mp id
  exact Nat.le_trans b (Nat.le_of_not_gt (fun k => t.before k v h))

theorem quadratic (p z : Word) :
    1120*(p.length*p.length) ≤ amount (depth (channel p z)) (preamble p) := by
  have a := (Fixed50.loading p z).2.1
  have t : 20*p.length ≤ depth (channel p z) := by
    rw [depth,lengthChannel]
    omega
  have g : 2*p.length ≤ (preamble p).length := by omega
  have l := Nat.mul_le_mul g t
  rw [Nat.mul_mul_mul_comm] at l
  have h := Nat.mul_le_mul_left 28 l
  rw [← Nat.mul_assoc] at h
  change 1120*(p.length*p.length) ≤ 28*((preamble p).length*depth (channel p z)) at h
  unfold amount
  rw [Nat.mul_add]
  omega

theorem loadingTime {p z : Word} {i : Nat} {x : Tree}
    (e : orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x)
    (h : Beacon.On x) :
    13 + 1120*(p.length*p.length) ≤ i :=
  Nat.le_trans (Nat.add_le_add_left (quadratic p z) 13)
    (earliest (quiet (Fixed50.loading p z).1) e h)

#print axioms Fixed50.Price.initialMass
#print axioms Fixed50.Price.startAt
#print axioms Fixed50.Price.actualPrefix
#print axioms Fixed50.Price.earliest
#print axioms Fixed50.Price.quadratic
#print axioms Fixed50.Price.loadingTime
end Fixed50.Price
