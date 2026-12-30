import F50PriceBound

/- The list of successful tags determines the entire retained logical
   memory, not merely its length. Failed trials retain their old list. -/
namespace Fixed50.ExactMemory
open Bare Bare.Tree Relay Physical Boundaries
open Fixed50.Price (At Journey amount depth wrapped)
open Trial (issued)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def ticket (j : Nat) : List Line → List Tree
  | [] => []
  | i::t => if i.tag=j then issued i else ticket j t

def push (j : Nat) (r : List Tree) := ticket j rows ++ r
def after (r : List Tree) : List Nat → List Tree
  | [] => r
  | j::t => after (push j r) t

variable {s u v : Config} {i : Line} {t : List Line} {x : Tree}
  {r : List Tree} {j : Nat} {ids js : List Nat}

theorem unique (h : i ∈ t) (u : (t.map Line.tag).Nodup) :
    ticket i.tag t = issued i := by
  induction t with
  | nil => contradiction
  | cons k t ih =>
    rw [List.map_cons,List.nodup_cons] at u
    rcases List.mem_cons.mp h with e|e
    · subst k
      simp [ticket]
    · have ne : k.tag ≠ i.tag := fun f => u.1 (List.mem_map.mpr ⟨i,e,f.symm⟩)
      rw [ticket,ite_eq_right ne]
      exact ih e u.2

theorem size (j : Nat) (t : List Line) : (ticket j t).length = Price.lookup j t := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [ticket,Price.lookup]
    by_cases h : i.tag=j <;> simp [h,ih]

theorem width (j : Nat) (r : List Tree) : (push j r).length = Price.added j+r.length := by
  rw [push,List.length_append,size]
  rfl

theorem join (g : Journey s ids u) (h : Journey u js v) : Journey s (ids++js) v := by
  induction g with
  | nil => exact h
  | cons k _ ih => exact .cons k (ih h)

theorem concat (r : List Tree) (ids js : List Nat) :
    after r (ids++js) = after (after r ids) js := by
  induction ids generalizing r with
  | nil => rfl
  | cons j ids ih => exact ih (push j r)

theorem advance (p : Simulation.Laws) (h : At rows s r x) (g : step s = some (j,u)) :
    ∃ k y, 26+28*r.length ≤ k ∧ Beacon.Trace k x y ∧ At rows u (push j r) y := by
  obtain ⟨a,b,t,e,es,d,f,k,v,l,rfl,rfl⟩ := Fixed50.first g
  have pos : rows = ([] ++ a) ++ b::t := d
  have z : At (a++b::t) s r x := d ▸ h
  obtain ⟨m,y,q,z',o,c,j',a',r',rfl⟩ := Price.bypass p pos f z
  obtain ⟨n,y',t',size,hist,st,notes,path⟩ := Price.win p d c j' a' k v l
  obtain ⟨tr,h'⟩ := Clean.trace r' path
  have b' : b ∈ rows := by rw [d];simp
  rw [push,unique b' inventory.2.1]
  exact ⟨m+n,_,by omega,q.comp tr,y',t',hist,st,notes,h',rfl⟩

theorem unfoldRun (p : Simulation.Laws) (g : Journey s ids u) (h : At rows s r x) :
    ∃ k y, amount r.length ids ≤ k ∧ Beacon.Trace k x y ∧ At rows u (after r ids) y := by
  induction g generalizing r x with
  | nil => exact ⟨0,x,by simp [Price.amount,Price.residence],.nil _,h⟩
  | cons a _ ih =>
    obtain ⟨n,y,b,e,z⟩ := advance p h a
    obtain ⟨m,v,c,d,j⟩ := ih z
    rw [width] at c
    exact ⟨n+m,v,by rw [Price.unfoldCost];omega,e.comp d,j⟩

theorem realized {p z : Word} (g : Journey (start p z) ids s) :
    ∃ k y, 13 + amount (depth (channel p z)) ids ≤ k ∧
      Beacon.Trace k (seed (channel p z)) (wrapped (channel p z) y) ∧
      At rows s (after (data (channel p z)) ids) y := by
  obtain ⟨_,a,t⟩ := Price.startAt p z
  obtain ⟨m,y,b,e,u⟩ := unfoldRun Result.verified g t
  rw [Price.initialMass] at b
  have ar := Simulation.active u.forget
  have f := BinaryShell.liftTrace controller (Safety.body (channel p z)) (a.comp e) ar
  have ar' : 3 ≤ LeftmostH.ar (app y (BinaryShell.residue controller (Safety.body (channel p z)))) :=
    Nat.le_trans ar (Nat.le_succ _)
  exact ⟨1+(2+(10+m)),y,by omega,Boot.liftTrace f ar',u⟩

#print axioms Fixed50.ExactMemory.unique
#print axioms Fixed50.ExactMemory.size
#print axioms Fixed50.ExactMemory.width
#print axioms Fixed50.ExactMemory.join
#print axioms Fixed50.ExactMemory.concat
#print axioms Fixed50.ExactMemory.advance
#print axioms Fixed50.ExactMemory.unfoldRun
#print axioms Fixed50.ExactMemory.realized
end Fixed50.ExactMemory
