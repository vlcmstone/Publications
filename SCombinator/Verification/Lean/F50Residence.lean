import F50Winning

/- The list of tags determines all increments of the history along
   the deterministic trajectory, including the first arm at tag 8. -/
namespace Fixed50.Price
open Bare Bare.Tree Relay Physical Boundaries Engine Drive Stacks
open Safety (cursor)
open Trial (issued)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def lookup (j : Nat) : List Line → Nat
  | [] => 0
  | i::r => if i.tag=j then (issued i).length else lookup j r
def added (j : Nat) := lookup j rows
theorem lookupUnique {i : Line} {t : List Line} (h : i ∈ t) (u : (t.map Line.tag).Nodup) :
    lookup i.tag t = (issued i).length := by
  induction t with
  | nil => contradiction
  | cons k t ih =>
    rw [List.map_cons,List.nodup_cons] at u
    rcases List.mem_cons.mp h with e|e
    · subst k
      simp [lookup]
    · have ne : k.tag ≠ i.tag := fun f => u.1 (List.mem_map.mpr ⟨i,e,f.symm⟩)
      rw [lookup,ite_eq_right ne]
      exact ih e u.2
theorem layer {i : Line} (h : i ∈ rows) : added i.tag = (issued i).length :=
  lookupUnique h inventory.2.1

def residence : List Nat → Nat
  | [] => 0
  | i::r => r.length * added i + residence r
def amount (h : Nat) (js : List Nat) :=
  26*js.length + 28*(js.length*h + residence js)
theorem unfoldCost (k i : Nat) (js : List Nat) :
    amount k (i::js)=26+28*k+amount (added i+k) js := by
  simp only [amount,residence,List.length_cons,Nat.succ_mul,Nat.mul_succ,Nat.mul_add]
  omega

variable {s u v : Config} {x : Tree} {i : Nat} {r : List Tree} {js : List Nat}

theorem one (p : Simulation.Laws) (h : At rows s r x) (g : step s = some (i,u)) :
    ∃ (k : Nat) (y : Tree) (w : List Tree), 26+28*r.length ≤ k ∧ w.length=added i+r.length ∧
      Beacon.Trace k x y ∧ At rows u w y := by
  obtain ⟨a,b,t,e,es,d,f,k,v,l,rfl,rfl⟩ := Fixed50.first g
  have pos : rows = ([] ++ a) ++ b::t := d
  have z : At (a++b::t) s r x := d ▸ h
  obtain ⟨m,y,q,z',o,c,j,a',r',rfl⟩ := bypass p pos f z
  obtain ⟨n,y',t',size,hist,st,notes,path⟩ := win p d c j a' k v l
  obtain ⟨tr,h'⟩ := Clean.trace r' path
  have b' : b ∈ rows := by rw [d]; simp
  exact ⟨m+n,_,issued b++r,by omega,by rw [List.length_append,layer b'],q.comp tr,
    y',t',hist,st,notes,h',rfl⟩

inductive Journey : Config → List Nat → Config → Prop where
  | nil (s : Config) : Journey s [] s
  | cons {s u v : Config} {i : Nat} {js : List Nat} :
      step s = some (i,u) → Journey u js v → Journey s (i::js) v
theorem quiet (g : Quiet s js u) : Journey s js u := by
  induction g with
  | nil => exact .nil _
  | cons _ _ _ _ a _ ih => exact .cons a ih

theorem duration (p : Simulation.Laws) (g : Journey s js u) (h : At rows s r x) :
    ∃ k y w, amount r.length js ≤ k ∧ Beacon.Trace k x y ∧ At rows u w y := by
  induction g generalizing r x with
  | nil => exact ⟨0,x,r,by simp [amount,residence],.nil _,h⟩
  | cons a _ ih =>
    obtain ⟨n,y,t,b,l,e,z⟩ := one p h a
    obtain ⟨m,y',w,c,d,j⟩ := ih z
    rw [l] at c
    exact ⟨n+m,y',w,by rw [unfoldCost];omega,e.comp d,j⟩

#print axioms Fixed50.Price.lookupUnique
#print axioms Fixed50.Price.layer
#print axioms Fixed50.Price.unfoldCost
#print axioms Fixed50.Price.one
#print axioms Fixed50.Price.quiet
#print axioms Fixed50.Price.duration
end Fixed50.Price
