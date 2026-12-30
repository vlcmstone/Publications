import F50Protocol
import F50Residence

/- A scan is charged for all failed guards and for the selected writer.
   Amount is the former bound on successful questions alone. -/
namespace Fixed50.TurnCost
open Bare Relay Physical
open Fixed50.Protocol (At)
open Fixed50.Future (Silent)
open Fixed50.Price (amount Journey added)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def waste (a : List Line) := (a.map Potential.miss).sum
def search (j : Nat) : List Line → Nat
  | [] => 0
  | i::t => if i.tag=j then Potential.extra i else Potential.miss i + search j t
def extra (j : Nat) := search j rows
def overhead (js : List Nat) := (js.map extra).sum
variable {s u : Config} {i : Line} {a b t : List Line} {j : Nat}
  {x : Tree} {r : List Tree} {js : List Nat}

theorem point (h : ((a ++ i::t).map Line.tag).Nodup) :
    search i.tag (a ++ i::t) = waste a + Potential.extra i := by
  induction a with
  | nil => simp [waste,search]
  | cons k a ih =>
    rw [List.cons_append,List.map_cons,List.nodup_cons] at h
    have ne : k.tag ≠ i.tag := fun f => h.1 (List.mem_map.mpr ⟨i,by simp,f.symm⟩)
    rw [List.cons_append,search,ite_eq_right ne,ih h.2]
    simp [waste,Nat.add_assoc]

theorem found (d : rows = a ++ i::t) : extra i.tag = waste a + Potential.extra i := by
  rw [extra,d]
  exact point (by rw [← d];exact inventory.2.1)

theorem skip (cut : rows = a ++ b ++ t) (g : Silent s a) (f : Silent s b)
    (h : At (b++t) s r x) :
    ∃ n y, waste b ≤ n ∧ Beacon.Trace n x y ∧ At t s r y := by
  induction b generalizing a x with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil _,h⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++t) := by simpa [List.append_assoc] using cut
    have off := f i (by simp)
    obtain ⟨n,_,p,tr,v⟩ := Protocol.line pos g h (.miss off)
    have next : rows = (a++[i]) ++ b ++ t := by simpa [List.append_assoc] using pos
    have before : Silent s (a++[i]) := by
      intro j m
      rcases List.mem_append.mp m with u|u
      · exact g j u
      · exact (List.mem_singleton.mp u).symm ▸ off
    obtain ⟨m,y,k,w,u⟩ := ih next before (fun j e => f j (List.mem_cons_of_mem _ e)) v
    exact ⟨n+m,y,by simpa [waste] using Nat.add_le_add p k,tr.comp w,u⟩

theorem advance (h : At rows s r x) (g : step s = some (j,u)) :
    ∃ (n : Nat) (y : Tree) (w : List Tree), 26 + 28*r.length + extra j ≤ n ∧
      w.length = added j+r.length ∧ Beacon.Trace n x y ∧ At rows u w y := by
  obtain ⟨a,b,t,e,es,d,f,k,v,l,rfl,rfl⟩ := Fixed50.first g
  have pos : rows = ([] ++ a) ++ b::t := d
  have z : At (a ++ b::t) s r x := d ▸ h
  obtain ⟨m,_,p,tr,atRow⟩ := skip pos (fun _ q => by cases q) f z
  obtain ⟨n,y,q,w,c⟩ := Protocol.line d f atRow (.hit k v l)
  have mem : b ∈ rows := by rw [d];simp
  exact ⟨m+n,y,Trial.issued b++r,by rw [found d];omega,
    by rw [List.length_append,Price.layer mem],tr.comp w,c⟩

theorem duration (g : Journey s js u) (h : At rows s r x) :
    ∃ n y w, amount r.length js + overhead js ≤ n ∧ Beacon.Trace n x y ∧ At rows u w y := by
  induction g generalizing r x with
  | nil => exact ⟨0,x,r,by simp [amount,Price.residence,overhead],.nil _,h⟩
  | cons a _ ih =>
    obtain ⟨n,y,t,b,l,e,z⟩ := advance h a
    obtain ⟨m,v,w,c,d,j⟩ := ih z
    rw [l] at c
    refine ⟨n+m,v,w,?_,e.comp d,j⟩
    rw [Price.unfoldCost]
    simp only [overhead,List.map_cons,List.sum_cons] at c ⊢
    omega

theorem terminal {a : Rows.State} (h : At rows (.run a) r x) (g : a.pc = .stop) :
    ∃ n y, waste rows ≤ n ∧ Beacon.Trace n x y ∧ Beacon.Goal y a.out := by
  have k : rows = ([] ++ rows) ++ [] := by simp
  have v : At (rows++[]) (.run a) r x := by simpa using h
  obtain ⟨n,y,p,tr,z,l,_,_,log,_,rfl⟩ :=
    skip k (fun _ e => by cases e) (Simulation.disabled g) v
  exact ⟨n,_,p,tr,Start.finish .balanced z log⟩

#print axioms Fixed50.TurnCost.point
#print axioms Fixed50.TurnCost.found
#print axioms Fixed50.TurnCost.skip
#print axioms Fixed50.TurnCost.advance
#print axioms Fixed50.TurnCost.duration
#print axioms Fixed50.TurnCost.terminal
end Fixed50.TurnCost
