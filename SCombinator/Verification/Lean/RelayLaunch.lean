import RelayBranch

/- The original input and both sides of the simulated tree use the same
   memory invariant. The two outer arguments of startup are left in place. -/
namespace Relay.Service
open Bare Bare.Tree Compile Rows
open Growth (LargePath)
open Contract (chain)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s u : State} {i : Row} {x y z : Tree}
  {l : List Tree} {a b rest : List Row} {ids : List Nat}

open Markers (Detached plain safe)

theorem silentList {r : List Tree} (p : ∀ t ∈ r, plain t) (h : ∀ t ∈ r, safe t) :
    Detached r [] := by
  induction r with
  | nil => exact .nil
  | cons a r ih =>
    exact .admin _ (h _ List.mem_cons_self) (p _ List.mem_cons_self)
      (ih (fun t e => p t (List.mem_cons_of_mem _ e)) (fun t e => h t (List.mem_cons_of_mem _ e)))

theorem plainWaste (p r : Tree) : ∀ t ∈ Start.waste p r, plain t := by
  intro t h
  simp only [Start.waste,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  all_goals intro i e; cases e

def extra (v : Version) (r w : List Bool) :=
  let p := controller v
  let d := Blocks.body v (store v r) w
  [BinaryShell.residue p d,Boot.pad d]

theorem launch (law : Laws v) (r w : List Bool) :
    ∃ y, Free.Path (machine v r w) (chain y (extra v r w)) ∧ At v rows (Local.initial r w) [] y := by
  let p := controller v
  let d := Blocks.body v (store v r) w
  let suf := extra v r w
  have eq : machine v r w=Boot.seed p d := by unfold machine Compile.data;rw [Compile.concat];rfl
  have boot : Free.Path (machine v r w) (chain (BinaryShell.core p d) suf) := by
    rw [eq]
    exact .more (Free.headStep (b:=app (BinaryShell.seed p d) (Boot.pad d)) rfl)
      (.more (Free.headStep (b:=app (BinaryShell.mid p d) (Boot.pad d)) rfl)
      (.more (Free.headStep rfl) (.nil _)))
  have good := Detach.under suf (Markers.Guard.physical v r w boot)
  have f := Start.ten p d
  have k := Debris.safe f good
  obtain ⟨l,h,g⟩ := Debris.initial v r w
  obtain ⟨u,t⟩ := Layers.history law.start law.next h
  obtain ⟨j,n⟩ := Fabric.loaded v r w
  exact ⟨_,boot.trans (Free.under (Debris.reach f) (Free.same suf)),_,_,⟨l,u,t,g⟩,
    ⟨silentList (plainWaste p d) (Debris.fields k),
      Start.quiet p d (Fabric.compiled v rows) j n⟩,k,rfl⟩

def Finished (v : Version) (word : List Bool) (x : Tree) :=
  (∃ z l ids, x=Start.cursor v [] z l ∧ Detach.Both l ids word) ∧
  ∀ y, Free.Path x y → Beacon.On y ∧ Interfaces.stream y=word

theorem finish (h : Detach.Both l ids s.out) :
    Finished v s.out (Start.cursor v [] z l) := by
  refine ⟨⟨_,_,_,rfl,h⟩,?_⟩
  intro y p
  have q : Beacon.Notes (Start.request z::l) s.out :=
    ⟨.admin _ (fun _ g => Start.silent z g) h.2.1,fun e =>
      (List.mem_cons.mp e).elim (fun k => by cases k) h.2.2⟩
  exact ⟨Beacon.remain (l:=Start.request z::l) p,
    (Interfaces.exactRead y).symm.trans (Durable.forever (Beacon.marked q) p)⟩

theorem close (law : Laws v) (g : At v rows s ids x) (q : s.pc = .stop) :
    ∃ y, Free.Path x y ∧ Finished v s.out y := by
  have a : rows = ([] ++ rows) ++ [] := by simp
  have h : At v (rows++[]) s ids x := by simpa using g
  obtain ⟨_,_,f,z,l,_,r,_,rfl⟩ := bypass law a (Rows.stopDisabled q) h
  exact ⟨_,Debris.reach f,finish (s:=s) r⟩

#print axioms Relay.Service.silentList
#print axioms Relay.Service.plainWaste
#print axioms Relay.Service.launch
#print axioms Relay.Service.finish
#print axioms Relay.Service.close
end Relay.Service
