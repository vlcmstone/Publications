import F50Imprint

/- Each failed guard runs its real writer and restores its own history.
   A successful guard can call either of the two writers at the fork. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical Boundaries
open Relay.Occurrence (move25 move28 move35 move38 move39)
open Relay.Debris (Cargo bySnap bb)
open Relay.Engine (bridge)
open Relay.Service (add)
open Relay.Fresh (Level)
open Trial (selected issued)
open Safety (metadata)
open Contract (chain)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def side (i : Line) (rest : List Line) (z x : Tree) (b : Bool) :=
  app (selected i) (ready rest z x b)

variable {s u : Config} {i : Line} {x z : Tree} {y : Level}
  {l : List Tree} {a b rest : List Line} {ids : List Nat}

theorem negativePass (row : i ∈ rows) (m : Memory u z) (g : Cargo x)
    (o : Front (side i rest z x false) l ids u.out) :
    ∃ n y, Memory u y ∧
      Passage ids u.out (side i rest z x false) (body rest y) l (n+22) := by
  obtain ⟨r,h,b⟩ := m
  obtain ⟨y,a,n,j⟩ := execute _ _ (Trial.writes Result.verified.writes row) rest false b g
  have p := Safety.prog rest
  have d := (move25 g (bySnap p b.size) a.size).thenDo (move35 b.size a.size p)
  have tag := bb b.size a.size
  have mem : Memory u (bridge z y) :=
    ⟨r,h,b.shift tag ⟨fun _ h => ⟨_,move38 b.size h a.size⟩,
      fun _ h => ⟨_,move39 b.size h a.size⟩⟩⟩
  exact ⟨n,_,mem,passage o (j.thenDo d)⟩

theorem positivePass {j : Action} (row : i ∈ rows) (edge : j ∈ i.edges)
    (onRow : enabled i u = true) (ok : allowed j u = true)
    (m : Memory u z) (g : Cargo x)
    (o : Front (app (writer i.phase j) (ready rest z x true)) l ids (update i j u).out) :
    ∃ n y, Memory (update i j u) y ∧
      Passage ids (update i j u).out (app (writer i.phase j) (ready rest z x true))
        (body rows y) l (n+16) := by
  obtain ⟨r,h,b⟩ := m
  obtain ⟨y,a,n,t⟩ := execute _ _ (Result.verified.writes i row j edge) rest true b g
  have d := move28 g (bySnap (Safety.prog rest) b.size) a.size (Safety.prog rows)
  exact ⟨n,y,⟨_,.write h row onRow edge ok,a⟩,passage o (t.thenDo d)⟩

theorem miss (k : Machine.Eval (selected i) [] [] false (issued i))
    (m : Memory u z) (g : Cargo x)
    (o : Front (side i rest z x false) l ids u.out) :
    ∃ y, Track ids ids (side i rest z x false,l) y ∧ At rest u ids y := by
  obtain ⟨r,h,b⟩ := m
  obtain ⟨y,a,n,j⟩ := execute _ _ k rest false b g
  have p := Safety.prog rest
  have d := (move25 g (bySnap p b.size) a.size).thenDo (move35 b.size a.size p)
  obtain ⟨l',run,f⟩ := visited o (j.thenDo d)
  have tag := bb b.size a.size
  have mem : Memory u (bridge z y) :=
    ⟨r,h,b.shift tag ⟨fun _ h => ⟨_,move38 b.size h a.size⟩,
      fun _ h => ⟨_,move39 b.size h a.size⟩⟩⟩
  exact ⟨_,run,_,l',mem,f,rfl⟩

theorem hit {j : Action} (k : Writes) (row : i ∈ rows) (edge : j ∈ i.edges)
    (onRow : enabled i u = true) (ok : allowed j u = true)
    (m : Memory u z) (g : Cargo x)
    (o : Front (app (writer i.phase j) (ready rest z x true)) l ids (update i j u).out) :
    ∃ y, Track ids ids (app (writer i.phase j) (ready rest z x true),l) y ∧
      At rows (update i j u) ids y := by
  obtain ⟨r,h,b⟩ := m
  obtain ⟨y,a,n,t⟩ := execute _ _ (k i row j edge) rest true b g
  have d := move28 g (bySnap (Safety.prog rest) b.size) a.size (Safety.prog rows)
  obtain ⟨l',run,bound⟩ := visited o (t.thenDo d)
  exact ⟨_,run,y,l',⟨_,.write h row onRow edge ok,a⟩,bound,rfl⟩

theorem issue (g : Front (gate s i rest z x) l ids s.out)
    (m : Memory s z) (f : Debris.Cargo x) (q : 8∉Detach.log (metadata i) (enabled i s) ids) :
    ∃ r, Track ids (Detach.log (metadata i) (enabled i s) ids) (gate s i rest z x,l)
        (side i rest z x (enabled i s),r) ∧
      Front (side i rest z x (enabled i s)) r (Detach.log (metadata i) (enabled i s) ids)
        (Ledger.word (metadata i) (enabled i s) s.out) :=
  print i (Debris.bySnap (Safety.prog rest) m.size).1 f.1 (Safety.prog rows)
    (b:=enabled i s) g q

variable {d0 : Level}
theorem skip (law : Simulation.Laws) (d : rows = a ++ i::rest) (f : enabled i s = false)
    (g : At (i::rest) s ids d0) :
    ∃ y, Track ids ids d0 y ∧ At rest s ids y := by
  obtain ⟨c,z,l,b,r,h,t⟩ := gateAt law.reads d g
  have clear : Detach.log (metadata i) (enabled i s) ids=ids := by simp [Detach.log,f]
  obtain ⟨j,p,q⟩ := issue h r b (by rw [clear];exact h.2.2.2.2)
  rw [clear,f] at p q
  have row : i ∈ rows := by rw [d];simp
  obtain ⟨_,w,a⟩ := miss (Trial.writes law.writes row) r b (l:=j) (rest:=rest) q
  exact ⟨_,t.join (p.join w),a⟩

theorem bypass (law : Simulation.Laws) (d : rows = a ++ b ++ rest) (f : ∀ i ∈ b, enabled i s = false)
    (g : At (b++rest) s ids d0) :
    ∃ y, Track ids ids d0 y ∧ At rest s ids y := by
  induction b generalizing a d0 with
  | nil => exact ⟨_,.refl _ _,g⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++rest) := by simpa [List.append_assoc] using d
    obtain ⟨_,t,q⟩ := skip law pos (f i List.mem_cons_self) g
    have next : rows = (a++[i]) ++ b ++ rest := by simpa [List.append_assoc] using pos
    obtain ⟨_,h,j⟩ := ih next (fun y c => f y (List.mem_cons_of_mem _ c)) q
    exact ⟨_,t.join h,j⟩

theorem commit (law : Simulation.Laws) (d : rows = a ++ i::rest)
    (g : At (i::rest) s ids d0) (f : enabled i s = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e s = true) (clear : 8∉add ids i.tag) :
    ∃ y, Track ids (add ids i.tag) d0 y ∧ At rows (update i e s) (add ids i.tag) y := by
  obtain ⟨c,z,l,b,r,h,t⟩ := gateAt law.reads d g
  obtain ⟨j,p,q⟩ := issue h r b (by rw [f];exact clear)
  rw [f] at p q
  have row : i ∈ rows := by rw [d];simp
  have e' : e ∈ i.edges := by rw [edge];simp
  have a' : selected i = writer i.phase e := by rw [selected,edge]
  rw [side,a'] at p
  rw [Trial.output edge ok,side,a'] at q
  obtain ⟨_,w,a⟩ := hit law.writes row e' f ok r b (ids:=add ids i.tag) (rest:=rest) q
  exact ⟨_,t.join (p.join w),a⟩

theorem one (law : Simulation.Laws) {j} (g : At rows s ids d0) (hd : step s = some (j,u))
    (clear : 8∉add ids j) :
    ∃ y, Track ids (add ids j) d0 y ∧ At rows u (add ids j) y := by
  obtain ⟨a,i,t,e,es,d,f,k,h,o,rfl,rfl⟩ := Fixed50.first hd
  have b : rows = ([] ++ a) ++ i::t := d
  have r : At (a++i::t) s ids d0 := d ▸ g
  obtain ⟨_,p,q⟩ := bypass law b f r
  obtain ⟨_,j,w⟩ := commit law d q k h o clear
  exact ⟨_,p.join j,w⟩

#print axioms Fixed50.Screen.negativePass
#print axioms Fixed50.Screen.positivePass
#print axioms Fixed50.Screen.miss
#print axioms Fixed50.Screen.hit
#print axioms Fixed50.Screen.issue
#print axioms Fixed50.Screen.skip
#print axioms Fixed50.Screen.bypass
#print axioms Fixed50.Screen.commit
#print axioms Fixed50.Screen.one
end Fixed50.Screen
