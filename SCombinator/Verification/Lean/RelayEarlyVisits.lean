import RelayClarity

/- Same physical printing rules as RelayPrinting, carrying the stronger
   invariant through every writer, including the second writer on miss. -/
namespace Relay.Early
open SignalPath (Front retainCall)
open Bare Bare.Tree Compile Engine
open Drive (Big)
open Stacks (extend)
open Detach (carry Both safeCarry)
open _root_.Relay.Ledger (selected response word marked)
open Contract (chain)
open Rows (Row)
open Blocks (Version)
open Markers (Detached safe)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {l : List Tree} {a d : List Nat} {w o : List Bool}
  {h c y p x : Tree} {b : Bool}

theorem detach (f : Big c) (g : Front v (S ⊛ h ⊛ y ⊛ c) l a w)
    (r : Both ((y ⊛ c)::l) d o) (inc : a <+: d) (k : 8∉d) :
    Tour a d (chain (S ⊛ h ⊛ y ⊛ c) l) (chain (h ⊛ c) ((y ⊛ c)::l)) ∧
    Front v (h ⊛ c) ((y ⊛ c)::l) d o := by
  have t := Detach.pay h y f l
  have j := Debris.safe t g.2.1
  have h' := (Clean.trace g.2.2.1 t).2
  refine ⟨?_,retainCall g.1,j,h',r,k⟩
  cases t with
  | go a b t =>
    cases t
    exact .go a inc (hide g b) (.nil _ _)

theorem output (i : Row) (h : Tree)
    (f : Big (carry y p x b)) (s : safe (carry y p x b))
    (g : Front v (stamp i h ⊛ carry y p x b) l a w) :
    ∃ r, Tour a a (chain (stamp i h ⊛ carry y p x b) l)
        (chain (marked i h ⊛ carry y p x b) r) ∧
      Front v (marked i h ⊛ carry y p x b) r a (word i b w) := by
  cases t : i.note with
  | none =>
    have e : stamp i h = marked i h := by simp [stamp,marked,t]
    have o : word i b w = w := by cases b <;> simp [word,t]
    rw [e] at g
    rw [e,o]
    exact ⟨_,.nil _ _,g⟩
  | some z =>
    have e : stamp i h = S ⊛ marked i h ⊛ Lock.tag z := by simp [stamp,marked,t]
    rw [e] at g ⊢
    have r := g.2.2.2.1
    have k : Beacon.Notes (Lock.note z (carry y p x b)::l) (word i b w) := by
      cases b
      · exact .skip z y x r.2
      · rw [word,t];exact .live z y p x r.2
    exact ⟨_,detach f g ⟨.admin _ (Markers.Build.appOK (Markers.Build.tag z) (safeCarry s) f.2).1
      (Placement.tag (V:=.relay) z).2.2 r.1,k⟩ (List.prefix_refl _) g.2.2.2.2⟩

theorem label (i : Row) (h : Tree) (f : Big (carry y p x b))
    (g : Front v (marked i h ⊛ carry y p x b) l a w) (ok : 8∉Detach.log i b a) :
    ∃ r, Tour a (Detach.log i b a) (chain (marked i h ⊛ carry y p x b) l)
        (chain (h ⊛ carry y p x b) r) ∧ Front v (h ⊛ carry y p x b) r (Detach.log i b a) w := by
  unfold marked at g ⊢
  unfold Detach.log at ok ⊢
  by_cases e : i.tag ∈ marks
  · simp only [e,ite_true] at g ok ⊢
    have r := g.2.2.2.1
    have k : Detached (Boot.tail i.tag (carry y p x b)::l)
        (bif b then a++[i.tag] else a) := by
      cases b
      · exact .skip i.tag y x r.1
      · exact .live i.tag y p x e r.1
    have u : a <+: (bif b then a++[i.tag] else a) := by
      cases b; exact List.prefix_refl _; exact ⟨_,rfl⟩
    exact ⟨_,detach f g ⟨k,.admin _ (extend (Well.mark _) f).1.1 r.2⟩ u ok⟩
  · simp only [e,ite_false] at g ⊢
    exact ⟨_,.nil _ _,g⟩

theorem branch (v : Version) (i : Row)
    (f : Big (carry y p x b)) (s : safe (carry y p x b))
    (g : Front v (pen v i ⊛ carry y p x b) l a w) :
    ∃ r, Tour a a (chain (pen v i ⊛ carry y p x b) l)
        (chain (selected v i ⊛ carry y p x b) r) ∧
      Front v (selected v i ⊛ carry y p x b) r a w := by
  unfold pen at g ⊢
  unfold selected
  cases e : i.edges with
  | nil => rw [e] at g;exact ⟨_,.nil _ _,g⟩
  | cons u es =>
    rw [e] at g
    cases es with
    | nil => exact ⟨_,.nil _ _,g⟩
    | cons j js =>
      have k := Markers.Build.appOK (Markers.Guard.write v i.pc j) (safeCarry s) f.2
      have r := g.2.2.2.1
      exact ⟨_,detach f g ⟨.admin _ k.1 (Origin.write (V:=v) v i.pc j).2.2 r.1,
        .admin _ (extend (Fabric.write v i.pc j) f).1.1 r.2⟩ (List.prefix_refl _) g.2.2.2.2⟩

theorem print (v : Version) (i : Row) (u : Big y) (t : Big x) (q : Big p)
    (g : Front v (stamp i (pen v i) ⊛ carry y p x b) l a w)
    (ok : 8∉Detach.log i b a) :
    ∃ r, Tour a (Detach.log i b a) (chain (stamp i (pen v i) ⊛ carry y p x b) l)
      (chain (selected v i ⊛ carry y p x b) r) ∧
      Front v (selected v i ⊛ carry y p x b) r (Detach.log i b a) (word i b w) := by
  have f : Big (carry y p x b) := Stacks.bret u (Ledger.rhs t q b)
  have s := (Detach.under l g.2.1).2.1
  obtain ⟨_,j,h⟩ := output i (pen v i) f s g
  obtain ⟨_,k,d⟩ := label i (pen v i) f h ok
  obtain ⟨r,z,m⟩ := branch v i f s d
  exact ⟨r,j.join (k.join z),m⟩

#print axioms Relay.Early.detach
#print axioms Relay.Early.output
#print axioms Relay.Early.label
#print axioms Relay.Early.branch
#print axioms Relay.Early.print
end Relay.Early

namespace Relay.Early
open SignalPath (Front Memory At resolve execute)
open Bare Bare.Tree Compile Rows Veil
open Debris (Cargo bySnap bret bk bb gate)
open Drive (Big)
open Service (ready arm Writer)
open Bank (Writes addition)
open Engine (t d e K Y ret bridge)
open Stacks (prog)
open Layers (Correct Layer)
open _root_.Relay.Ledger (selected response word broadStamp rhs)
open _root_.Relay.Route (broadQ carrier)
open Blocks (Version)
open Growth (LargePath)
open Contract (chain)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {u : State} {i : Row} {z x y q h : Tree}
  {l r : List Tree} {a rest : List Row} {ids : List Nat}

theorem gateAt (d : rows = a ++ i::rest) (g : At v (i::rest) u ids y) :
    ∃ x z l, Cargo x ∧ SignalPath.Memory v u z ∧ Front v (gate v u i rest z x) l ids u.out ∧
      Tour ids ids y (chain (gate v u i rest z x) l) := by
  obtain ⟨z,l,m,o,rfl⟩ := g
  obtain ⟨_,x,_,b,k⟩ := SignalPath.resolve d m
  obtain ⟨r,t,p⟩ := serve o k
  exact ⟨x,z,r,b,m,p,t⟩

theorem miss (k : Writer v i) (m : SignalPath.Memory v u z) (g : Cargo x)
    (o : Front v (arm v i rest z x false) l ids u.out) :
    ∃ y, Tour ids ids (chain (arm v i rest z x false) l) y ∧ At v rest u ids y := by
  obtain ⟨r,h,c,b⟩ := m
  obtain ⟨y,a,n,j⟩ := SignalPath.execute k rest false b g
  have p := prog v rest
  have d := (move25 g (bySnap p b.size) a.size).thenDo (move35 b.size a.size p)
  obtain ⟨l',run,f⟩ := serve o (j.thenDo d)
  have tag := bb b.size a.size
  have mem : SignalPath.Memory v u (bridge z y) :=
    ⟨r,h,c,b.shift tag ⟨fun _ h => ⟨_,move38 b.size h a.size⟩,
      fun _ h => ⟨_,move39 b.size h a.size⟩⟩⟩
  exact ⟨_,run,_,l',mem,f,rfl⟩

theorem hit {j : Action} (k : Writer v i) (f : Layer v i j)
    (onRow : enabled i u = true) (ok : allowed j u = true)
    (m : SignalPath.Memory v u z) (g : Cargo x) (o : Front v (arm v i rest z x true) l ids (update i j u).out) :
    ∃ y, Tour ids ids (chain (arm v i rest z x true) l) y ∧
      At v rows (update i j u) ids y := by
  obtain ⟨r,h,_,b⟩ := m
  obtain ⟨y,a,n,t⟩ := SignalPath.execute k rest true b g
  have d := move28 g (bySnap (prog v rest) b.size) a.size (prog v rows)
  obtain ⟨l',run,bound⟩ := serve o (t.thenDo d)
  obtain ⟨store,c⟩ := Layers.propagate h onRow ok f
  exact ⟨_,run,y,l',⟨_,store,c,a⟩,bound,rfl⟩

#print axioms Relay.Early.gateAt
#print axioms Relay.Early.miss
#print axioms Relay.Early.hit
end Relay.Early

namespace Relay.Early
open SignalPath (Front At Memory)
open Bare Bare.Tree Compile Rows
open Service (Laws add keep Log ready arm)
open Contract (chain)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s u : State} {i : Row} {x y z : Tree}
  {l : List Tree} {a b rest : List Row} {ids : List Nat}

theorem issue (g : Front v (Debris.gate v s i rest z x) l ids s.out)
    (m : SignalPath.Memory v s z) (f : Debris.Cargo x) (q : 8∉Detach.log i (enabled i s) ids) :
    ∃ r, Tour ids (Detach.log i (enabled i s) ids) (chain (Debris.gate v s i rest z x) l)
        (chain (arm v i rest z x (enabled i s)) r) ∧
      Front v (arm v i rest z x (enabled i s)) r (Detach.log i (enabled i s) ids)
        (Ledger.word i (enabled i s) s.out) :=
  print v i (Debris.bySnap (Stacks.prog v rest) m.size).1 f.1 (Stacks.prog v rows)
    (b:=enabled i s) g q

theorem skip (law : Laws v) (d : rows = a ++ i::rest) (f : enabled i s = false)
    (g : At v (i::rest) s ids x) :
    ∃ y, Tour ids ids x y ∧ At v rest s ids y := by
  obtain ⟨c,z,l,b,r,h,t⟩ := gateAt d g
  have clear : Detach.log i (enabled i s) ids=ids := by simp [Detach.log,f]
  obtain ⟨j,p,q⟩ := issue h r b (by rw [clear];exact h.2.2.2.2)
  rw [clear,f] at p q
  have row : i ∈ rows := by rw [d];simp
  obtain ⟨_,w,a⟩ := miss (law.writes i row) r b (l:=j) (rest:=rest) q
  exact ⟨_,t.join (p.join w),a⟩

theorem bypass (law : Laws v) (d : rows = a ++ b ++ rest) (f : ∀ i ∈ b, enabled i s = false)
    (g : At v (b++rest) s ids x) :
    ∃ y, Tour ids ids x y ∧ At v rest s ids y := by
  induction b generalizing a x with
  | nil => exact ⟨_,.nil _ _,g⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++rest) := by simpa [List.append_assoc] using d
    obtain ⟨_,t,q⟩ := skip law pos (f i List.mem_cons_self) g
    have next : rows = (a++[i]) ++ b ++ rest := by simpa [List.append_assoc] using pos
    obtain ⟨_,h,j⟩ := ih next (fun y c => f y (List.mem_cons_of_mem _ c)) q
    exact ⟨_,t.join h,j⟩

theorem commit (law : Laws v) (d : rows = a ++ i::rest)
    (g : At v (i::rest) s ids x) (f : enabled i s = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e s = true) (clear : 8∉add ids i.tag) :
    ∃ y, Tour ids (add ids i.tag) x y ∧ At v rows (update i e s) (add ids i.tag) y := by
  obtain ⟨c,z,l,b,r,h,t⟩ := gateAt d g
  obtain ⟨j,p,q⟩ := issue h r b (by rw [f];exact clear)
  rw [f] at p q
  have row : i ∈ rows := by rw [d];simp
  obtain ⟨_,w,a⟩ := hit (law.writes i row) (law.next i row _ _ edge) f ok r b
    (ids:=add ids i.tag) (rest:=rest) q
  exact ⟨_,t.join (p.join w),a⟩

theorem one (law : Laws v) {j} (g : At v rows s ids x) (hd : step s = some (j,u))
    (clear : 8∉add ids j) :
    ∃ y, Tour ids (add ids j) x y ∧ At v rows u (add ids j) y := by
  obtain ⟨a,i,t,e,es,d,f,k,h,o,rfl,rfl⟩ := Rows.first hd
  have b : rows = ([] ++ a) ++ i::t := d
  have r : At v (a++i::t) s ids x := d ▸ g
  obtain ⟨_,p,q⟩ := bypass law b f r
  obtain ⟨_,j,w⟩ := commit law d q k h o clear
  exact ⟨_,p.join j,w⟩

theorem logPath (law : Laws v) {w} (p : Log s w u) (g : At v rows s ids x)
    (clear : 8∉ids++keep w) :
    ∃ y, Tour ids (ids++keep w) x y ∧ At v rows u (ids++keep w) y := by
  induction p generalizing x ids with
  | nil => simp only [keep,List.filter_nil,List.append_nil]; exact ⟨_,.nil _ _,g⟩
  | @cons s t u w i h _ ih =>
    have e : add ids i ++ keep w = ids ++ keep (i::w) := by
      by_cases fr : i ∈ marks <;> simp [add,fr,keep]
    rw [← e] at clear ⊢
    obtain ⟨_,q,b⟩ := one law g h (fun u => clear (List.mem_append_left _ u))
    obtain ⟨_,k,f⟩ := ih b clear
    exact ⟨_,q.join k,f⟩

#print axioms Relay.Early.issue
#print axioms Relay.Early.skip
#print axioms Relay.Early.bypass
#print axioms Relay.Early.commit
#print axioms Relay.Early.one
#print axioms Relay.Early.logPath
end Relay.Early
