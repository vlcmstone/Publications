import RelayService

/- Each failed guard preserves both logs. Only a legal first edge can
   restart the cursor. The successful split is refined separately. -/
namespace Relay.Service
open Bare Bare.Tree Compile Rows
open Growth (LargePath)
open Contract (chain)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s u : State} {i : Row} {x y z : Tree}
  {l : List Tree} {a b rest : List Row} {ids : List Nat}

open Debris (gate issue safe reach)

theorem skip (law : Laws v) (d : rows = a ++ i::rest) (f : enabled i s = false)
    (g : At v (i::rest) s ids x) :
    ∃ n y, 0 < n ∧ LargePath 2 n x y ∧ At v rest s ids y := by
  obtain ⟨m,c,z,l,_,b,r,o,h,t⟩ := gateAt d g
  obtain ⟨j,p,q⟩ := issue v s i rest r.size b o h
  have k := safe q h
  rw [f] at p
  unfold Route.carrier at q k
  rw [f] at q k
  have row : i ∈ rows := by rw [d]; simp
  have p' : Detach.Both j ids s.out := by simpa [Detach.log,Ledger.word] using p
  obtain ⟨n,y,pos,w,a⟩ := miss (law.writes i row) r b
    (ids:=ids) (l:=j) (rest:=rest) p' k
  exact ⟨m+(Detach.cost i+n),y,by omega,Drive.comp t (Drive.comp q w),a⟩

theorem bypass (law : Laws v) (d : rows = a ++ b ++ rest) (f : ∀ i ∈ b, enabled i s = false)
    (g : At v (b++rest) s ids x) :
    ∃ n y, LargePath 2 n x y ∧ At v rest s ids y := by
  induction b generalizing a x with
  | nil => exact ⟨0,x,.nil _,g⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++rest) := by simpa [List.append_assoc] using d
    obtain ⟨_,_,_,t,q⟩ := skip law pos (f i List.mem_cons_self) g
    have next : rows = (a++[i]) ++ b ++ rest := by simpa [List.append_assoc] using pos
    obtain ⟨_,_,h,j⟩ := ih next (fun y c => f y (List.mem_cons_of_mem _ c)) q
    exact ⟨_,_,Drive.comp t h,j⟩

def add (ids : List Nat) (j : Nat) := if j ∈ marks then ids++[j] else ids
theorem commit (law : Laws v) (d : rows = a ++ i::rest)
    (g : At v (i::rest) s ids x) (f : enabled i s = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e s = true) :
    ∃ n y, 0 < n ∧ LargePath 2 n x y ∧ At v rows (update i e s) (add ids i.tag) y := by
  obtain ⟨m,c,z,l,_,b,r,o,h,t⟩ := gateAt d g
  obtain ⟨j,p,q⟩ := issue v s i rest r.size b o h
  have k := safe q h
  rw [f] at p
  unfold Route.carrier at q k
  rw [f] at q k
  have row : i ∈ rows := by rw [d]; simp
  have p' : Detach.Both j (add ids i.tag) (update i e s).out := p
  obtain ⟨n,y,pos,w,a⟩ := hit (law.writes i row) (law.next i row _ _ edge) f ok r b
    (rest:=rest) p' k
  exact ⟨m+(Detach.cost i+n),y,by omega,Drive.comp t (Drive.comp q w),a⟩

theorem one (law : Laws v) {j} (g : At v rows s ids x) (hd : step s = some (j,u)) :
    ∃ n y, 0 < n ∧ LargePath 2 n x y ∧ At v rows u (add ids j) y := by
  obtain ⟨a,i,t,e,es,d,f,k,h,o,rfl,rfl⟩ := Rows.first hd
  have b : rows = ([] ++ a) ++ i::t := d
  have r : At v (a++i::t) s ids x := d ▸ g
  obtain ⟨_,_,p,q⟩ := bypass law b f r
  obtain ⟨_,_,pos,j,w⟩ := commit law d q k h o
  exact ⟨_,_,Nat.add_pos_right _ pos,Drive.comp p j,w⟩

inductive Log : State → List Nat → State → Prop where
  | nil (s : State) : Log s [] s
  | cons {s t u : State} {w : List Nat} (i : Nat) : step s = some (i,t) → Log t w u → Log s (i::w) u
theorem recorded (p : Rows.Path s u) : ∃ w, Log s w u := by
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | cons i h _ ih => obtain ⟨_,k⟩ := ih; exact ⟨_,.cons i h k⟩

def keep (w : List Nat) := w.filter (fun j => decide (j ∈ marks))
theorem logPath (law : Laws v) {w} (p : Log s w u) (g : At v rows s ids x) :
    ∃ n y, w.length ≤ n ∧ LargePath 2 n x y ∧ At v rows u (ids++keep w) y := by
  induction p generalizing x ids with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil _,by simpa [keep] using g⟩
  | @cons s t u w i h _ ih =>
    obtain ⟨n,_,pos,q,b⟩ := one law g h
    obtain ⟨m,_,d,k,f⟩ := ih b
    have e : add ids i ++ keep w = ids ++ keep (i::w) := by
      by_cases fr : i ∈ marks <;> simp [add,fr,keep]
    rw [e] at f
    exact ⟨n+m,_,by rw [List.length_cons]; omega,Drive.comp q k,f⟩

theorem walk (law : Laws v) (p : Rows.Path s u) (g : At v rows s ids x) :
    ∃ n y labels, LargePath 2 n x y ∧ At v rows u labels y := by
  obtain ⟨w,d⟩ := recorded p
  obtain ⟨_,_,_,h,j⟩ := logPath law d g
  exact ⟨_,_,_,h,j⟩

#print axioms Relay.Service.skip
#print axioms Relay.Service.bypass
#print axioms Relay.Service.commit
#print axioms Relay.Service.one
#print axioms Relay.Service.logPath
#print axioms Relay.Service.walk
end Relay.Service
