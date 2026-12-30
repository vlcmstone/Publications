import RelayOccurrenceService

/- Projection through arbitrary skip lists and through complete rows. -/
/- Specialization of RelayRadiusVisits to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Fresh (Level atLevel Develop Rim Cut cutSteps firstCut crossing)
open Bare Bare.Tree Compile Rows
open SignalPath (Front)
open Service (Laws add keep Log ready arm)
open Contract (chain)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s u : State} {i : Row} {x y : Level} {z : Tree}
  {l : List Tree} {a b rest : List Row} {ids : List Nat}

theorem issue {x : Tree} (g : Front v (Debris.gate v s i rest z x) l ids s.out)
    (m : Storage v s z) (f : Debris.Cargo x) (q : 8∉Detach.log i (enabled i s) ids) :
    ∃ r, Trip ids (Detach.log i (enabled i s) ids) ((Debris.gate v s i rest z x),l)
        ((arm v i rest z x (enabled i s)),r) ∧
      Front v (arm v i rest z x (enabled i s)) r (Detach.log i (enabled i s) ids)
        (Ledger.word i (enabled i s) s.out) :=
  print v i (Debris.bySnap (Stacks.prog v rest) m.size).1 f.1 (Stacks.prog v rows)
    (b:=enabled i s) g q

theorem skip (law : Laws v) (d : rows = a ++ i::rest) (f : enabled i s = false)
    (g : At v (i::rest) s ids x) :
    ∃ y, Trip ids ids x y ∧ At v rest s ids y := by
  obtain ⟨c,z,l,b,r,h,t⟩ := gateAt d g
  have clear : Detach.log i (enabled i s) ids=ids := by simp [Detach.log,f]
  obtain ⟨j,p,q⟩ := issue h r b (by rw [clear];exact h.2.2.2.2)
  rw [clear,f] at p q
  have row : i ∈ rows := by rw [d];simp
  obtain ⟨_,w,a⟩ := miss (law.writes i row) r b (l:=j) (rest:=rest) q
  exact ⟨_,t.join (p.join w),a⟩

theorem bypass (law : Laws v) (d : rows = a ++ b ++ rest) (f : ∀ i ∈ b, enabled i s = false)
    (g : At v (b++rest) s ids x) :
    ∃ y, Trip ids ids x y ∧ At v rest s ids y := by
  induction b generalizing a x with
  | nil => exact ⟨_,.refl _ _,g⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++rest) := by simpa [List.append_assoc] using d
    obtain ⟨_,t,q⟩ := skip law pos (f i List.mem_cons_self) g
    have next : rows = (a++[i]) ++ b ++ rest := by simpa [List.append_assoc] using pos
    obtain ⟨_,h,j⟩ := ih next (fun y c => f y (List.mem_cons_of_mem _ c)) q
    exact ⟨_,t.join h,j⟩

theorem commit (law : Laws v) (d : rows = a ++ i::rest)
    (g : At v (i::rest) s ids x) (f : enabled i s = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e s = true) (clear : 8∉add ids i.tag) :
    ∃ y, Trip ids (add ids i.tag) x y ∧ At v rows (update i e s) (add ids i.tag) y := by
  obtain ⟨c,z,l,b,r,h,t⟩ := gateAt d g
  obtain ⟨j,p,q⟩ := issue h r b (by rw [f];exact clear)
  rw [f] at p q
  have row : i ∈ rows := by rw [d];simp
  obtain ⟨_,w,a⟩ := hit (law.writes i row) (law.next i row _ _ edge) f ok r b
    (ids:=add ids i.tag) (rest:=rest) q
  exact ⟨_,t.join (p.join w),a⟩

theorem one (law : Laws v) {j} (g : At v rows s ids x) (hd : step s = some (j,u))
    (clear : 8∉add ids j) :
    ∃ y, Trip ids (add ids j) x y ∧ At v rows u (add ids j) y := by
  obtain ⟨a,i,t,e,es,d,f,k,h,o,rfl,rfl⟩ := Rows.first hd
  have b : rows = ([] ++ a) ++ i::t := d
  have r : At v (a++i::t) s ids x := d ▸ g
  obtain ⟨_,p,q⟩ := bypass law b f r
  obtain ⟨_,j,w⟩ := commit law d q k h o clear
  exact ⟨_,p.join j,w⟩

theorem logPath (law : Laws v) {w} (p : Log s w u) (g : At v rows s ids x)
    (clear : 8∉ids++keep w) :
    ∃ y, Trip ids (ids++keep w) x y ∧ At v rows u (ids++keep w) y := by
  induction p generalizing x ids with
  | nil => simp only [keep,List.filter_nil,List.append_nil]; exact ⟨_,.refl _ _,g⟩
  | @cons s t u w i h _ ih =>
    have e : add ids i ++ keep w = ids ++ keep (i::w) := by
      by_cases fr : i ∈ marks <;> simp [add,fr,keep]
    rw [← e] at clear ⊢
    obtain ⟨_,q,b⟩ := one law g h (fun u => clear (List.mem_append_left _ u))
    obtain ⟨_,k,f⟩ := ih b clear
    exact ⟨_,q.join k,f⟩

#print axioms Relay.Occurrence.issue
#print axioms Relay.Occurrence.skip
#print axioms Relay.Occurrence.bypass
#print axioms Relay.Occurrence.commit
#print axioms Relay.Occurrence.one
#print axioms Relay.Occurrence.logPath
end Relay.Occurrence
