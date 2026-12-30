import F50Trial

/- From local finite-layer obligations to the existing simulation contract.
   The initialization is not an equivalence up to observation. It is an
   actual finite trace starting from the same closed tree for each tape. -/
namespace Fixed50.Simulation
open Bare Bare.Tree Relay Physical Boundaries
open Safety (cursor)
open Trial (Memory)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def At (t : List Line) (s : Config) (x : Tree) :=
  ∃ z l, Memory s z ∧ Beacon.Notes l s.out ∧ Clean.Good x ∧ x = cursor t z l
theorem init (p z : Word) :
    ∃ x, Beacon.Trace 10 (Safety.core (channel p z)) x ∧ At rows (start p z) x := by
  obtain ⟨l,g,e,j⟩ := Safety.beginAt (channel p z)
  exact ⟨_,e,_,l,Trial.init p z,g,j,rfl⟩
variable {s u : Config} {x y : Tree} {a b t : List Line}
theorem active (h : At t s x) : 3 ≤ LeftmostH.ar x := by
  obtain ⟨z,l,_,_,_,rfl⟩ := h
  rw [cursor,LeftmostH.width]
  exact Nat.le_trans (Physical.active t _) (Nat.le_add_right _ _)

structure Laws : Prop where
  reads : Reads
  writes : Writes

variable (p : Laws)
include p

theorem bypass (cut : rows = a ++ b ++ t) (f : ∀ i ∈ b, enabled i s = false)
    (h : At (b++t) s x) : ∃ k y, Beacon.Trace k x y ∧ At t s y := by
  induction b generalizing a x with
  | nil => exact ⟨0,x,.nil _,h⟩
  | cons i b ih =>
    obtain ⟨z,l,k,g,d,rfl⟩ := h
    have pos : rows = a ++ i::(b++t) := by simpa [List.append_assoc] using cut
    obtain ⟨n,j,r,m,o,w⟩ := Trial.miss p.reads p.writes pos k g (f i (by simp))
    obtain ⟨e,u⟩ := Clean.trace d w
    have next : rows = (a++[i]) ++ b ++ t := by simpa [List.append_assoc] using pos
    obtain ⟨_,_,b',h'⟩ := ih next (fun y c => f y (List.mem_cons_of_mem _ c))
      ⟨j,r,m,o,u,rfl⟩
    exact ⟨_,_,e.comp b',h'⟩

theorem one {j} (h : At rows s x) (g : step s = some (j,u)) :
    ∃ n y, 0 < n ∧ Beacon.Trace n x y ∧ At rows u y := by
  obtain ⟨a,i,t,e,es,d,f,k,v,l,_,rfl⟩ := Fixed50.first g
  have b : rows = ([] ++ a) ++ i::t := d
  have r : At (a++i::t) s x := d ▸ h
  obtain ⟨m,y,q,z,w,o,c,j,rfl⟩ := bypass p b f r
  obtain ⟨n,z',l',a',j',c',g'⟩ := Trial.hit p.reads p.writes d o c k v l
  obtain ⟨tr,h'⟩ := Clean.trace j g'
  exact ⟨m+n,_,by omega,q.comp tr,z',l',j',c',h',rfl⟩

theorem loadPrefix {ids} (h : At rows s x) (g : Quiet s ids u) :
    ∃ k y, ids.length ≤ k ∧ Beacon.Trace k x y ∧ At rows u y := by
  induction g generalizing x with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil _,h⟩
  | cons i _ _ _ a _ ih =>
    obtain ⟨n,_,d,q,h'⟩ := one p h a
    obtain ⟨m,_,b,r,k⟩ := ih h'
    exact ⟨n+m,_,by rw [List.length_cons]; omega,q.comp r,k⟩

theorem charged (fileBits z : Word) :
    ∃ k y, 10+(2*fileBits.length+2) ≤ k ∧
      Beacon.Trace k (Safety.core (channel fileBits z)) y ∧ At rows (scan fileBits z) y := by
  obtain ⟨_,e,h⟩ := init fileBits z
  obtain ⟨a,b,_⟩ := loading fileBits z
  obtain ⟨k,y,t,j,v⟩ := loadPrefix p h a
  exact ⟨10+k,y,by omega,e.comp j,v⟩

theorem oldStep {a b : Rows.State} {j} (h : At rows (.run a) x) (e : Rows.step a = some (j,b)) :
    ∃ n y, 0 < n ∧ Beacon.Trace n x y ∧ At rows (.run b) y := by
  apply one p (j:=j) h
  rw [continuation,e]
  rfl
theorem walk {a b : Rows.State} (h : At rows (.run a) x) (g : Rows.Path a b) :
    ∃ k y, Beacon.Trace k x y ∧ At rows (.run b) y := by
  induction g generalizing x with
  | nil => exact ⟨0,x,.nil _,h⟩
  | cons _ e _ ih =>
    obtain ⟨_,_,_,q,h'⟩ := oldStep p h e
    obtain ⟨_,_,r,k⟩ := ih h'
    exact ⟨_,_,q.comp r,k⟩
theorem round {a b} (h : At rows (.run (Rows.embed a)) x) (g : Cycle.Turn false a b) :
    ∃ n y, 2 ≤ n ∧ Beacon.Trace n x y ∧ At rows (.run (Rows.embed b)) y := by
  obtain ⟨_,_,_,i,f,k⟩ := Rows.turn g
  obtain ⟨m,_,t,b,d⟩ := oldStep p h i
  obtain ⟨c,_,e,l,h'⟩ := oldStep p d f
  obtain ⟨j,_,r,w⟩ := walk p h' k
  exact ⟨m+(c+j),_,by omega,b.comp (l.comp r),w⟩

omit p in
theorem disabled {a : Rows.State} (d : a.pc = .stop) (i : Line) (u : i ∈ rows) :
    enabled i (.run a) = false := by
  have b : rows.all (fun r => decide (r.phase ≠ Phase.run .stop)) = true := by decide
  have f := of_decide_eq_true (List.all_eq_true.mp b i u)
  cases v : enabled i (.run a) with
  | false => rfl
  | true => exact (f ((phaseOf v).trans (congrArg Phase.run d))).elim

theorem stop {a : Rows.State} (h : At rows (.run a) x) (d : a.pc = .stop) :
    Beacon.Goal x a.out := by
  have k : rows = ([] ++ rows) ++ [] := by simp
  have endAt : At (rows++[]) (.run a) x := by simpa using h
  obtain ⟨_,_,e,z,l,_,g,_,rfl⟩ := bypass p k (disabled d) endAt
  exact Refine.prepend e (Start.finish .balanced z g)

def realization (p : Laws) (r d : Word) :
    Refine.Realization (Safety.core (channel r d)) (Decision.atRow .scan [] d [] [] r []) where
  rep s x := At rows (.run (Rows.embed s)) x
  init := by
    obtain ⟨k,y,_,e,g⟩ := charged p r d
    exact ⟨k,y,e,g⟩
  active _ _ h := active h
  move _ _ _ h g _ := by
    obtain ⟨n,y,b,e,k⟩ := round p h g
    exact ⟨n,y,by omega,e,k⟩
  stop _ u _ h g d := by
    obtain ⟨_,_,_,e,k⟩ := round p h g
    have t : (Rows.embed u).pc = .stop := by change Rows.label u.p = _; rw [d]; rfl
    exact Refine.prepend e (stop p k t)

theorem source {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) :
    BinaryLift.Source (atInput q M z) (LogProof.Result (M false) (Contract.input q z)) :=
  Boot.source (Refine.source q M [] z (realization p (file q M) z))

#print axioms Fixed50.Simulation.init
#print axioms Fixed50.Simulation.bypass
#print axioms Fixed50.Simulation.one
#print axioms Fixed50.Simulation.charged
#print axioms Fixed50.Simulation.round
#print axioms Fixed50.Simulation.stop
#print axioms Fixed50.Simulation.realization
#print axioms Fixed50.Simulation.source
end Fixed50.Simulation
