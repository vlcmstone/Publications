import RelayController
import RelayStart
import RelayTransfer

/- No source transition or acceptance predicate occurs in the local obligations.
   Failures advance the physical cursor, successes restart it. -/
namespace Relay.Local
open Bare Growth Rows Start
open Blocks (Version)
open Compile (layout store rom)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s u w : State} {x y : Tree} {a b t : List Row}

def initial (r d : List Bool) : State := ⟨.scan,[],d,[],[],r,[]⟩
structure Lines (v : Version) where
  bank : State → Tree → Prop
  init : ∀ r d, bank (initial r d) (Start.bank v r d)
  miss : ∀ {s : State} {z l} {a : List Row} {i : Row} {t : List Row}, rows = a ++ i::t → bank s z → Beacon.Notes l s.out →
    enabled i s = false →
    ∃ k z' l', bank s z' ∧ Beacon.Notes l' s.out ∧
      LargePath 2 k (cursor v (i::t) z l) (cursor v t z' l')
  hit : ∀ {s : State} {z l} {a : List Row} {i : Row} {t : List Row} {e es}, rows = a ++ i::t → bank s z → Beacon.Notes l s.out →
    enabled i s = true → i.edges = e::es → allowed e s = true →
    ∃ k z' l', 0 < k ∧ bank (update i e s) z' ∧ Beacon.Notes l' (update i e s).out ∧
      LargePath 2 k (cursor v (i::t) z l) (cursor v rows z' l')

variable (p : Lines v)
def At (t : List Row) (s : State) (x : Tree) :=
  ∃ z l, p.bank s z ∧ Beacon.Notes l s.out ∧ Clean.Good x ∧ x = cursor v t z l

theorem init (r d : List Bool) : ∃ x, Beacon.Trace 10 (Blocks.core v (store v r) d) x ∧
    At p rows (initial r d) x := by
  obtain ⟨l,g,e,j⟩ := beginAt v r d
  exact ⟨_,e,_,l,p.init r d,g,j,rfl⟩
theorem active (h : At p t s x) : 3 ≤ LeftmostH.ar x := by
  obtain ⟨z,l,_,_,_,rfl⟩ := h
  exact Start.active _ _ _ _

/-- Each prefix is handled in its actual position. The trial writer of a
    failed row may change the carrier and the suffix, never the five lists. -/
theorem bypass (cut : rows = a ++ b ++ t) (f : ∀ i ∈ b, enabled i s = false)
    (h : At p (b++t) s x) : ∃ k y, Beacon.Trace k x y ∧ At p t s y := by
  induction b generalizing a x with
  | nil => exact ⟨0,x,.nil _,h⟩
  | cons i b ih =>
    obtain ⟨z,l,k,g,d,rfl⟩ := h
    have pos : rows = a ++ i::(b++t) := by simpa [List.append_assoc] using cut
    obtain ⟨n,j,r,m,o,w⟩ := p.miss pos k g (f i (by simp))
    obtain ⟨e,u⟩ := Clean.trace d w
    have next : rows = (a++[i]) ++ b ++ t := by simpa [List.append_assoc] using pos
    obtain ⟨_,_,b',h'⟩ := ih next (fun y c => f y (List.mem_cons_of_mem _ c))
      ⟨j,r,m,o,u,rfl⟩
    exact ⟨_,_,e.comp b',h'⟩

theorem one {j} (h : At p rows s x) (g : Rows.step s = some (j,u)) :
    ∃ n y, 0 < n ∧ Beacon.Trace n x y ∧ At p rows u y := by
  obtain ⟨a,i,t,e,es,d,f,k,v,l,_,rfl⟩ := Rows.first g
  have b : rows = ([] ++ a) ++ i::t := d
  have r : At p (a++i::t) s x := d ▸ h
  obtain ⟨m,y,q,z,w,o,c,j,rfl⟩ := bypass p b f r
  obtain ⟨n,z',l',a',j',c',g'⟩ := p.hit d o c k v l
  obtain ⟨tr,h'⟩ := Clean.trace j g'
  exact ⟨m+n,_,by omega,q.comp tr,z',l',j',c',h',rfl⟩

theorem walk (h : At p rows s x) (g : Rows.Path s u) :
    ∃ k y, Beacon.Trace k x y ∧ At p rows u y := by
  induction g generalizing x with
  | nil => exact ⟨0,x,.nil _,h⟩
  | cons _ e _ ih =>
    obtain ⟨_,_,_,q,h'⟩ := one p h e
    obtain ⟨_,_,r,k⟩ := ih h'
    exact ⟨_,_,q.comp r,k⟩

theorem round {s u} (h : At p rows (embed s) x) (g : Cycle.Turn false s u) :
    ∃ n y, 2 ≤ n ∧ Beacon.Trace n x y ∧ At p rows (embed u) y := by
  obtain ⟨_,_,_,i,f,k⟩ := Rows.turn g
  obtain ⟨a,_,t,b,d⟩ := one p h i
  obtain ⟨c,_,e,l,m⟩ := one p d f
  obtain ⟨j,_,r,w⟩ := walk p m k
  exact ⟨a+(c+j),_,by omega,b.comp (l.comp r),w⟩
theorem stop (h : At p rows s x) (d : s.pc = .stop) : Beacon.Goal x s.out := by
  have k : rows = ([] ++ rows) ++ [] := by simp
  have endAt : At p (rows++[]) s x := by simpa using h
  obtain ⟨_,_,e,z,l,_,g,_,rfl⟩ := bypass p k (stopDisabled d) endAt
  exact Refine.prepend e (Start.finish v z g)

/-- Concrete witness for any ROM and raw tape once the local laws hold. -/
def realization (p : Lines v) (r d : List Bool) :
    Refine.Realization (Blocks.core v (store v r) d)
      (Decision.atRow .scan [] d [] [] r []) where
  rep s x := At p rows (embed s) x
  init := by
    obtain ⟨x,e,g⟩ := init p r d
    exact ⟨10,x,e,g⟩
  active _ _ h := active p h
  move _ _ _ h g _ := by
    obtain ⟨n,y,b,e,k⟩ := round p h g
    exact ⟨n,y,by omega,e,k⟩
  stop _ u _ h g d := by
    obtain ⟨_,_,_,e,k⟩ := round p h g
    have t : (embed u).pc = .stop := by change label u.p = _; rw [d]; rfl
    exact Refine.prepend e (stop p k t)

include p in
theorem realize : Transfer.Realizes v (layout v) := by
  intro n T q x
  exact ⟨realization p (rom T q) x⟩
include p in
theorem simulates : Transfer.SimulatesWith v (layout v) :=
  Transfer.transfer (realize p)
theorem relay (m : Lines .relay) : Standard.Simulates (layout .relay) :=
  simulates m
theorem balanced (m : Lines .balanced) : Transfer.SimulatesWith .balanced (layout .balanced) :=
  simulates m
include p in
theorem equivalence (f : Standard.Words →. Standard.Words) :
    Partrec f ↔ Transfer.implements v (layout v) f :=
  Transfer.equivalence (simulates p) f

#print axioms Relay.Local.init
#print axioms Relay.Local.bypass
#print axioms Relay.Local.one
#print axioms Relay.Local.walk
#print axioms Relay.Local.round
#print axioms Relay.Local.stop
#print axioms Relay.Local.realization
#print axioms Relay.Local.realize
#print axioms Relay.Local.simulates
#print axioms Relay.Local.relay
#print axioms Relay.Local.balanced
#print axioms Relay.Local.equivalence
end Relay.Local
