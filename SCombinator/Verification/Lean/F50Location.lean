import F50Sites
import RelayTaggedSearch

/- Adapt the single owner-dependent part of TaggedSearch to Backwards.Kept.
   The operators of the occurrence reader are those of S0. -/
namespace Fixed50.Location
open Bare Bare.Tree Contract Free Relay.Tagged Relay.Tagged.Term
open Relay.Markers (note)
open Relay.Early (Clear Opened Seek Mount Good)
open Relay.Look (arms scan)
open Relay.Fibre (Live)
open Relay.Occurrence (Region)
open Fixed50.Backwards (Kept)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {r x y z a b t f g : Tree} {d : Term} {l s : List Tree} {k : Nat}
  {P : Tree → Prop}

theorem anchorKept (h : Kept (chain x l)) : Kept x := by
  induction l generalizing x with
  | nil => exact h
  | cons a l ih => exact (ih (x:=app x a) h).left

theorem newField (h : Kept (app (app (app S f) g) x)) (e : Silent l)
    (u : Acceptable (chain (app (app f x) (app g x)) l)) :
    note (app g x)≠some 8 := by
  intro k
  have i := Backwards.freshly h k
  have q : Relay.Look.scan (chain (app (app f x) (app g x)) l)=(Relay.Markers.read l,some (app f x)) := by
    rw [along e,Relay.Look.scan,k]
    simp
  rcases u with j|⟨a,b,t⟩
  · rw [q] at j;contradiction
  · simp [q,arms,i] at t

theorem stepGuard {t : Term} (g : Inside r d) (p : Kept (erase d)) (h : Clear (erase d))
    (e : Relay.Tagged.step d=some t) (u : Acceptable (erase t)) : Relay.Tagged.Guard r t := by
  have col : chain S ((stack d).map erase)=erase d := by
    rw [columns]
    exact Contract.build (erase d) []
  unfold Relay.Tagged.step at e
  unfold Inside at g
  generalize stack d=l at col g e
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil => contradiction
    | cons b l =>
      cases l with
      | nil => contradiction
      | cons x s =>
        cases e
        change chain (app (app (app S (erase a)) (erase b)) (erase x)) (s.map erase)=_ at col
        rw [← col] at p h
        obtain ⟨c,w⟩ := noneAlong h.1
        have k := (Relay.Early.missing c).2
        rw [value] at u
        have v' : note (app (erase b) (erase x))≠some 8 :=
          Fixed50.Location.newField (anchorKept p) w u
        have ga := g a (by simp)
        have gb := g b (by simp)
        have gx := g x (by simp)
        have j : Relay.Tagged.Guard r (fresh (fresh a x) (fresh b x)) :=
          ⟨⟨ga,gx,k⟩,⟨gb,gx,k⟩,v'⟩
        exact j.chain (fun t m => g t (by simp [m])) w


theorem histGuard {t : Term} (h : History r k t) (v' : Kept r) (p : 0<k)
    (u : Acceptable (erase t)) : Relay.Tagged.Guard r t := by
  induction h with
  | init => omega
  | @next k d t f a e ih =>
    apply Fixed50.Location.stepGuard _ (v'.down f.path) a e u
    cases k with
    | zero => cases f;exact Relay.Tagged.start _
    | succ k => exact (ih (by omega) (.inl a.1)).inner


theorem reached (e : History x k d) (q : Kept x) (g : Clear x)
    (m : Opened (erase d)) (b : k≤19) : Find x (erase d) := by
  have p : 0<k := by
    cases k with
    | zero =>
      cases e
      exact (Relay.Early.Ready.stop (.inr (.inl m)) g).elim
    | succ k => omega
  have j := histGuard e q p (.inr m)
  have f : Opened (anchor d) := by rw [Opened,hidden j] at m;exact m
  rw [boundary]
  exact .resume p b e j.head ⟨j.off,.inl f⟩ (.direct f)

theorem arrived (e : History x k d) (q : Kept x) (p : 0<k)
    (s : Seek (erase d) y) (m : Opened y) :
    Relay.Tagged.Guard x d := by
  apply histGuard e q p
  cases s with
  | stop => exact .inr m
  | more a => exact .inl a.1

theorem anchoredStep (e : History x k d) (q : Kept x) (p : 0<k)
    (s : Seek (erase d) y) (m : Opened y) (g : Live (anchor d)) :
    Kept (anchor d) ∧ Allowed (anchor d) (tail d) ∧
    ∃ t, Seek (anchor d) t ∧ Opened t ∧ y=chain t (tail d) := by
  have h := Fixed50.Location.arrived e q p s m
  have z := q.down e.path
  rw [boundary] at z s
  exact ⟨anchorKept z,recoverSeek s m h.off g⟩


theorem discovery (h : Region P z) (m : Mount y a b s)
    (d : Path z (chain x l)) (live : Live x) (q : Kept x)
    (g : Good (chain x l)) (u : Seek (chain x l) y)
    (w : Seek x t) (o : Opened t) (a' : Allowed x l) (k' : sizeOf x<k) :
    Find x t := by
  induction k generalizing x t l with
  | zero => omega
  | succ k ih =>
    by_cases c : Clear x
    · have off := a'.2.resolve_left (fun f => Relay.Early.Ready.stop (.inr (.inl f)) c)
      have v' : Clear (chain x l) := by
        refine ⟨by rw [along a'.1];exact c.1,?_⟩
        rw [on _ _ (by have := live.wide;omega)]
        exact fun f => f.elim c.2 off
      obtain ⟨i,r,p,n,e,f,j⟩ := Relay.Occurrence.strictRestart h d live g v' u m
      rcases earlier e w with ⟨s',r'⟩|⟨j',b',a'',g',u'⟩
      · obtain ⟨keep,allow,t',e',o',eq⟩ := Fixed50.Location.anchoredStep s' q p r' o j
        have rise := smallerSeek u s' r' o a' c
        have path := Free.under s'.path (same l)
        rw [boundary,Growth.cat] at rise path
        have new : Allowed (anchor r) (tail r++l) := by
          refine ⟨?_,?_⟩
          · intro a k
            exact (List.mem_append.mp k).elim (allow.1 a) (a'.1 a)
          · rcases allow.2 with i|i
            · exact .inl i
            · exact .inr (fun z => (List.mem_append.mp z).elim i off)
        rw [eq]
        exact .resume p n s' f allow (ih (d.trans path) j keep (g.down path)
          rise e' o' new (by have := f.smaller;omega))
      · subst t
        exact Fixed50.Location.reached g' q c o (by omega)
    · cases w.unique (.stop c)
      exact .direct o

theorem exactSearch (h : Region P x) (q : Kept x) (g : Good x) (m : Mount y a b s) :
    Seek x y ↔ Find x y := by
  refine ⟨fun p => ?_,fun f => f.sound.1⟩
  exact Fixed50.Location.discovery (l:=[]) h m (.nil _) h.live q g p p ⟨_,_,m.read⟩
    ⟨by simp [Silent],.inr (by simp)⟩ (Nat.lt_succ_self _)


#print axioms Fixed50.Location.anchorKept
#print axioms Fixed50.Location.newField
#print axioms Fixed50.Location.stepGuard
#print axioms Fixed50.Location.histGuard
#print axioms Fixed50.Location.reached
#print axioms Fixed50.Location.arrived
#print axioms Fixed50.Location.anchoredStep
#print axioms Fixed50.Location.discovery
#print axioms Fixed50.Location.exactSearch
end Fixed50.Location
