import RelayTaggedFind
import RelayOccurrenceBoot

/- A first open observation on the physical cone admits a finite
   derivation using the actual old anchors. The outside list accumulates
   during the descent but never enters the decreasing measure. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term
open Early (Kept Clear Opened Seek Mount Good)
open Look (scan arms)
open Fibre (Live)
open Blocks (Version)
open Occurrence (Region)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {x y z a b t : Tree} {d : Term} {l s : List Tree} {k : Nat}
  {v : Version} {P : Tree → Prop}

theorem smallerSeek (h : Seek (chain x l) y) (e : History x k d)
    (u : Seek (erase d) t) (m : Opened t)
    (a : Allowed x l) (g : Clear x) :
    Seek (chain (erase d) l) y := by
  have n := a.2.resolve_left (fun f => Early.Ready.stop (.inr (.inl f)) g)
  cases h.unique (extendSeek (e.seek u) m a).1
  exact (extendSeek u m ⟨a.1,.inr n⟩).1

theorem discovery (h : Region P z) (m : Mount y a b s)
    (d : Path z (chain x l)) (live : Live x) (q : Kept v x)
    (g : Good (chain x l)) (u : Seek (chain x l) y)
    (w : Seek x t) (o : Opened t) (a' : Allowed x l) (k' : sizeOf x<k) :
    Find x t := by
  induction k generalizing x t l with
  | zero => omega
  | succ k ih =>
    by_cases c : Clear x
    · have off := a'.2.resolve_left (fun f => Early.Ready.stop (.inr (.inl f)) c)
      have v' : Clear (chain x l) := by
        refine ⟨by rw [along a'.1];exact c.1,?_⟩
        rw [on _ _ (by have := live.wide;omega)]
        exact fun f => f.elim c.2 off
      obtain ⟨i,r,p,n,e,f,j⟩ := Occurrence.strictRestart h d live g v' u m
      rcases earlier e w with ⟨s',r'⟩|⟨j',b',a'',g',u'⟩
      · obtain ⟨keep,allow,t',e',o',eq⟩ := anchoredStep s' q p r' o j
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
        exact reached g' q c o (by omega)
    · cases w.unique (.stop c)
      exact .direct o

theorem exactSearch (h : Region P x) (q : Kept v x) (g : Good x) (m : Mount y a b s) :
    Seek x y ↔ Find x y := by
  refine ⟨fun p => ?_,fun f => f.sound.1⟩
  exact discovery (l:=[]) h m (.nil _) h.live q g p p ⟨_,_,m.read⟩
    ⟨by simp [Silent],.inr (by simp)⟩ (Nat.lt_succ_self _)

#print axioms Relay.Tagged.smallerSeek
#print axioms Relay.Tagged.discovery
#print axioms Relay.Tagged.exactSearch
end Relay.Tagged
