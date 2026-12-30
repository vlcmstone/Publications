import RelayEvents

/- The short word is in the state. The long word describes the new head,
   direction and destination, with a final separator. A missing transition
   issues no long note, including during the entire output loop. -/
namespace Relay.Events
open Rows Service
open Search (Bits pack)
open Decision (St atRow)
open Compile (marks)
open ROM (little rename)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Decision (newR newL)

theorem moved (w d : Bool) (y r l q x o : Bits) :
    TraceD (atRow .choose y r l q (false::w::false::d::x) o) [edit w d]
      (atRow .pairs (d::false::w::false::y) (newR w d r l) (newL w d l) q x o) := by
  refine .quiet (b:=atRow .write (false::y) r l q (w::false::d::x) o) 30 rfl (by decide) ?_
  refine .quiet (b:=atRow (.drop w) (w::false::y) r l q (false::d::x) o)
    (bif w then 36 else 35) rfl (by cases w <;> decide) ?_
  have h : TraceD (atRow (.drop w) (w::false::y) r l q (false::d::x) o) []
      (atRow (.dir w) (false::w::false::y) r.tail l q (d::x) o) := by
    cases r with
    | nil => exact .quiet (bif w then 63 else 33) rfl (by cases w <;> decide) (.nil _)
    | cons => exact .quiet (bif w then 62 else 32) rfl (by cases w <;> decide) (.nil _)
  refine h.join (js:=[edit w d]) ?_
  cases d with
  | true => exact .emit (edit w true) rfl (by cases w <;> decide) (.nil _)
  | false =>
    refine .emit (b:=atRow .prev (false::false::w::false::y) (w::r.tail) l q x o)
      (edit w false) rfl (by cases w <;> decide) ?_
    cases l with
    | nil => exact .quiet 42 rfl (by decide) (.nil _)
    | cons b => exact .quiet (bif b then 44 else 43) rfl (by cases b <;> decide) (.nil _)

theorem advance (w d : Bool) (u y r l x : Bits) :
    TraceD (atRow .choose y r l [] (pack (w::d::u) ++ x) []) (code w d u)
      (atRow .scan [] (newR w d r l) (newL w d l) u.reverse
        (y.reverse ++ pack (w::d::u) ++ x) []) := by
  refine (moved w d y r l [] (pack u ++ x) []).join (js:=u.map digit ++ [50]) ?_
  refine (destination u _ _ _ [] x []).join (js:=[50]) ?_
  simpa [pack,List.append_assoc,List.append_nil] using
    restore ((pack u).reverse ++ (d::false::w::false::y)) (newR w d r l) (newL w d l)
      u.reverse x []

theorem read (r y l q x o : Bits) :
    ∃ t, TraceD (atRow .more y r l q x o) [] (atRow .stop y t l q x (o ++ LogProof.readTape r)) := by
  match r with
  | [] => exact ⟨[],by simp only [show LogProof.readTape [] = [] from rfl, List.append_nil]; exact .quiet 53 rfl (by decide) (.nil _)⟩
  | false::s =>
    exact ⟨false::s,by simp only [show LogProof.readTape (false::s) = [] from rfl, List.append_nil]; exact .quiet 53 rfl (by decide) (.nil _)⟩
  | [true] =>
    exact ⟨[],.quiet (b:=atRow .emit y [] l q x o) 54 rfl (by decide)
      (.quiet 57 rfl (by decide) (.nil _))⟩
  | true::b::s =>
    obtain ⟨t,h⟩ := read s y l q x (o++[b])
    refine ⟨t,.quiet (b:=atRow .emit y (b::s) l q x o) 54 rfl (by decide) ?_⟩
    refine .quiet (b:=atRow .present y (b::s) l q x o) 55 rfl (by decide) ?_
    refine .quiet (b:=atRow .more y s l q x (o++[b])) (bif b then 60 else 58)
      rfl (by cases b <;> decide) ?_
    simpa [LogProof.readTape] using h
termination_by r.length
decreasing_by simp; omega

theorem absent (r y l x : Bits) :
    ∃ t, TraceD (atRow .choose y r l [] (true::x) []) []
      (atRow .stop (true::y) t l [] x (LogProof.readTape r)) := by
  obtain ⟨t,h⟩ := read r (true::y) l [] x []
  exact ⟨t,.quiet (b:=atRow .more (true::y) r l [] x []) 31 rfl (by decide) h⟩

#print axioms Relay.Events.moved
#print axioms Relay.Events.advance
#print axioms Relay.Events.read
#print axioms Relay.Events.absent
end Relay.Events
