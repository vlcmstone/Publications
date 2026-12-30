import RelayBorrow
import LogScan

/- Logical control after the choice. Payload fields are top-first, as in Relay.
   Record the eventual output in chronological order. Probe rows are omitted. -/
namespace Relay.Decision
open Search (Bits pack)
inductive Label where
  | choose | write | drop (w : Bool) | dir (w : Bool) | prev | pairs | bit
  | restore | scan | more | emit | present | stop
structure St where
  p : Label
  y : Bits
  r : Bits
  l : Bits
  q : Bits
  x : Bits
  out : Bits
abbrev atRow (p : Label) (y r l q x o : Bits) : St := ⟨p,y,r,l,q,x,o⟩

def next : St → Option (Nat × St)
  | ⟨.choose,y,r,l,q,false::x,o⟩ => some (30,atRow .write (false::y) r l q x o)
  | ⟨.choose,y,r,l,q,true::x,o⟩ => some (31,atRow .more (true::y) r l q x o)
  | ⟨.write,y,r,l,q,w::x,o⟩ =>
      some ((bif w then 36 else 35),atRow (.drop w) (w::y) r l q x o)
  | ⟨.drop w,y,_::r,l,q,false::x,o⟩ =>
      some ((bif w then 62 else 32),atRow (.dir w) (false::y) r l q x o)
  | ⟨.drop w,y,[],l,q,false::x,o⟩ =>
      some ((bif w then 63 else 33),atRow (.dir w) (false::y) [] l q x o)
  | ⟨.dir w,y,r,l,q,false::x,o⟩ =>
      some ((bif w then 39 else 37),atRow .prev (false::y) (w::r) l q x o)
  | ⟨.dir w,y,r,l,q,true::x,o⟩ =>
      some ((bif w then 40 else 38),atRow .pairs (true::y) r (w::l) q x o)
  | ⟨.prev,y,r,b::l,q,x,o⟩ =>
      some ((bif b then 44 else 43),atRow .pairs y (b::r) l q x o)
  | ⟨.prev,y,r,[],q,x,o⟩ => some (42,atRow .pairs y (false::r) [] q x o)
  | ⟨.pairs,y,r,l,q,false::x,o⟩ => some (45,atRow .bit (false::y) r l q x o)
  | ⟨.pairs,y,r,l,q,true::x,o⟩ => some (46,atRow .restore (true::y) r l q x o)
  | ⟨.bit,y,r,l,q,b::x,o⟩ =>
      some ((bif b then 48 else 47),atRow .pairs (b::y) r l (b::q) x o)
  | ⟨.restore,b::y,r,l,q,x,o⟩ =>
      some ((bif b then 52 else 51),atRow .restore y r l q (b::x) o)
  | ⟨.restore,[],r,l,q,x,o⟩ => some (50,atRow .scan [] r l q x o)
  | ⟨.more,y,true::r,l,q,x,o⟩ => some (54,atRow .emit y r l q x o)
  | ⟨.more,y,r,l,q,x,o⟩ => some (53,atRow .stop y r l q x o)
  | ⟨.emit,y,b::r,l,q,x,o⟩ => some (55,atRow .present y (b::r) l q x o)
  | ⟨.emit,y,[],l,q,x,o⟩ => some (57,atRow .stop y [] l q x (o++[false]))
  | ⟨.present,y,b::r,l,q,x,o⟩ =>
      some ((bif b then 60 else 58),atRow .more y r l q x (o++[b]))
  | _ => none

inductive Walk : St → St → Prop where
  | nil (s) : Walk s s
  | step {a b c} (i : Nat) : next a = some (i,b) → Walk b c → Walk a c
variable {a b c : St}
theorem Walk.trans (p : Walk a b) (r : Walk b c) : Walk a c := by
  induction p with
  | nil => exact r
  | step i e _ ih => exact .step i e (ih r)
theorem once (i : Nat) (e : next a = some (i,b)) : Walk a b := .step i e (.nil _)

theorem restore (y r l q x o : Bits) :
    Walk (atRow .restore y r l q x o) (atRow .scan [] r l q (y.reverse ++ x) o) := by
  induction y generalizing x with
  | nil => exact once 50 rfl
  | cons b y ih =>
    refine .step (b:=atRow .restore y r l q (b::x) o) (bif b then 52 else 51) rfl ?_
    simpa using ih (b::x)

theorem destination (u y r l q x o : Bits) :
    Walk (atRow .pairs y r l q (pack u ++ x) o)
      (atRow .restore ((pack u).reverse ++ y) r l (u.reverse ++ q) x o) := by
  induction u generalizing y q with
  | nil => exact once 46 rfl
  | cons b u ih =>
    refine .step (b:=atRow .bit (false::y) r l q (b::(pack u ++ x)) o) 45 rfl ?_
    refine .step (b:=atRow .pairs (b::false::y) r l (b::q) (pack u ++ x) o)
      (bif b then 48 else 47) rfl ?_
    simpa [pack,List.append_assoc] using ih (b::false::y) (b::q)

def newR (w d : Bool) (r l : Bits) := bif d then r.tail else Tape.top l :: w :: r.tail
def newL (w d : Bool) (l : Bits) := bif d then w::l else l.tail
theorem moved (w d : Bool) (y r l q x o : Bits) :
    Walk (atRow .choose y r l q (false::w::false::d::x) o)
      (atRow .pairs (d::false::w::false::y) (newR w d r l) (newL w d l) q x o) := by
  refine .step (b:=atRow .write (false::y) r l q (w::false::d::x) o) 30 rfl ?_
  refine .step (b:=atRow (.drop w) (w::false::y) r l q (false::d::x) o)
    (bif w then 36 else 35) rfl ?_
  have h : Walk (atRow (.drop w) (w::false::y) r l q (false::d::x) o)
      (atRow (.dir w) (false::w::false::y) r.tail l q (d::x) o) := by
    cases r with
    | nil => exact once (bif w then 63 else 33) rfl
    | cons => exact once (bif w then 62 else 32) rfl
  apply h.trans
  cases d with
  | true => exact once (bif w then 40 else 38) rfl
  | false =>
    refine .step (b:=atRow .prev (false::false::w::false::y) (w::r.tail) l q x o)
      (bif w then 39 else 37) rfl ?_
    cases l with
    | nil => exact once 42 rfl
    | cons b => exact once (bif b then 44 else 43) rfl

theorem advance (w d : Bool) (u y r l x : Bits) :
    Walk (atRow .choose y r l [] (pack (w::d::u) ++ x) [])
      (atRow .scan [] (newR w d r l) (newL w d l) u.reverse
        (y.reverse ++ pack (w::d::u) ++ x) []) := by
  apply (moved w d y r l [] (pack u ++ x) []).trans
  apply (destination u _ _ _ [] x []).trans
  simpa [pack,List.append_assoc,List.append_nil] using
    restore ((pack u).reverse ++ (d::false::w::false::y)) (newR w d r l) (newL w d l)
      u.reverse x []

theorem read (r y l q x o : Bits) :
    ∃ t, Walk (atRow .more y r l q x o) (atRow .stop y t l q x (o ++ LogProof.readTape r)) := by
  match r with
  | [] => exact ⟨[],by simp only [show LogProof.readTape [] = [] from rfl, List.append_nil]; exact once 53 rfl⟩
  | false::s => exact ⟨false::s,by simp only [show LogProof.readTape (false::s) = [] from rfl, List.append_nil]; exact once 53 rfl⟩
  | [true] =>
    exact ⟨[],.step (b:=atRow .emit y [] l q x o) 54 rfl (once 57 rfl)⟩
  | true::b::s =>
    obtain ⟨t,h⟩ := read s y l q x (o++[b])
    refine ⟨t,.step (b:=atRow .emit y (b::s) l q x o) 54 rfl ?_⟩
    refine .step (b:=atRow .present y (b::s) l q x o) 55 rfl ?_
    refine .step (b:=atRow .more y s l q x (o++[b])) (bif b then 60 else 58) rfl ?_
    simpa [LogProof.readTape] using h
termination_by r.length
decreasing_by simp; omega

theorem absent (r y l x : Bits) :
    ∃ t, Walk (atRow .choose y r l [] (true::x) [])
      (atRow .stop (true::y) t l [] x (LogProof.readTape r)) := by
  obtain ⟨t,h⟩ := read r (true::y) l [] x []
  exact ⟨t,.step (b:=atRow .more (true::y) r l [] x []) 31 rfl h⟩

#print axioms Relay.Decision.destination
#print axioms Relay.Decision.restore
#print axioms Relay.Decision.moved
#print axioms Relay.Decision.advance
#print axioms Relay.Decision.read
#print axioms Relay.Decision.absent
end Relay.Decision
