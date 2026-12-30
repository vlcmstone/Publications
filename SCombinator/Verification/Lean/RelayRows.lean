import RelayCycle

/- Row order is physical order. The tag is not an index. Four probes have
   no enabled logical transition. The first edge of the split is used by H. -/
namespace Relay.Rows
open Search (Bits)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
inductive Pc where
  | probe | scan | fork | dec | clear | undo | skip | sb | flush | choose | write
  | drop0 | drop1 | dir0 | dir1 | prev | pairs | bit | restore | more | emit | present | stop
  deriving DecidableEq
inductive Edit where
  | keep | pop | low | high
  deriving DecidableEq
structure Action where
  dest : Pc
  y : Edit
  r : Edit
  l : Edit
  q : Edit
  x : Edit
structure Row where
  tag : Nat
  pc : Pc
  lane : Nat
  edges : List Action
  rank : Nat
  note : Option Bool
  probe : Nat
structure State where
  pc : Pc
  y : Bits
  r : Bits
  l : Bits
  q : Bits
  x : Bits
  out : Bits

def rows : List Row := [
  ⟨0, .probe, 0, [], 0, none, 3⟩,
  ⟨51, .restore, 0, [⟨.restore, .pop, .keep, .keep, .keep, .low⟩], 1, none, 0⟩,
  ⟨52, .restore, 0, [⟨.restore, .pop, .keep, .keep, .keep, .high⟩], 2, none, 0⟩,
  ⟨11, .dec, 3, [⟨.dec, .low, .keep, .keep, .pop, .keep⟩], 1, none, 0⟩,
  ⟨12, .dec, 3, [⟨.clear, .keep, .keep, .keep, .pop, .keep⟩], 2, none, 0⟩,
  ⟨13, .clear, 4, [⟨.undo, .keep, .keep, .keep, .low, .keep⟩], 0, none, 0⟩,
  ⟨14, .undo, 0, [⟨.undo, .pop, .keep, .keep, .high, .keep⟩], 1, none, 0⟩,
  ⟨15, .undo, 0, [⟨.skip, .keep, .keep, .keep, .keep, .keep⟩], 0, none, 0⟩,
  ⟨20, .skip, 4, [⟨.sb, .low, .keep, .keep, .keep, .pop⟩], 1, none, 0⟩,
  ⟨21, .skip, 4, [⟨.dec, .high, .keep, .keep, .keep, .pop⟩], 0, none, 0⟩,
  ⟨28, .sb, 4, [⟨.skip, .low, .keep, .keep, .keep, .pop⟩], 1, none, 0⟩,
  ⟨29, .sb, 4, [⟨.skip, .high, .keep, .keep, .keep, .pop⟩], 0, none, 0⟩,
  ⟨10, .dec, 3, [⟨.flush, .keep, .keep, .keep, .keep, .keep⟩], 0, none, 0⟩,
  ⟨17, .flush, 0, [⟨.flush, .pop, .keep, .keep, .keep, .keep⟩], 1, none, 0⟩,
  ⟨18, .flush, 0, [⟨.choose, .keep, .keep, .keep, .keep, .keep⟩], 0, none, 0⟩,
  ⟨6, .scan, 1, [⟨.fork, .keep, .keep, .keep, .low, .keep⟩], 1, none, 0⟩,
  ⟨7, .scan, 4, [⟨.fork, .keep, .keep, .keep, .high, .keep⟩], 0, none, 0⟩,
  ⟨8, .fork, 4, [⟨.dec, .keep, .keep, .keep, .low, .keep⟩, ⟨.dec, .keep, .keep, .keep, .high, .keep⟩], 0, none, 0⟩,
  ⟨30, .choose, 4, [⟨.write, .low, .keep, .keep, .keep, .pop⟩], 1, none, 0⟩,
  ⟨31, .choose, 4, [⟨.more, .high, .keep, .keep, .keep, .pop⟩], 0, none, 0⟩,
  ⟨32, .drop0, 1, [⟨.dir0, .low, .pop, .keep, .keep, .pop⟩], 2, none, 0⟩,
  ⟨62, .drop1, 1, [⟨.dir1, .low, .pop, .keep, .keep, .pop⟩], 2, none, 0⟩,
  ⟨33, .drop0, 1, [⟨.dir0, .low, .keep, .keep, .keep, .pop⟩], 0, none, 0⟩,
  ⟨63, .drop1, 1, [⟨.dir1, .low, .keep, .keep, .keep, .pop⟩], 0, none, 0⟩,
  ⟨35, .write, 4, [⟨.drop0, .low, .keep, .keep, .keep, .pop⟩], 1, none, 0⟩,
  ⟨36, .write, 4, [⟨.drop1, .high, .keep, .keep, .keep, .pop⟩], 0, none, 0⟩,
  ⟨37, .dir0, 4, [⟨.prev, .low, .low, .keep, .keep, .pop⟩], 1, none, 0⟩,
  ⟨38, .dir0, 4, [⟨.pairs, .high, .keep, .low, .keep, .pop⟩], 0, none, 0⟩,
  ⟨39, .dir1, 4, [⟨.prev, .low, .high, .keep, .keep, .pop⟩], 1, none, 0⟩,
  ⟨40, .dir1, 4, [⟨.pairs, .high, .keep, .high, .keep, .pop⟩], 0, none, 0⟩,
  ⟨43, .prev, 2, [⟨.pairs, .keep, .low, .pop, .keep, .keep⟩], 1, none, 0⟩,
  ⟨44, .prev, 2, [⟨.pairs, .keep, .high, .pop, .keep, .keep⟩], 2, none, 0⟩,
  ⟨42, .prev, 2, [⟨.pairs, .keep, .low, .keep, .keep, .keep⟩], 0, none, 0⟩,
  ⟨45, .pairs, 4, [⟨.bit, .low, .keep, .keep, .keep, .pop⟩], 1, none, 0⟩,
  ⟨46, .pairs, 4, [⟨.restore, .high, .keep, .keep, .keep, .pop⟩], 0, none, 0⟩,
  ⟨47, .bit, 4, [⟨.pairs, .low, .keep, .keep, .low, .pop⟩], 1, none, 0⟩,
  ⟨48, .bit, 4, [⟨.pairs, .high, .keep, .keep, .high, .pop⟩], 0, none, 0⟩,
  ⟨50, .restore, 0, [⟨.scan, .keep, .keep, .keep, .keep, .keep⟩], 0, none, 0⟩,
  ⟨53, .more, 1, [⟨.stop, .keep, .keep, .keep, .keep, .keep⟩], 1, none, 0⟩,
  ⟨54, .more, 4, [⟨.emit, .keep, .pop, .keep, .keep, .keep⟩], 0, none, 0⟩,
  ⟨55, .emit, 1, [⟨.present, .keep, .keep, .keep, .keep, .keep⟩], 2, none, 0⟩,
  ⟨56, .probe, 0, [], 0, none, 2⟩,
  ⟨57, .emit, 1, [⟨.stop, .keep, .keep, .keep, .keep, .keep⟩], 0, some false, 0⟩,
  ⟨58, .present, 1, [⟨.more, .keep, .pop, .keep, .keep, .keep⟩], 1, some false, 0⟩,
  ⟨59, .probe, 0, [], 0, none, 2⟩,
  ⟨60, .present, 4, [⟨.more, .keep, .pop, .keep, .keep, .keep⟩], 0, some true, 0⟩,
  ⟨61, .probe, 0, [], 0, none, 2⟩]

def slot (s : State) : Nat → Bits
  | 0 => s.y
  | 1 => s.r
  | 2 => s.l
  | 3 => s.q
  | _ => s.x
def edit (a : Action) : Nat → Edit
  | 0 => a.y
  | 1 => a.r
  | 2 => a.l
  | 3 => a.q
  | _ => a.x
def emptyLow (j : Nat) := decide (j = 1 ∨ j = 4)
def test (j : Nat) (w : Bits) : Nat → Bool
  | 0 => true
  | 1 => match w with | [] => emptyLow j | b::_ => !b
  | _ => !w.isEmpty
def enabled (i : Row) (s : State) :=
  decide (i.pc = s.pc) && decide (i.probe = 0) && test i.lane (slot s i.lane) i.rank
def legal : Edit → Bits → Bool
  | .pop,w => !w.isEmpty
  | _,_ => true
def runEdit : Edit → Bits → Bits
  | .pop,w => w.tail
  | .keep,w => w
  | .low,w => false::w
  | .high,w => true::w
def allowed (e : Action) (s : State) :=
  legal e.y s.y && legal e.r s.r && legal e.l s.l && legal e.q s.q && legal e.x s.x
def update (i : Row) (e : Action) (s : State) : State :=
  ⟨e.dest, runEdit e.y s.y, runEdit e.r s.r, runEdit e.l s.l, runEdit e.q s.q,
   runEdit e.x s.x, match i.note with | none => s.out | some b => s.out ++ [b]⟩
def select (i : Row) (s : State) : Option (Nat × State) :=
  match i.edges with
  | [] => none
  | e::_ => if allowed e s then some (i.tag,update i e s) else none
def stepOn (s : State) : List Row → Option (Nat × State)
  | [] => none
  | i::t => if enabled i s then select i s else stepOn s t
def step (s : State) := stepOn s rows
def sound (i : Row) : Bool :=
  decide (i.lane < 5) && decide (i.rank ≤ 2) && decide (i.pc ≠ .stop) &&
    (if i.probe = 0 then decide (i.pc ≠ .probe) &&
      decide (i.edges.length = (if i.tag = 8 then 2 else 1))
     else decide (i.pc = .probe) && i.edges.isEmpty)
theorem check : rows.length = 47 ∧ rows.all sound = true ∧
    (rows.map Row.tag).Nodup ∧ (rows.filter (fun i => i.probe != 0)).map Row.tag =
      [0,56,59,61] := by decide
theorem stopDisabled {s : State} (h : s.pc = .stop) (i : Row) (u : i ∈ rows) :
    enabled i s = false := by
  have v := List.all_eq_true.mp check.2.1 i u
  simp only [sound,Bool.and_eq_true_iff,decide_eq_true_eq] at v
  have d : i.pc ≠ .stop := v.1.2
  simp [enabled,h,d]
theorem guard {i : Row} {s : State} (h : enabled i s = true) :
    i.pc = s.pc ∧ i.probe = 0 ∧ test i.lane (slot s i.lane) i.rank = true := by
  simpa only [enabled,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] using h

/-- The selected row is the first enabled one. Failure of its writer
    never authorizes visiting a later row. -/
theorem first {s z : State} {j} {t : List Row} (h : stepOn s t = some (j,z)) :
    ∃ (a : List Row) (i : Row) (b : List Row) (e : Action) (r : List Action), t = a ++ i::b ∧ (∀ k ∈ a, enabled k s = false) ∧
      enabled i s = true ∧ i.edges = e::r ∧ allowed e s = true ∧ j = i.tag ∧ z = update i e s := by
  induction t with
  | nil => contradiction
  | cons i t ih =>
    cases g : enabled i s with
    | false =>
      simp only [stepOn,g,Bool.false_eq_true,ite_false] at h
      obtain ⟨a,k,b,e,r,rfl,f,v⟩ := ih h
      exact ⟨i::a,k,b,e,r,rfl,fun x u => (List.mem_cons.mp u).elim
        (fun p => p.symm ▸ g) (f x),v⟩
    | true =>
      rw [stepOn,ite_eq_left g,select] at h
      cases m : i.edges with
      | nil => rw [m] at h; contradiction
      | cons e r =>
        cases v : allowed e s with
        | false => simp [m,v] at h
        | true =>
          simp only [m,v,ite_true,Option.some.injEq,Prod.mk.injEq] at h
          exact ⟨[],i,t,e,r,rfl,by simp,g,m,v,h.1.symm,h.2.symm⟩

#print axioms Relay.Rows.check
#print axioms Relay.Rows.stopDisabled
#print axioms Relay.Rows.guard
#print axioms Relay.Rows.first
end Relay.Rows
