import RelayRows

namespace Relay.Rows
open Search (Bits)
open Decision (St)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def phase : Search.Phase → Pc
  | .dec => .dec
  | .clear => .clear
  | .undo => .undo
  | .skip => .skip
  | .sb => .sb
  | .flush => .flush
  | .choose => .choose
def label : Decision.Label → Pc
  | .choose => .choose
  | .write => .write
  | .drop false => .drop0
  | .drop true => .drop1
  | .dir false => .dir0
  | .dir true => .dir1
  | .prev => .prev
  | .pairs => .pairs
  | .bit => .bit
  | .restore => .restore
  | .scan => .scan
  | .more => .more
  | .emit => .emit
  | .present => .present
  | .stop => .stop
def lookup (r l : Bits) (a : Search.State) : State :=
  ⟨phase a.pc,a.y,r,l,a.q,a.x,[]⟩
def embed (a : St) : State := ⟨label a.p,a.y,a.r,a.l,a.q,a.x,a.out⟩

/-- Only defined source transitions must be implemented. In particular a
    malformed direction record need not behave like a successful lookup. -/
def covers {α : Type} (f : α → State) (s : State) : Option (Nat × α) → Prop
  | none => True
  | some (i,b) => step s = some (i,f b)
theorem search (r l : Bits) (a : Search.State) :
    covers (lookup r l) (lookup r l a) (Search.next a) := by
  rcases a with ⟨p,y,q,x⟩
  cases p with
  | «dec» => cases q with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «clear» => first | exact True.intro | rfl
  | «undo» => cases y with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «skip» => cases x with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «sb» => cases x with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «flush» => cases y with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «choose» => first | exact True.intro | rfl

theorem decision (a : St) : covers embed (embed a) (Decision.next a) := by
  rcases a with ⟨p,y,r,l,q,x,o⟩
  cases p with
  | «choose» => cases x with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «write» => cases x with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «prev» => cases l with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «pairs» => cases x with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «bit» => cases x with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «restore» => cases y with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «scan» => first | exact True.intro | rfl
  | «more» => cases r with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «emit» => cases r with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «present» => cases r with
      | nil => first | exact True.intro | rfl
      | cons b _ => cases b <;> first | exact True.intro | rfl
  | «stop» => first | exact True.intro | rfl
  | «drop» w =>
    cases x with
    | nil => cases r <;> exact True.intro
    | cons b _ =>
      cases b
      · cases w <;> cases r <;> rfl
      · cases r <;> exact True.intro
  | «dir» w =>
    cases x with
    | nil => exact True.intro
    | cons b _ => cases b <;> cases w <;> rfl

variable {a b c : State}
inductive Path : State → State → Prop where
  | nil (s) : Path s s
  | cons {s t u} (i : Nat) : step s = some (i,t) → Path t u → Path s u
theorem Path.trans (h : Path a b) (g : Path b c) : Path a c := by
  induction h with
  | nil => exact g
  | cons i e _ ih => exact .cons i e (ih g)

theorem read (r l : Bits) {s t} (h : Search.Walk s t) :
    Path (lookup r l s) (lookup r l t) := by
  induction h with
  | nil => exact .nil _
  | @step a b _ i e _ ih =>
    have v := search r l a
    rw [e] at v
    exact .cons i (t:=lookup r l b) v ih
theorem decidePath {s t} (h : Decision.Walk s t) :
    Path (embed s) (embed t) := by
  induction h with
  | nil => exact .nil _
  | @step a b _ i e _ ih =>
    have v := decision a
    rw [e] at v
    exact .cons i (t:=embed b) v ih

theorem enter {s t} (h : Cycle.Start false s t) :
    ∃ i u, step (embed s) = some (i,u) ∧ step u = some (8,lookup s.r s.l t) := by
  cases h with
  | empty q l x => exact ⟨6,⟨.fork,[],[],l,false::q,x,[]⟩,rfl,rfl⟩
  | low r q l x => exact ⟨6,⟨.fork,[],false::r,l,false::q,x,[]⟩,rfl,rfl⟩
  | high r q l x => exact ⟨7,⟨.fork,[],true::r,l,true::q,x,[]⟩,rfl,rfl⟩

theorem turn {s t} (h : Cycle.Turn false s t) :
    ∃ i u v, step (embed s) = some (i,u) ∧ step u = some (8,v) ∧ Path v (embed t) := by
  obtain ⟨d,y,x,h,w,z⟩ := h
  obtain ⟨i,u,e,g⟩ := enter h
  exact ⟨i,u,_,e,g,(read s.r s.l w).trans (decidePath z)⟩

#print axioms Relay.Rows.search
#print axioms Relay.Rows.decision
#print axioms Relay.Rows.read
#print axioms Relay.Rows.decidePath
#print axioms Relay.Rows.enter
#print axioms Relay.Rows.turn
end Relay.Rows
