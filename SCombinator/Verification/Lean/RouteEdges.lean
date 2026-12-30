import RouteGraph
namespace RouteEdges
open RouteCPU RouteSerial RouteWriter RouteCompile
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
inductive Edit
 | hold
 | pop
 | push (bit : Bool)
structure Edge where
  index : Nat
  owner : Nat
  lane : Nat
  skip : Nat
  dest : Nat
  x : Edit
  y : Edit
  r : Edit
  l : Edit
  q : Edit
  z : Edit
  bit : Option Bool

/-- Obtained independently by decoding distances in the lowered table. -/
def rules : List Edge := [
  ⟨0,0,0,1,5,.pop,.hold,.hold,.hold,.hold,.hold,none⟩,
  ⟨1,0,6,0,2,.pop,.hold,.hold,.hold,.hold,.hold,none⟩,
  ⟨2,2,0,1,4,.pop,.hold,.push false,.hold,.hold,.hold,none⟩,
  ⟨3,2,6,0,4,.pop,.hold,.push true,.hold,.hold,.hold,none⟩,
  ⟨4,4,6,0,0,.hold,.hold,.push true,.hold,.hold,.hold,none⟩,
  ⟨5,5,2,1,7,.hold,.hold,.hold,.hold,.push false,.hold,none⟩,
  ⟨6,5,6,0,7,.hold,.hold,.hold,.hold,.push true,.hold,none⟩,
  ⟨7,7,4,2,13,.hold,.hold,.hold,.hold,.hold,.hold,none⟩,
  ⟨8,7,4,1,7,.hold,.hold,.hold,.hold,.pop,.push true,none⟩,
  ⟨9,7,6,0,10,.hold,.hold,.hold,.hold,.pop,.hold,none⟩,
  ⟨10,10,6,0,11,.hold,.hold,.hold,.hold,.push false,.hold,none⟩,
  ⟨11,11,5,2,15,.hold,.hold,.hold,.hold,.hold,.hold,none⟩,
  ⟨12,11,6,0,11,.hold,.hold,.hold,.hold,.push true,.pop,none⟩,
  ⟨13,13,5,2,25,.hold,.hold,.hold,.hold,.hold,.hold,none⟩,
  ⟨14,13,6,0,13,.hold,.hold,.hold,.hold,.hold,.pop,none⟩,
  ⟨15,15,0,1,7,.pop,.push false,.hold,.hold,.hold,.hold,none⟩,
  ⟨16,15,6,0,17,.pop,.push true,.hold,.hold,.hold,.hold,none⟩,
  ⟨17,17,0,1,19,.pop,.push false,.hold,.hold,.hold,.hold,none⟩,
  ⟨18,17,6,0,19,.pop,.push true,.hold,.hold,.hold,.hold,none⟩,
  ⟨19,19,0,1,21,.pop,.push false,.hold,.hold,.hold,.hold,none⟩,
  ⟨20,19,6,0,21,.pop,.push true,.hold,.hold,.hold,.hold,none⟩,
  ⟨21,21,0,1,7,.pop,.push false,.hold,.hold,.hold,.hold,none⟩,
  ⟨22,21,6,0,23,.pop,.push true,.hold,.hold,.hold,.hold,none⟩,
  ⟨23,23,0,1,21,.pop,.push false,.hold,.hold,.hold,.hold,none⟩,
  ⟨24,23,6,0,21,.pop,.push true,.hold,.hold,.hold,.hold,none⟩,
  ⟨25,25,0,1,45,.pop,.push false,.hold,.hold,.hold,.hold,none⟩,
  ⟨26,25,6,0,27,.pop,.push true,.hold,.hold,.hold,.hold,none⟩,
  ⟨27,27,2,2,29,.hold,.hold,.hold,.hold,.hold,.hold,none⟩,
  ⟨28,27,6,0,29,.hold,.hold,.pop,.hold,.hold,.hold,none⟩,
  ⟨29,29,0,1,31,.pop,.push false,.hold,.hold,.hold,.hold,none⟩,
  ⟨30,29,6,0,33,.pop,.push true,.hold,.hold,.hold,.hold,none⟩,
  ⟨31,31,0,1,35,.pop,.push false,.push false,.hold,.hold,.hold,none⟩,
  ⟨32,31,6,0,38,.pop,.push true,.hold,.push false,.hold,.hold,none⟩,
  ⟨33,33,0,1,35,.pop,.push false,.push true,.hold,.hold,.hold,none⟩,
  ⟨34,33,6,0,38,.pop,.push true,.hold,.push true,.hold,.hold,none⟩,
  ⟨35,35,3,2,38,.hold,.hold,.push false,.hold,.hold,.hold,none⟩,
  ⟨36,35,3,1,38,.hold,.hold,.push false,.pop,.hold,.hold,none⟩,
  ⟨37,35,6,0,38,.hold,.hold,.push true,.pop,.hold,.hold,none⟩,
  ⟨38,38,0,1,42,.pop,.push false,.hold,.hold,.hold,.hold,none⟩,
  ⟨39,38,6,0,40,.pop,.push true,.hold,.hold,.hold,.hold,none⟩,
  ⟨40,40,0,1,38,.pop,.push false,.hold,.hold,.push false,.hold,none⟩,
  ⟨41,40,6,0,38,.pop,.push true,.hold,.hold,.push true,.hold,none⟩,
  ⟨42,42,1,2,5,.hold,.hold,.hold,.hold,.hold,.hold,none⟩,
  ⟨43,42,1,1,42,.push false,.pop,.hold,.hold,.hold,.hold,none⟩,
  ⟨44,42,6,0,42,.push true,.pop,.hold,.hold,.hold,.hold,none⟩,
  ⟨45,45,2,1,50,.hold,.hold,.hold,.hold,.hold,.hold,none⟩,
  ⟨46,45,6,0,47,.hold,.hold,.pop,.hold,.hold,.hold,none⟩,
  ⟨47,47,2,2,50,.hold,.hold,.hold,.hold,.hold,.hold,some false⟩,
  ⟨48,47,2,1,45,.hold,.hold,.pop,.hold,.hold,.hold,some false⟩,
  ⟨49,47,6,0,45,.hold,.hold,.pop,.hold,.hold,.hold,some true⟩]

def test (s : State) (e : Edge) : Bool :=
  if e.owner == s.pc then
    let x := match e.lane with
      | 0 => s.x
      | 1 => s.y
      | 2 => s.r
      | 3 => s.l
      | 4 => s.q
      | 5 => s.z
      | _ => []
    match e.skip with
    | 1 => !Tape.top x
    | 2 => x.isEmpty
    | _ => true
  else false

def change (b : Bits) : Edit → Option Bits
 | .hold => some b
 | .pop => if b.isEmpty then none else some b.tail
 | .push a => some (a::b)
def applyEdit (s : State) (a : Edge) : Option State := do
  let x ← change s.x a.x
  let y ← change s.y a.y
  let r ← change s.r a.r
  let l ← change s.l a.l
  let q ← change s.q a.q
  let z ← change s.z a.z
  return ⟨a.dest,x,y,r,l,q,z,match a.bit with | some b => s.o++[b] | none => s.o⟩

def first (s : State) := rules.find? (test s)
theorem last (s : State) (h : s.pc = 50) : first s = none := by
  obtain ⟨i,x,y,r,l,q,z,o⟩ := s
  change i=50 at h
  subst i; rfl

theorem identical (s : State) : tick s = (first s).bind (applyEdit s) := by
  obtain ⟨i,x,y,r,l,q,z,o⟩ := s
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases r with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases q with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases z with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases z with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases r with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases l with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases x with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases y with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases r with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · cases r with
    | nil => rfl
    | cons b u => cases b <;> rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  rfl

def payload (gap : Nat) (a : Edit) : Part :=
  ⟨gap,229,match a with | .pop => 9 | _ => 0,10,
   match a with | .push b => RouteCount.bit b | _ => []⟩
def plan (e : Edge) : Nat → List Edge → List Part
 | k,[] => [payload (k*3) e.x,payload 0 e.y,payload 0 e.r,payload 0 e.l,
             payload 0 e.q,payload 0 e.z,payload 0 .hold]
 | k,a::s => if a.owner == e.dest then
     ⟨k*3,3*(50-a.index)+11*a.lane-1,3*a.skip,2,[]⟩ :: plan e 0 s
   else plan e (k+1) s
def layout (e : Edge) : Line := ⟨e.lane != 6,e.index,plan e 1 rules,e.bit⟩
def compiled (e : Edge) := lower (layout e)
theorem listing : rules.map layout = RouteLines.listing := by rfl
theorem program : RouteLines.program = rules.map compiled := by
  rw [RouteLines.program,← listing,List.map_map]; rfl

#print axioms identical
#print axioms listing
#print axioms program
end RouteEdges
