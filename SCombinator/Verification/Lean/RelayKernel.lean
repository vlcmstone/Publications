import GrowthLaw

/- Reflect an open head reduction, without ever inspecting a hole.  Labels
   describe ancestry from the outer call.  An unlabelled redex creates three
   unlabelled nodes.  The labels do not affect the erased S contraction. -/
namespace Relay
open Bare Bare.Tree Contract Growth
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

inductive Slot where
 | x | y | z | p | q | h | Q | k
inductive Form where
 | atom
 | hole (i : Slot)
 | pair (origin : List Nat) (a b : Form)
abbrev Env := Slot → Tree
def erase (v : Env) : Form → Tree
 | .atom => S
 | .hole i => v i
 | .pair _ a b => app (erase v a) (erase v b)
def clean : Form → Form
 | .pair _ a b => .pair [] (clean a) (clean b)
 | u => u
def mark : Form → Form
 | .pair _ a b => .pair [0] a b
 | u => u
def birth : Form → List Nat
 | .pair l _ _ => l
 | _ => []
def spawn (i : Nat) : List Nat → List Nat
 | [] => []
 | a::r => i::a::r
def guarded : Form → Bool
 | .pair .. | .hole .x | .hole .y => true
 | _ => false
def Ready (v : Env) := v .x ≠ S ∧ v .y ≠ S

theorem cleanErase (v : Env) (t : Form) : erase v (clean t) = erase v t := by
  induction t <;> simp_all [erase,clean]
theorem markErase (v : Env) (t : Form) : erase v (mark t) = erase v t := by
  cases t <;> rfl
theorem large {v : Env} (h : Ready v) {t : Form} (g : guarded t = true) :
    2 ≤ leaves (erase v t) := by
  have aux (a : Tree) (d : a ≠ S) : 2 ≤ leaves a := by
    cases a with
    | S => contradiction
    | app f x => rw [leaves]; exact Nat.add_le_add (positive f) (positive x)
  apply aux
  cases t with
  | atom => contradiction
  | pair => intro e; contradiction
  | hole i => cases i <;> first | contradiction | exact h.1 | exact h.2

def localStep (i : Nat) (m : List Nat) (f x : Form) : Option (Form × Form) :=
  match f with
  | .pair _ (.pair _ .atom a) b =>
    let k := spawn i m
    some (.pair k (.pair k a x) (.pair k b x),x)
  | _ => none

def tick (i : Nat) : Form → Option (Form × Form)
 | .pair m f x =>
   match localStep i m f x with
   | some a => some a
   | none => (tick i f).map fun a => (.pair m a.1 x,a.2)
 | _ => none

theorem localSound {i m f x u a} (e : localStep i m f x = some (u,a)) (v : Env) :
    H (erase v (.pair m f x)) = some (erase v u) ∧ third (erase v (.pair m f x)) = erase v a := by
  unfold localStep at e
  split at e
  · cases e; exact ⟨rfl,rfl⟩
  · contradiction

theorem tickSound {i t u a} (e : tick i t = some (u,a)) (v : Env) :
    H (erase v t) = some (erase v u) ∧ third (erase v t) = erase v a := by
  induction t generalizing u with
  | atom | hole => contradiction
  | pair m f x ih _ =>
    rw [tick] at e
    cases b : localStep i m f x with
    | some j =>
      rw [b] at e
      cases e
      exact localSound b v
    | none =>
      rw [b] at e
      cases c : tick i f with
      | none => rw [c] at e; contradiction
      | some z =>
        obtain ⟨r,s⟩ := z
        rw [c] at e
        cases e
        obtain ⟨h,g⟩ := ih c
        obtain ⟨a',b',_⟩ := delta h [erase v x]
        exact ⟨a',b'.trans g⟩

def play : Nat → Nat → Form → Option (Form × List Form)
 | 0,_,t => some (t,[])
 | n+1,i,t => do
    let (a,b) ← tick i t
    let (u,w) ← play n (i+1) a
    return (u,b::w)

inductive Trace : Tree → List Tree → Tree → Prop
 | nil (t) : Trace t [] t
 | next {t u z a w} : H t = some u → third t = a → Trace u w z → Trace t (a::w) z

variable {t u z : Tree} {w : List Tree}

theorem Trace.run (h : Trace t w u) :
    orbit t w.length = some u ∧ LeftmostH.iter t w.length = some u ∧ Free.Path t u := by
  have a : orbit t w.length = some u ∧ Free.Path t u := by
    induction h with
    | nil => exact ⟨rfl,.nil _⟩
    | next b _ _ ih => exact ⟨(Free.shift b _).trans ih.1,.more (Free.headStep b) ih.2⟩
  obtain ⟨r,b,c⟩ := RouteTheorem.earlier a.1 (Nat.le_refl _)
  rw [a.1] at b
  cases b
  exact ⟨a.1,c,a.2⟩

theorem Trace.grow (h : Trace t w u) (g : ∀ a ∈ w, 2 ≤ leaves a) :
    LargePath 2 w.length t u := by
  induction h with
  | nil => exact .nil _
  | next b e _ ih =>
    exact .go b (by unfold broad; rw [e]; exact g _ (by simp))
      (ih (fun a m => g a (List.mem_cons_of_mem _ m)))

theorem Trace.suffix (h : Trace t w u) (r : List Tree) : Trace (chain t r) w (chain u r) := by
  induction h with
  | nil => exact .nil _
  | next b e _ ih =>
    obtain ⟨p,q,_⟩ := delta b r
    exact .next p (q.trans e) ih

theorem playSound {n i f a xs} (e : play n i f = some (a,xs)) (v : Env) :
    xs.length = n ∧ Trace (erase v f) (xs.map (erase v)) (erase v a) := by
  induction n generalizing f i xs with
  | zero => cases e; exact ⟨rfl,.nil _⟩
  | succ n ih =>
    rw [play] at e
    cases b : tick i f with
    | none => rw [b] at e; contradiction
    | some z =>
      obtain ⟨d,y⟩ := z
      rw [b] at e
      cases c : play n (i+1) d with
      | none => simp [c] at e
      | some z =>
        obtain ⟨a',s⟩ := z
        simp [c] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨len,result⟩ := ih c
        obtain ⟨step,dup⟩ := tickSound b v
        exact ⟨by rw [List.length_cons,len],.next step dup result⟩

def takePrefix : Nat → Form → Option Form
 | 0,t => some t
 | n+1,.pair _ f _ => takePrefix n f
 | _,_ => none

theorem decompose {n f g} (e : takePrefix n f = some g) (v : Env) :
    ∃ r : List Tree, r.length = n ∧ erase v f = chain (erase v g) r := by
  induction n generalizing f with
  | zero => cases e; exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    cases f with
    | atom | hole => contradiction
    | pair _ f x =>
      obtain ⟨r,len,h⟩ := ih (f:=f) e
      exact ⟨r++[erase v x],by simp [len],by rw [erase,h,← cat]; rfl⟩

inductive Watch where
 | call | note | split
def alive (t : Form) := !(birth t).isEmpty
def checkRoots (k : Watch) (t : Form) : Bool :=
  alive t && match k,t with
  | .call,_ => true
  | .note,.pair _ f _ => alive f
  | .split,.pair _ f x => alive f && alive x
  | _,_ => false

structure Rule where
  input : Form
  output : Form
  steps : Nat
  extra : Nat
  watch : Watch := .call

def report (a : Rule) : Option Form := do
  let (t,w) ← play a.steps 1 (mark a.input)
  let p ← takePrefix a.extra t
  if checkRoots a.watch p && w.all guarded then return clean p else none

def RuleValid (a : Rule) := report a = some a.output

theorem openRule {a : Rule} (e : RuleValid a) (v : Env) (r : List Tree) :
    ∃ (w : List Form) (p f : Form) (tail : List Tree), play a.steps 1 (mark a.input) = some (f,w) ∧
      takePrefix a.extra f = some p ∧ checkRoots a.watch p = true ∧
      w.length = a.steps ∧ tail.length = a.extra ∧
      Trace (chain (erase v a.input) r) (w.map (erase v)) (chain (erase v a.output) (tail++r)) ∧
      (Ready v → LargePath 2 a.steps (chain (erase v a.input) r)
        (chain (erase v a.output) (tail++r))) := by
  unfold RuleValid report at e
  cases b : play a.steps 1 (mark a.input) with
  | none => rw [b] at e; contradiction
  | some z =>
    obtain ⟨f,w⟩ := z
    rw [b] at e
    cases c : takePrefix a.extra f with
    | none => simp [c] at e
    | some p =>
      change (takePrefix a.extra f).bind (fun p => if checkRoots a.watch p && w.all guarded then
        some (clean p) else none) = some a.output at e
      rw [c,Option.bind_some] at e
      split at e
      · rename_i h
        have out := Option.some.inj e
        obtain ⟨k,g⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨len,path⟩ := playSound b v
        obtain ⟨s,l,d⟩ := decompose c v
        rw [markErase,d,← cleanErase v p,out] at path
        have full := path.suffix r
        rw [cat] at full
        refine ⟨w,p,f,s,by first | exact b | rfl,by first | exact c | rfl,k,len,l,full,fun ready => ?_⟩
        rw [← len,← List.length_map (f:=erase v)]
        apply full.grow
        intro u hu
        obtain ⟨j,m,rfl⟩ := List.mem_map.mp hu
        exact large ready (List.all_eq_true.mp g j m)
      · contradiction

end Relay
#print axioms Relay.tickSound
#print axioms Relay.playSound
#print axioms Relay.Trace.run
#print axioms Relay.Trace.grow
#print axioms Relay.openRule
