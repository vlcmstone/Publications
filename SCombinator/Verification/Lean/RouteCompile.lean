import RouteWriter
import RouteTransfer
import WordProgram

namespace RouteCompile
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed DoubleLog RestoreLog
open PowerWord BinaryPacket RouteParts RouteWriter WordMachine
open Bare (Tree)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
def Letter (x : Term) := Beacon.Ok x ∧ Closed x
def Forest (l : Wd) := Beacon.clean l ∧ Rank.Clean l
variable {x : Term} {u v l r : Wd}
@[simp] theorem cons (x : Term) (l : Wd) : Forest (x::l) ↔ Letter x ∧ Forest l := by
  simp [Forest,Letter,and_assoc,and_left_comm,and_comm]
@[simp] theorem cat (l r : Wd) : Forest (l++r) ↔ Forest l ∧ Forest r := by
  simp [Forest,and_assoc,and_left_comm]
@[simp] theorem nil : Forest [] := ⟨Beacon.nil,Rank.clNil⟩
@[simp] theorem plainA (n : Nat) : Forest (Indexed.os n) := ⟨Beacon.O _,Rank.clOs _⟩
@[simp] theorem plainB (n : Nat) : Forest (ls n) := ⟨Beacon.L _,Rank.clLs _⟩
@[simp] theorem cmdA : Letter a0 := ⟨Beacon.aa,Rank.clO⟩
@[simp] theorem cmdB : Letter b0 := ⟨Beacon.bb,Rank.clL⟩
@[simp] theorem cmdC : Letter g0 := ⟨Beacon.gg,Rank.clG⟩
@[simp] theorem nested (i : Dir) (h : Forest l) : Letter (op i l) :=
  ⟨Beacon.opOK _ h.1,Rank.cleanOp _ h.2⟩
theorem hom {i : Dir} {a b : Nat} (h : Hom i l a b) : Forest l := by
  induction h with
  | nil => exact nil
  | push _ _ ih it => exact (cons _ _).mpr ⟨nested _ ih,it⟩
@[simp] theorem number (i : Dir) (n : Nat) : Forest (mass i n) := by
  obtain ⟨_,_,p,_⟩ := numeric i n
  exact hom p
@[simp] theorem digit (i : Dir) (b : Bool) (p : Forest l) : Forest (PowerWord.digit i l b) := by
  cases b <;> simp [PowerWord.digit,p]
@[simp] theorem fast (i : Dir) (m n : Nat) : Forest (BinaryCount.fast i m n) := by
  induction m generalizing n with
  | zero => exact nil
  | succ m ih => cases n <;> simp [BinaryCount.fast,ih]
@[simp] theorem back (h k : Nat) : Forest (RouteParts.tail h k) := by simp [RouteParts.tail]
@[simp] theorem pieceOK (d n k : Nat) (f : Forest u) (g : Forest v) (a : Letter x) :
    Forest (tile u v d n k x) := by simp [BinaryPacket.tile,spec,BinaryPacket.payload,f,g,a]
@[simp] theorem inside (j : Stride.Digit) : Forest (inner j) := by simp [inner,give]
theorem join {α : Type} {f : α → Wd} (p : ∀ a, Forest (f a)) (s : List α) :
    Forest (s.flatMap f) := by
  induction s <;> simp [*]
@[simp] theorem digits (ds : List Stride.Digit) : Forest (emission ds) :=
  (cat _ _).mpr ⟨plainA _,join inside ds⟩
@[simp] theorem writes (c : Nat) (ts : List Part) : Forest (RouteWriter.rows c ts) := by
  induction ts generalizing c with
  | nil => exact nil
  | cons t ts ih =>
    rw [RouteWriter.rows]
    exact (cat _ _).mpr ⟨hom (spaceWeight _ _),(cat _ _).mpr ⟨by simp [piece],ih _⟩⟩
@[simp] theorem penOK (ts : List Part) : Letter (op A (body ts)) := by simp [RouteWriter.body]

structure Line where
  stack : Bool
  index : Nat
  parts : List Part
  bit : Option Bool
def lower (t : Line) : Row :=
  ⟨mass B (3*t.index+2) ++ (g0::(if t.stack then BinaryStack.probe else [b0,b0])),
    op A (body t.parts),RouteWriter.rows 0 t.parts,t.bit⟩
theorem good (t : Line) : Good (lower t) := by
  have p := penOK t.parts
  refine ⟨?_,p.1,p.2,RouteWriter.uniform _⟩
  apply And.left (b:=Rank.Clean (lower t).ask)
  change Forest (lower t).ask
  simp only [lower]
  split <;> simp [BinaryStack.probe]
theorem valid (ts : List Line) : WordMachine.Valid (ts.map lower) := by
  intro a h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact good _

open RouteCount
@[simp] theorem slotOK (h r k : Nat) (ds : Digits) : Forest (slot h r k ds) := by simp [slot]
@[simp] theorem bankOK (ds : Digits) : Forest (bank ds) := by
  have a : ∀ n : Nat, Forest (List.replicate n (lane ds)).flatten := by
    intro n; induction n with
    | zero => exact nil
    | succ n ih => rw [List.replicate_succ,List.flatten_cons]; exact (cat _ _).mpr ⟨slotOK _ _ _ _,ih⟩
  exact a 6
@[simp] theorem frontOK : Forest RouteCount.front := by simp [RouteCount.front,gap]
@[simp] theorem blockOK (b : Bool) : Forest (block b) := by simp [block,lane]
@[simp] theorem fixedOK : Forest suffix := by
  simp [suffix,bottom,ending,gap,lane]
def memory (w : List Bool) := w.flatMap block ++ suffix
theorem safe (w : List Bool) : Forest (memory w) :=
  (cat _ _).mpr ⟨join blockOK w,fixedOK⟩

theorem closeOK (h : Closed x) : Seal145.close x = x := by
  induction x with
  | S => rfl
  | atom => contradiction
  | ap a b i j => rw [Seal145.close,i h.1,j h.2]
theorem plug (E : Beacon.Env) (v : Term) (h : Forest l) :
    Beacon.put E (cells l v) = BinaryCount.plug l (Beacon.put E v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨g,f⟩ := (cons _ _).mp h
    change Bare.Tree.app (Beacon.put E (Head45.delta a))
      (.app OutputGuard.T (.app .S (Beacon.put E (cells l v)))) =
      BinaryCount.place a (BinaryCount.plug l (Beacon.put E v))
    have cl : Closed (Head45.delta a) := ⟨trivial,trivial,trivial,g.2⟩
    rw [BinaryCount.place,closeOK cl,Beacon.ground E _ cl,ih f]

def control (s : Program) := Beacon.put (env s) (code s)
theorem init (s : Program) (w : List Bool) :
    machine s (memory w) = BinaryShell.core (control s)
      (RouteCount.chain (BinaryCount.plug suffix (RouteCount.cap (control s))) w) := by
  have a := plug (env s) (Bank49.cap (code s) S) (safe w)
  have f : ∀ u, BinaryCount.plug (memory u) (RouteCount.cap (control s)) =
      RouteCount.chain (BinaryCount.plug suffix (RouteCount.cap (control s))) u := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [memory,List.flatMap_cons,List.append_assoc]
      change BinaryCount.plug (block b ++ memory u) _ = _
      rw [BinaryCount.plug,List.foldr_append]
      exact congrArg (BinaryCount.plug (block b)) ih
  change BinaryShell.core (control s) (Beacon.put (env s) (cells (memory w) (Bank49.cap (code s) S))) = _
  rw [a]
  exact congrArg _ (f w)

theorem simulate (ts : List Line) (w : List Bool)
    (total : Total (ts.map lower) (memory w)) :
    RouteTransfer.Sim (control (ts.map lower)) w (Graph (ts.map lower) (memory w)) := by
  have h := source (valid ts) (safe w).1 total
  rw [init] at h
  exact h
#print axioms good
#print axioms safe
#print axioms init
#print axioms simulate
end RouteCompile
