import WordMachine
import BinaryLift
/- The controller induction adapts BeaconController. Evaluation of each guard is
   solely by the three word rules. No output detector or fair path occurs in Total. -/
namespace WordMachine
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
open Beacon
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

abbrev Program := List Row
def env : Program → Env
 | [] => fun _ => (.S,false)
 | a::r => fun i => if i=r.length then (Bare.strip a.pen,a.bit.getD false) else env r i
def code : Program → Term
 | [] => atom 0
 | a::r => line r.length a (code r)
def boot (s : Program) (l : Wd) := Routes60.seed (code s) (cap (code s) S) [] l
def machine (s : Program) (l : Wd) := Beacon.put (env s) (boot s l)
def Valid (s : Program) := ∀ a ∈ s, Good a
def Agree (E : Env) (s : Program) := ∀ i, i<s.length → E i=env s i
variable {E : Env} {s t₁ : Program} {a : Row} {p q x : Term} {l r : Wd} {n : Nat} {w : List Bool}
theorem tailValid (v : Valid (a::s)) : Valid s := fun b h => v b (by simp [h])
theorem headValid (v : Valid (a::s)) : Good a := v a (by simp)
theorem next (a₀ : Agree E (a::s)) : Agree E s := by
 intro j h
 rw [a₀ j (by simp; omega)]
 simp [env,Nat.ne_of_lt h]
theorem firstFit (h : Agree E (a::s)) : Fits E s.length a.pen a.bit := by
 intro bit b
 simp [h s.length (by simp),env,b]
theorem well (v : Valid s) : Well (env s) := by
 induction s with
 | nil => exact fun _ => Lock.init
 | cons a r ih =>
   have g := headValid v
   intro i; simp only [env]; split
   · have h : Well (fun _ => (.S,false)) := fun _ => Lock.init
     rw [← ground (fun _ => (.S,false)) a.pen g.closed]
     exact fit h g.safe
   · exact ih (tailValid v) i
theorem codeOK (v : Valid s) : Ok (code s) := by
 induction s with
 | nil => exact .hole _
 | cons a s ih =>
   have h := headValid v
   have q : Ok (op B a.ask) := opOK B h.question
   have b : Ok (token s.length a.pen a.bit) := by
     cases a.bit with
     | none => exact h.safe
     | some => exact .hole _
   have f : Ok (install (op B a.ask) (rows (token s.length a.pen a.bit))) := inst q (by
     rw [rows]
     exact cons.mpr ⟨.one,cons.mpr ⟨.leaf,cons.mpr
       ⟨pair (single .one) (single (single b)) (by intro _; exact unaryFree _),Beacon.nil⟩⟩⟩)
   exact .app (pair .leaf (single (single f)) (by intro _ E i; simp [Beacon.put,Lock.core]))
     (pair .leaf (ih (tailValid v)) (by intro _ E i; simp [Beacon.put,Lock.core])) (by simp [t])
theorem bootOK (v : Valid s) (g : clean l) : Ok (boot s l) := by
 have b := WordMachine.codeOK v
 have f : Ok (Head45.d S) := single (.two (single .one) (unaryFree _))
 have a : Ok (cap (code s) S) := pair (.two (single .one) (unaryFree _))
   (single (.app (single (pair .leaf b (by intro _ E i; simp [Beacon.put,Lock.core]))) f (by simp [Head45.d]))) (by simp)
 have e := cellsOK a g
 exact .app oo (.app (pair .leaf (single b) (by simp)) (pair .leaf e (by intro _ E i; simp [Beacon.put,Lock.core])) (by simp [t])) (by simp [plain,t])

inductive Scan (r : Wd) : Program → Option Row → Prop
 | done : Scan r [] none
 | take {a : Row} {s : Program} : Test a r true → Scan r (a::s) (some a)
 | skip {a : Row} {s : Program} {j : Option Row} : Test a r false → Scan r s j → Scan r (a::s) j

theorem hit (g : Scan r s (some a)) (v : Valid s) (u : Agree E s) (h : Stored p r x) :
   ∃ z n, 14 ≤ n ∧ Pass E n (code s ⬝ t x) (p ⬝ t z) a.bit.toList ∧ Stored p (a.add++r) z := by
 induction s with
 | nil => cases g
 | cons b s ih =>
   cases g with
   | take y =>
     obtain ⟨z,k,f,d,m,_⟩ := shot (headValid v) (firstFit u) h y (code s)
     exact ⟨z,k,f,d,m⟩
   | skip y ys =>
     obtain ⟨z,k,f,d,_,eq⟩ := shot (headValid v) (firstFit u) h y (code s)
     specialize eq rfl
     subst z
     obtain ⟨j,i,_,e,b⟩ := ih ys (tailValid v) (next u)
     exact ⟨j,k+i,by omega,d.comp e,b⟩

theorem stop (g : Scan r s none) (v : Valid s) (u : Agree E s) (h : Stored p r x) :
   ∃ n, Pass E n (code s ⬝ t x) (atom 0 ⬝ t x) [] := by
 induction s with
 | nil => exact ⟨0,plainPass E (show Pre 0 (atom 0 ⬝ t x) (atom 0) (t x) from fun _ => ⟨_,rfl⟩)⟩
 | cons b s ih =>
   cases g with
   | skip y ys =>
     obtain ⟨z,k,_,d,_,eq⟩ := shot (headValid v) (firstFit u) h y (code s)
     specialize eq rfl
     subst z
     obtain ⟨i,e⟩ := ih ys (tailValid v) (next u)
     exact ⟨k+i,d.comp e⟩

inductive Run (s : Program) (l : Wd) : Nat → Wd → List Bool → Prop
 | zero : Run s l 0 l []
 | step {n : Nat} {r : Wd} {w : List Bool} {a : Row} :
     Run s l n r w → Scan r s (some a) → Run s l (n+1) (a.add++r) (w++a.bit.toList)
def Graph (s : Program) (l : Wd) (w : List Bool) := ∃ i r, Run s l i r w ∧ Scan r s none
def Total (s : Program) (l : Wd) :=
  ∀ i r w, Run s l i r w → ∃ j, Scan r s j

theorem progress (g : Run s l n r w) (v : Valid s) :
   ∃ x k, n ≤ k ∧ Pass (env s) k (boot s l) (code s ⬝ t x) w ∧ Stored (code s) r x := by
  induction g with
  | zero =>
    let p := code s
    let y := cells l (cap p S)
    have z : BinaryRoute.Pass BinaryRoute.RightQ 9 (plain p y) y := by
      intro _ a; cases a
      · exact ⟨9,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨8,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨7,by decide,fun _ => ⟨_,rfl⟩⟩
    have d := BinaryRoute.Rep.push (l:=[]) (p:=cap p S) (BinaryRoute.Pass.id BinaryRoute.RightQ (cap p S) 0) l
    rw [List.append_nil] at d
    exact ⟨plain p y,10,by omega,plainPass _ (show Pre 10 (boot s l) p (t (plain p y)) from
      fun _ => ⟨_,rfl⟩),_,BinaryRoute.Rep.pre d z⟩
  | step _ e ih =>
    obtain ⟨x,k,b,t,h⟩ := ih
    obtain ⟨y,i,d,u,m⟩ := hit e v (fun _ _ => rfl) h
    exact ⟨y,k+i,by omega,t.comp u,m⟩

theorem success (v : Valid s) (c : clean l) (g : Graph s l w) : Goal (machine s l) w := by
  obtain ⟨_,_,a,b⟩ := g
  obtain ⟨x,_,_,f,h⟩ := progress a v
  obtain ⟨_,j⟩ := stop b v (fun _ _ => rfl) h
  obtain ⟨_,q,o,y⟩ := (f.comp j) (well v) (init (bootOK v c) [] (by simp [Beacon.tail])) .nil
  have t₀ : Ok (t x) := q.2.1 _ (by simp [spine])
  simp only [List.append_nil,List.nil_append] at o
  exact ⟨_,_,.admin _ (fit (well v) t₀) o,y⟩

theorem source (v : Valid s) (c : clean l) (total : Total s l) :
    BinaryLift.Source (machine s l) (Graph s l) := by
  refine ⟨fun _ h => success v c h,?_⟩
  intro bad i
  have more (j : Nat) : ∃ r w, Run s l j r w := by
    induction j with
    | zero => exact ⟨_,_,.zero⟩
    | succ j ih =>
      obtain ⟨r,w,a⟩ := ih
      obtain ⟨b,h⟩ := total _ _ _ a
      cases b with
      | none => exact (bad ⟨w,j,r,a,h⟩).elim
      | some b => exact ⟨_,_,.step a h⟩
  obtain ⟨_,_,a⟩ := more (i+1)
  obtain ⟨x,k,d,g,_⟩ := progress a v
  obtain ⟨r,q,o,y⟩ := g (well v) (init (bootOK v c) [] (by simp [Beacon.tail])) .nil
  refine ⟨k,_,d,y,?_⟩
  have aux (a : Tree) (rs : List Tree) : LeftmostH.ar a ≤ LeftmostH.ar (chain a rs) := by
    induction rs generalizing a with
    | nil => exact Nat.le_refl _
    | cons b rs ih => exact Nat.le_trans (Nat.le_succ _) (ih (.app a b))
  apply Nat.le_trans _ (aux _ r)
  cases s
  · exact (by decide : 3 ≤ 7)
  · exact (by decide : 3 ≤ 4)
#print axioms hit
#print axioms stop
#print axioms progress
#print axioms success
#print axioms source
end WordMachine
