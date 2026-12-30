import F50Interpreter
import F50Candidate

/- One table is chosen for the interpreter. The additional index is
   ordinary data on the unchanged Standard.input channel. -/
namespace Fixed50.Index
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Observable (Computes)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

def encodeAt (p : Word) (c : Code) (x : Word) := Candidate.inputCode p (frame c x)
theorem joint (p : Word) : Primrec₂ (encodeAt p) :=
  (Result.prim p).comp₂ framePrim

def cap (c : Code) := Halting.unary (digits c).length ++ true::digits c
def headWord (p : Word) (c : Code) := channel p (Standard.input (cap c))
def letter (b : Bool) := Input.raw (LinearBridge.block b)
theorem separate (p : Word) (c : Code) (x : Word) :
    channel p (Standard.input (frame c x)) = headWord p c ++ x.flatMap letter := by
  have t : frame c x=cap c ++ x := by simp [frame,put,cap,List.append_assoc]
  have u : Input.raw (x.flatMap LinearBridge.block)=x.flatMap letter := by
    clear t
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      unfold Input.raw at *
      rw [List.flatMap_append,ih]; rfl
  change channel p (Input.raw (LinearBridge.literal (frame c x))) =
    channel p (Input.raw (LinearBridge.literal (cap c))) ++ x.flatMap letter
  rw [t,← u]
  simp only [channel,Input.raw,LinearBridge.literal,List.flatMap_append,
    List.append_assoc,List.cons_append]

theorem blocks (b : Bool) : (letter b).length=26 := by cases b <;> rfl'
theorem indexedFold (p : Word) (c : Code) (x : Word) :
    tree p (frame c x) =
    outer ((headWord p c).foldr bit ((x.flatMap letter).foldr bit Z)) := by
  rw [tree,fold,separate,List.foldr_append]
theorem indexedSize (p : Word) (c : Code) (x : Word) :
    let a := tree p (frame c x)
    SizeH.nodes a=1315677+1296*p.length+16848*(2*(digits c).length+3+x.length) ∧
    height a=4347+60*p.length+780*(2*(digits c).length+3+x.length) := by
  have r := Observable.physicalSize p (frame c x)
  rw [length] at r
  dsimp only
  constructor <;> omega

theorem rebase {a : Tree} {f g : Word →. Word} {x y : Word}
    (h : Computes a f x) (e : f x=g y) : Computes a g y := by
  refine ⟨h.active,?_,?_,h.persistent,?_,h.agreement,?_,?_⟩
  · simpa only [e] using h.decoded
  · simpa only [e] using h.unrestricted
  · simpa only [e] using h.finiteState
  · simpa only [e] using h.success
  · simpa only [e] using h.divergence

def AllCodes (p : Word) := ∀ c x,
  Computes (tree p (frame c x)) (applyCode c) x

theorem indexedFunction {p : Word} (h : AllCodes p) (f : Word →. Word) :
    Partrec f ↔ ∃ c : Code, ∀ x, Computes (tree p (frame c x)) f x := by
  constructor
  · intro j
    obtain ⟨c,r⟩ := indexOf j
    exact ⟨c,fun x => rebase (h c x) (resultOf r x)⟩
  · rintro ⟨c,d⟩
    apply (sectionRec c).of_eq
    intro x
    exact Part.ext (fun y => ((h c x).decoded y).trans ((d x).decoded y).symm)

theorem oneTable :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Primrec₂ (encodeAt p) ∧
      (∀ w, Candidate.SameSeed q T interpreter w) ∧
      AllCodes p ∧
      ∀ f : Word →. Word, Partrec f ↔
        ∃ c : Code, ∀ x, Computes (tree p (frame c x)) f x := by
  obtain ⟨n,T,q,s⟩ := (Candidate.criterion interpreter).mp interpreterRec
  let p := file q (Blocks.twin T)
  have t : AllCodes p := fun c x =>
    rebase (s (frame c x)).functional (evalAt c x)
  exact ⟨n,T,q,joint p,s,t,indexedFunction t⟩

end

#print axioms Fixed50.Index.joint
#print axioms Fixed50.Index.separate
#print axioms Fixed50.Index.blocks
#print axioms Fixed50.Index.indexedFold
#print axioms Fixed50.Index.indexedSize
#print axioms Fixed50.Index.rebase
#print axioms Fixed50.Index.indexedFunction
#print axioms Fixed50.Index.oneTable
end Fixed50.Index
