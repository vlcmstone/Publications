import RelayJointGraph

/- Each list [f₁,...,fₖ] denotes the one-hole context f₁ (… (fₖ ·)).
   No inspection of the tree filling the hole takes place. -/
namespace Relay.Context
open Bare Bare.Tree OutputGuard
open Input (Static D3 load chunk raw)
open Blocks (Version digit fee)
open Standard (Words)
open Syntax (code)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def fill (l : List Tree) (t : Tree) := l.foldr app t
def printCtx (l : List Tree) := l.flatMap (fun f => true :: code f)
theorem composition (l r : List Tree) (t : Tree) : fill (l++r) t = fill l (fill r t) := by
  simp only [fill,List.foldr_append]
theorem injective (l : List Tree) : Function.Injective (fill l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons f l ih =>
    intro x y g
    exact ih (app.inj (show app f (fill l x) = app f (fill l y) from g)).2
theorem print (l : List Tree) (t : Tree) :
    code (fill l t) = printCtx l ++ code t := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    change code (app f (fill l t)) = _
    simp only [Syntax.code,Syntax.pair,ih,printCtx,List.flatMap_cons,List.cons_append,List.append_assoc]

def spine (l : List Tree) := l.flatMap (fun x => [D3 x,T,S])
theorem plug (l : List Tree) (t : Tree) : fill (spine l) t = load l t := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change Input.cell x (fill (spine l) t) = _
    rw [ih]
    rfl
theorem chunks (l : List Tree) : printCtx (spine l) = l.flatMap chunk := by
  have g := print (spine l) S
  rw [plug,Input.loadCode] at g
  exact List.append_cancel_right g.symm

def cells (v : Version) (w : Words) := (raw w).flatMap (digit v)
def insert (v : Version) (b : Bool) := spine (cells v (LinearBridge.block b))
def jacket (v : Version) (c : Static) :=
  [app (app S (BinaryShell.program c.program)) (Boot.marker 0),T] ++
    spine (c.bank ++ cells v LinearBridge.introBits)
def place (v : Version) (w : Words) (t : Tree) := w.foldr (fun b => fill (insert v b)) t
theorem cost (v : Version) (b : Bool) :
    (printCtx (insert v b)).length = fee v * 26 := by
  have d (w : Words) :
      (w.flatMap (digit v)).flatMap chunk = w.flatMap (Blocks.slice v) := by
    induction w <;> simp [Blocks.slice, *]
  have e (w : Words) : (raw w).length = 2*w.length := by
    unfold raw
    induction w <;> simp [*]
    omega
  rw [insert,chunks,cells,d,Blocks.cost,e,show (LinearBridge.block b).length=13 by rfl]

theorem sizes (b : Bool) :
    (printCtx (insert .relay b)).length = 23712 ∧
    (printCtx (insert .balanced b)).length = 16848 := by
  exact ⟨cost .relay b,cost .balanced b⟩
theorem pile (v : Version) (w : Words) (t : Tree) :
    place v w t = load (cells v (w.flatMap LinearBridge.block)) t := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change fill (insert v b) (place v w t) = _
    rw [insert,plug,ih,List.flatMap_cons]
    simp only [cells,raw,List.flatMap_append,Compile.concat]
theorem full (v : Version) (c : Static) (w : Words) :
    fill (jacket v c) (place v w c.bottom) = Transfer.tree v c w := by
  rw [jacket,composition,plug,pile]
  change Boot.seed c.program (load _ (load _ c.bottom)) = _
  unfold Transfer.tree Blocks.seed Blocks.body Standard.input LinearBridge.literal
  simp only [cells,raw,List.flatMap_append,Compile.concat]

#print axioms Relay.Context.composition
#print axioms Relay.Context.injective
#print axioms Relay.Context.print
#print axioms Relay.Context.plug
#print axioms Relay.Context.chunks
#print axioms Relay.Context.cost
#print axioms Relay.Context.sizes
#print axioms Relay.Context.pile
#print axioms Relay.Context.full
end Relay.Context
