import RelaySyntax
import RelayBoot
import PostBridge

/- Five-stack Relay, DirectSelect 166fc355e. The static controller and the
   bank outside the raw tape are parameters here, independent of that tape. -/
namespace Relay.Input
open Bare Bare.Tree OutputGuard Syntax
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def raw (x : Bits) : Bits := x.flatMap (fun b => [true,b])
theorem readRaw (x : Bits) : LogProof.readTape (raw x) = x := by
  induction x with
  | nil => rfl
  | cons b x ih => change b :: LogProof.readTape (raw x) = _; rw [ih]
theorem frames (x : Bits) : ReadoutH.frame x = raw x ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (fun s => true::b::s) ih
theorem sameTape (x : Bits) :
    PostBridge.feed (ReadoutH.frame x) = PostBridge.feed (raw x) := by
  induction x with
  | nil => funext i; cases i <;> rfl
  | cons b x ih => exact congrArg (fun s => PostBridge.more true (PostBridge.more b s)) ih
open PostBridge in
theorem bridge {n} (M : P n) (q : Fin n) (x y : Bits) :
    Graph M q x y ↔
      LogProof.Result (compile M) (Contract.input (base q) (raw x)) y := by
  unfold Graph
  dsimp only
  rw [sameTape,hd,tl]
  exact ⟨fun h => realize h (l:=[]) rfl rfl,fun ⟨i,h⟩ => reflect (l:=[]) i h⟩

def U (x : Tree) := app S x
def D3 (x : Tree) := U (U (U x))
def I (h : Tree) (r : List Tree) := r.foldr (fun b w => app (U (U w)) b) h
def op (h : Tree) (r : List Tree) := r.foldl (fun w b => I w [S,T,D3 b]) h
def A := BinaryShell.A
def baseTree := app (app S (app (app S T) S)) S
def B := I baseTree [D3 S]
def G := I baseTree [U F]
def mass (a : Tree) : Nat → List Tree
  | 0 => []
  | 1 => [a]
  | n+2 =>
    if (n+2)%2=1 then [op a (mass a ((n+1)/2))] else mass a (n+1) ++ [a]
termination_by n => n
decreasing_by all_goals omega

def tile (h s k : Nat) :=
  [op B (mass B (h+s+1) ++ [G,B,op A (List.replicate s A)])] ++
    List.replicate s B ++ List.replicate (h+1+k-s) A
def letters (b : Bool) :=
  bif b then tile 1 0 2 ++ tile 2 2 3 else tile 1 1 2 ++ tile 2 1 3
def cell (a r : Tree) := app (D3 a) (app T (app S r))
def load (l : List Tree) (r : Tree) := l.foldr cell r
def chunk (a : Tree) := true :: (code (D3 a) ++ (true :: (code T ++ [true,false])))
def block (b : Bool) := (letters b).flatMap chunk
def header (p : Tree) :=
  true :: (code (app (app S (BinaryShell.program p)) (Boot.marker 0)) ++ (true :: code T))
structure Static where
  program : Tree
  bank : List Tree
  bottom : Tree
def bank (c : Static) (x : Bits) := c.bank ++ x.flatMap letters
def rhs (c : Static) (x : Bits) := load (bank c x) c.bottom
def seed (c : Static) (x : Bits) := Boot.seed c.program (rhs c x)
def intro (c : Static) := header c.program ++ c.bank.flatMap chunk

theorem cellCode (a r : Tree) : code (cell a r) = chunk a ++ code r := by
  simp [cell,chunk,Syntax.code,pair,List.append_assoc]
theorem loadCode (l : List Tree) (r : Tree) :
    code (load l r) = l.flatMap chunk ++ code r := by
  induction l with
  | nil => rfl
  | cons b s ih =>
    change code (cell b (load s r)) = _
    rw [cellCode,ih,List.flatMap_cons,List.append_assoc]
theorem seedCode (p r : Tree) : code (Boot.seed p r) = header p ++ code r := by
  simp only [Boot.seed,BinaryShell.data,header,Syntax.code,pair,List.cons_append,List.append_assoc]
theorem substitution (c : Static) (x : Bits) :
    code (seed c x) = intro c ++ x.flatMap block ++ code c.bottom := by
  have t : (x.flatMap letters).flatMap chunk = x.flatMap block := by
    induction x <;> simp [*,block]
  rw [seed,seedCode,rhs,loadCode,bank,List.flatMap_append,t,intro]
  simp only [List.append_assoc]

theorem primRaw : Primrec raw :=
  Primrec.list_flatMap (g:=fun (_ : Bits) b => [true,b]) Primrec.id
    ((Primrec.dom_bool (fun b => [true,b])).comp Primrec.snd).to₂
theorem encoder (c : Static) : Primrec (fun x => code (seed c x)) :=
  (Primrec.list_append.comp
    (Primrec.list_append.comp (.const (intro c))
      (Primrec.list_flatMap (g:=fun (_ : Bits) b => block b)
        Primrec.id ((Primrec.dom_bool block).comp Primrec.snd).to₂))
    (.const (code c.bottom))).of_eq (fun x => (substitution c x).symm)
theorem lengthCode (t : Tree) : (code t).length = SizeH.nodes t := by
  induction t <;> simp [Syntax.code,pair,SizeH.nodes, *]
def charge (l : List Tree) := (l.map (fun t => SizeH.nodes t + 13)).sum
theorem chargeEq (l : List Tree) : (l.flatMap chunk).length = charge l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [chunk,charge,lengthCode,D3,U,SizeH.nodes,T]
    omega
theorem blockSize (b : Bool) : (block b).length = 912 := by
  rw [block,chargeEq]
  cases b <;> simp [letters,tile,mass] <;> decide
theorem cost (x : Bits) : (x.flatMap block).length = 912*x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.flatMap_cons,List.length_append,blockSize,ih,List.length_cons]
    omega
theorem size (c : Static) (x : Bits) :
    SizeH.nodes (seed c x) = SizeH.nodes (seed c []) + 912*x.length := by
  rw [← lengthCode,← lengthCode,substitution,substitution]
  simp only [List.length_append,cost,List.length_nil]
  omega
theorem framed (c : Static) (x : Bits) :
    SizeH.nodes (seed c (raw x)) = SizeH.nodes (seed c []) + 1824*x.length := by
  have e : (raw x).length = 2*x.length := by
    unfold raw
    induction x <;> simp [*]
    omega
  rw [size,e]
  omega

#print axioms Relay.Input.readRaw
#print axioms Relay.Input.frames
#print axioms Relay.Input.sameTape
#print axioms Relay.Input.bridge
#print axioms Relay.Input.substitution
#print axioms Relay.Input.primRaw
#print axioms Relay.Input.encoder
#print axioms Relay.Input.blockSize
#print axioms Relay.Input.size
#print axioms Relay.Input.framed
end Relay.Input
