import RelayShortDepth

/- Extract a version and an initial state from the bounded prefix.
   Equality on the cone is enough. An arbitrary malformed input may
   also be accepted by this total extension. -/
namespace Relay.ShortHeader
open Bare Bare.Tree Input Contract
open ShapeCode (clip)
open Blocks (digit Version)
open Search (Bits)
open Extract (gap)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {d n : Nat} {t a : Tree} {r : Bits} {v : Version}

def version (xs : List Tree) : Version :=
  if xs.head?=(digit .relay false).head? ∨ xs.head?=(digit .relay true).head?
  then .relay else .balanced

theorem front (v : Version) (b : Bool) (xs : List Tree) :
    version (digit v b ++ xs) = v := by
  cases v <;> cases b <;>
    simp [version,digit,Blocks.compact,letters,tile,mass] <;> decide

def select (n : Nat) (l : List Tree) : Option (Version × Nat) := do
  let z := Extract.run l
  let k := (z.1-27)/5
  let xs := z.2.drop 52
  let v := version xs
  let (s,_) ← Parse.blocks v k xs
  return (v,Trailer.state n s)

theorem encoded (n : Nat) (u : 0<r.length) (xs : List Tree) (v : Version) :
    select n (band v r ++ xs)=some (v,Trailer.state n r) := by
  have j : (27+5*r.length-27)/5=r.length := by omega
  have b : version (r.flatMap (digit v) ++ xs)=v := by
    cases r with
    | nil => cases u
    | cons h r => rw [List.flatMap_cons,List.append_assoc,front]
  simp only [select,band,List.append_assoc,Extract.measured,j,List.drop_left' Extract.gapSize,
    b,Parse.rom,Option.bind_eq_bind,Option.bind]
  rfl

def bank : Tree → Option Tree
  | app _ (app (app S S) t) => some t
  | app _ (app (app S (app _ _)) (app (app S S) t)) => some t
  | _ => none

def read (n : Nat) (x : Tree) := (bank x).bind (fun t => select n ((cells t).drop 141))

theorem direct (x t : Tree) (j : Nat) :
    bank (clip (j+5) (app x (BinaryShell.data t))) = some (clip (j+3) t) := by
  change bank (clip (j+5) (app x (app (app S S) t))) = _
  simp only [clip];rfl

theorem padded (x t : Tree) (j : Nat) :
    bank (clip (j+5) (app x (Boot.pad t))) = some (clip (j+2) t) := by
  change bank (clip (j+5) (app x (app (app S (app _ _)) (app (app S S) t)))) = _
  simp only [clip,keepS];rfl

theorem outer {ys : List Tree} (p : args t []=ys++[a]) :
    t=app (chain S ys) a := by
  have e : chain S (args t [])=t := Contract.build t []
  rw [p,← Growth.cat] at e
  exact e.symm

def observe (n : Nat) (x : Tree) := read n (clip (bound n+5) x)

theorem onBank (w : Bits) (h : t≠S) (g : Trailer.Allowed n r.length) (u : 0<r.length)
    (v : Version) (x : Tree) (ys : List Tree)
    (k : let z := load (Compile.data v r w) t
         args x []=ys++[BinaryShell.data z] ∨ args x []=ys++[Boot.pad z]) :
    observe n x=some (v,Trailer.state n r) := by
  unfold observe read
  rcases k with q|q
  · rw [outer q,direct,Option.bind_some]
    obtain ⟨xs,e⟩ := segment w h g (Nat.le_add_right (bound n) 3) v
    exact (congrArg (select n) e).trans (encoded n u xs v)
  · rw [outer q,padded,Option.bind_some]
    obtain ⟨xs,e⟩ := segment w h g (Nat.le_add_right (bound n) 2) v
    exact (congrArg (select n) e).trans (encoded n u xs v)

#print axioms Relay.ShortHeader.front
#print axioms Relay.ShortHeader.encoded
#print axioms Relay.ShortHeader.direct
#print axioms Relay.ShortHeader.padded
#print axioms Relay.ShortHeader.onBank
end Relay.ShortHeader
