import RelayIdentity
import RelayExtract

/- A common free descendant forces equality of the complete initial data.
   The reader is given neither the version nor the number of states. -/
namespace Relay.Separation
open Bare Bare.Tree Input Compile Extract
open Blocks (digit Version trailer)
open ROM (Machine)
open Search (Bits)
set_option maxHeartbeats 1350000
set_option maxRecDepth 8192
variable {n m : Nat}

def version (xs : List Tree) : Version :=
  if xs.head?=(digit .relay false).head? ∨ xs.head?=(digit .relay true).head?
  then .relay else .balanced

theorem front (v : Version) (b : Bool) (xs : List Tree) :
    version (digit v b ++ xs) = v := by
  cases v <;> cases b <;>
    simp [version,digit,Blocks.compact,letters,tile,mass] <;> decide

def unpack (xs : List Tree) : Option (Version × Bits × Bits) := do
  let a := run (xs.drop 141)
  let k := (a.1-27)/5
  let u := a.2.drop 52
  let v := version u
  let (r,m) ← Parse.blocks v k u
  let t := m.drop 21
  let w ← Parse.tape v (t.length+1) t
  return (v,r,w)

theorem dataRead (v : Version) (r w : Bits) (xs : List Tree) (e : 0<r.length) :
    unpack (Compile.data v r w ++ xs) = some (v,r,w) := by
  have j : (27+5*r.length-27)/5=r.length := by omega
  have t := Parse.sufficient v w (Parse.finish ++ ([A] ++ xs))
  have g (ys : List Tree) : version (r.flatMap (digit v) ++ ys) = v := by
    cases r with
    | nil => cases e
    | cons b r => rw [List.flatMap_cons,List.append_assoc,front]
  rw [unpack,expand]
  simp only [List.append_assoc,List.drop_left' (preSize _),measured,j,
    List.drop_left' gapSize,g,Parse.rom,List.drop_left' skipSize,
    Option.bind_eq_bind,Option.bind]
  rw [Parse.tapeOK v w _ _ (Nat.lt_succ_of_le t)]
  rfl

def readRaw (t : Tree) := (memory t).bind fun b => unpack (cells b)
theorem recover (v : Version) (r w : Bits) (t : Tree)
    (e : 0<r.length)
    (c : Tree) (shape : ∃ (ys : List Tree) (cap : Tree), Free.Path (Orientation.bottom c) cap ∧
      let u := load (Compile.data v r w) cap
      (ys.length=2 ∧ args t []=ys++[BinaryShell.data u]) ∨
      (3≤ys.length ∧ args t []=ys++[Boot.pad u])) :
    readRaw t = some (v,r,w) := by
  obtain ⟨ys,cap,d,h⟩ := shape
  have b : memory t = some (load (Compile.data v r w) cap) := by
    rcases h with ⟨l,a⟩|⟨l,a⟩
    · exact direct l a
    · exact padded l a
  rw [readRaw,b,Option.bind_some,cellsLoad _ (capNe d)]
  exact dataRead v r w (cells cap) e

theorem physical (v : Version) (p : Fin n) (M : Machine n) (w : Bits) {t : Tree}
    (h : Free.Path (machine v (Identity.rom p M) w) t) :
    readRaw t = some (v,Identity.rom p M,w) := by
  have z : 0 < (Identity.rom p M).length := by
    rw [Identity.rom,Cycle.image,List.length_append,Trailer.length,Trailer.width]
    omega
  exact recover v _ w t z (controller v) (Preserve.physical v p M (trailer p) w t h)

theorem common (v u : Version) (p : Fin n) (M : Machine n) (w : Bits)
    (q : Fin m) (N : Machine m) (x : Bits) {t : Tree}
    (h : Free.Path (machine v (Identity.rom p M) w) t)
    (k : Free.Path (machine u (Identity.rom q N) x) t) :
    v=u ∧ w=x ∧ n=m ∧ HEq p q ∧ HEq M N := by
  have a := physical v p M w h
  have b := physical u q N x k
  obtain ⟨g,joint⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans b))
  obtain ⟨e,r⟩ := Prod.mk.inj joint
  have d := Identity.arity p M q N e
  subst m
  obtain ⟨i,j⟩ := Identity.same p M q N e
  exact ⟨g,r,rfl,heq_of_eq i,heq_of_eq j⟩

#print axioms Relay.Separation.front
#print axioms Relay.Separation.dataRead
#print axioms Relay.Separation.recover
#print axioms Relay.Separation.physical
#print axioms Relay.Separation.common
end Relay.Separation
