import RelayParse


/- Offset calculation and decoding of a bank, independently of its final tail. -/
namespace Relay.Extract
open Bare Bare.Tree OutputGuard Input Blocks
open Compile (data romEnd internal)
open Search (Bits)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def pre (k : Nat) := Header.headPart ++ Hold.whole 9 ++ [Hold.P (25+5*k),B]
def gap := Hold.whole 5 ++ Hold.whole 3 ++ Hold.whole 10 ++ [A] ++ internal ++ [A]
def romGap := romEnd 1 ++ [A]

theorem preSize (k : Nat) : (pre k).length=141 := by
  have a : Header.headPart.length=126 := by rfl
  rw [pre,List.length_append,List.length_append,a]
  rfl
theorem gapSize : gap.length=52 := by rfl
theorem skipSize : romGap.length=21 := by rfl
theorem expand (v : Version) (r w : Bits) :
    data v r w =
    pre r.length ++ (List.replicate (27+5*r.length) A ++
    (gap ++ (r.flatMap (digit v) ++ (romGap ++ (w.flatMap (digit v) ++ (Parse.finish ++ [A])))))) := by
  unfold data Compile.front Compile.rear
  rw [Header.form]
  have e : 25+5*r.length+2=27+5*r.length := by omega
  simp only [Header.lanes,pre,gap,romGap,Parse.finish,Hold.whole,Packets.a,e,
    List.append_assoc,List.cons_append,List.nil_append]

def run : List Tree → Nat × List Tree
  | [] => (0,[])
  | a::xs => if a=A then ((run xs).1+1,(run xs).2) else (0,a::xs)

theorem different {u : Tree} (h : u ≠ A) (l : List Tree) : op u l ≠ A := by
  induction l generalizing u with
  | nil => exact h
  | cons y l ih =>
    apply ih (u:=I u [S,T,D3 y])
    intro e
    have d : S = T := (app.inj e).2
    cases d

theorem measured (k : Nat) (xs : List Tree) :
    run (List.replicate k A ++ (gap ++ xs)) = (k,gap ++ xs) := by
  induction k with
  | zero =>
    have e : Hold.P 5 ≠ A := different (u:=B) (by decide) _
    change run (Hold.P 5 :: _) = _
    rw [run,ite_eq_right e]
    rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,run,ite_eq_left rfl,ih]

instance (n k : Nat) : Decidable (Trailer.Allowed n k) := by
  unfold Trailer.Allowed
  infer_instance

def body (v : Version) (n : Nat) (xs : List Tree) : Option (Nat × Bits) :=
  let a := run (xs.drop 141)
  let k := (a.1-27)/5
  if a.1=27+5*k ∧ Trailer.Allowed n k then do
    let (r,m) ← Parse.blocks v k (a.2.drop 52)
    let p := Trailer.state n r
    let t := m.drop 21
    if p<n then do
      let w ← Parse.tape v (t.length+1) t
      return (p,w)
    else none
  else none

theorem decode (v : Version) (n : Nat) (r w : Bits) (xs : List Tree)
    (h : Trailer.Allowed n r.length) (z : Trailer.state n r < n) :
    body v n (data v r w ++ xs) = some (Trailer.state n r,w) := by
  have j : (27+5*r.length-27)/5=r.length := by omega
  have t := Parse.sufficient v w (Parse.finish ++ ([A] ++ xs))
  rw [body,expand]
  simp only [List.append_assoc,List.drop_left' (preSize _),measured,j,h,true_and,ite_true,
    List.drop_left' gapSize,Parse.rom,List.drop_left' skipSize,ite_eq_left z,
    Option.bind_eq_bind,Option.bind]
  rw [Parse.tapeOK v w _ _ (Nat.lt_succ_of_le t)]
  rfl

#print axioms Relay.Extract.preSize
#print axioms Relay.Extract.gapSize
#print axioms Relay.Extract.skipSize
#print axioms Relay.Extract.expand
#print axioms Relay.Extract.measured
#print axioms Relay.Extract.decode
end Relay.Extract
