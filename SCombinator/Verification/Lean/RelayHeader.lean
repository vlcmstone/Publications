import RelayHold

namespace Relay.Header
open Bare Bare.Tree Input Packets Rows Hold
open Blocks (Version)
open Access (Fetch)
open Digits (Skip)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def first := (guards .scan 0 0 rows).1.flatMap rawPacket
def headPart := first ++ a 30
def lanes (n : Nat) :=
  whole 9 ++ (whole (25+5*n) ++ (whole 5 ++ (whole 3 ++ whole 10)))
def toLane (j : Nat) := b (2*j) ++ [G]

theorem single (v : Version) (n j h : Nat)
    (w : width .scan j = 2) (u : edit holds j = .keep)
    (d : distance .scan .scan j (some n) - 1 = h) :
    rawPacket (lane v .scan holds (some n) 30 j) = a (if j=0 then 30 else 0) ++ whole h := by
  have t : holds.dest = Pc.scan := rfl
  simp only [rawPacket,lane,t,u,d,w,pushed,emitter,whole,P,pay,Hold.E,b,
    Bool.false_eq_true,ite_false,show Edit.keep ≠ Edit.pop by decide,
    List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem form (v : Version) (n : Nat) : initial v n = headPart ++ lanes n := by
  have r : distance .scan .scan 1 (some n) - 1 = 25+5*n := by
    change 10 - 2 + (18+5*n) - 1 = 25+5*n
    omega
  rw [initial,plan,List.flatMap_append]
  change first ++
    (List.map (lane v .scan holds (some n) 30) [0,1,2,3,4]).flatMap rawPacket =
    headPart ++ lanes n
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    single v n 0 9 rfl rfl rfl,single v n 1 (25+5*n) rfl rfl r,
    single v n 2 5 rfl rfl rfl,single v n 3 3 rfl rfl rfl,
    single v n 4 10 rfl rfl rfl,headPart,lanes,List.append_assoc,List.append_nil]
  rfl

theorem headerSkip : Skip headPart 47 := Segment.via 424 (by constructor <;> rfl')
theorem offset (j : Nat) (u : j<5) : off .scan j = 2*j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k+5 => omega
theorem link (j : Nat) (u : j<5) :
    Segment.Seg A (Access.address .scan j) headPart A (toLane j) [] := by
  intro l r bit out g
  change Machine.Eval A ((b (rows.length + off .scan j) ++ [G]) ++ l)
    (headPart ++ r) bit out
  rw [offset j u,b,List.replicate_add]
  have t := headerSkip (toLane j ++ l) r g
  change Machine.Eval A (b 47 ++ (toLane j ++ l)) (headPart ++ r) bit out at t
  simpa only [toLane,b,List.append_assoc,show rows.length = 47 by rfl] using t

theorem before {t x w z : List Tree} {d : Nat} (h : Skip t d) (k : Fetch x w z) :
    Fetch (t++x) (b d ++ w) z := by
  intro l bit out g
  rw [List.append_assoc]
  exact h (w++l) x (k l g)

#print axioms Relay.Header.single
#print axioms Relay.Header.form
#print axioms Relay.Header.headerSkip
#print axioms Relay.Header.link
#print axioms Relay.Header.before
end Relay.Header
