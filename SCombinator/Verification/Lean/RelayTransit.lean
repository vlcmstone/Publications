import RelayEnvelope
import RelayMachine

namespace Relay.Transit
open Bare Bare.Tree Engine Envelope Input Steps
open OutputGuard (T)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem p6_2_2 (x y z : Tree) :
    Path 2 2 (plain x y ⊛ t z) (x ⊛ t z) :=
  applyRule r6_2_2 Table.ok6 (slots x y z S S S S S)
theorem p9_2_2 (x y z : Tree) :
    Path 2 2 (view x (t y) ⊛ t z) (x ⊛ t z) :=
  applyRule r9_2_2 Table.ok9 (slots x y z S S S S S)
theorem p13_2_2 (x y z : Tree) :
    Path 2 2 (view x (d y) ⊛ t z) (y ⊛ t z) :=
  applyRule r13_2_2 Table.ok13 (slots x y z S S S S S)
theorem p17_2_2 (x y z : Tree) :
    Path 2 2 (view x (e y) ⊛ t z) (y ⊛ t z) :=
  applyRule r17_2_2 Table.ok17 (slots x y z S S S S S)
theorem p25_2_2 (x y z : Tree) :
    Path 2 2 (ret y (t x) ⊛ t z) (y ⊛ t z) :=
  applyRule r25_2_2 Table.ok25 (slots x y z S S S S S)
theorem p28_2_2 (x y z p : Tree) :
    Path 2 2 (ret y (rho p x) ⊛ t z) (p ⊛ t z) :=
  applyRule r28_2_2 Table.ok28 (slots x y z p S S S S)
theorem p33_2_6 (y z h : Tree) :
    Path 2 6 (K h y ⊛ t z) (h ⊛ ret y (t z)) :=
  applyRule r33_2_6 Table.ok33 (slots S y z S S h S S)
theorem p35_2_7 (x z q : Tree) :
    Path 2 7 (Y q x ⊛ t z) (q ⊛ t (bridge x z)) :=
  applyRule r35_2_7 Table.ok35 (slots x S z S q S S S)
theorem p6_2_7 (x y z : Tree) :
    Path 2 7 (plain x y ⊛ t z) (x ⊛ t z) :=
  applyRule r6_2_7 Table.ok6 (slots x y z S S S S S)
theorem p28_2_7 (x y z p : Tree) :
    Path 2 7 (ret y (rho p x) ⊛ t z) (p ⊛ t z) :=
  applyRule r28_2_7 Table.ok28 (slots x y z p S S S S)
theorem p7_3_3 (x y z : Tree) :
    Path 3 3 (plain x y ⊛ d z) (y ⊛ d z) :=
  applyRule r7_3_3 Table.ok7 (slots x y z S S S S S)
theorem p11_3_3 (x y z : Tree) :
    Path 3 3 (view x (t y) ⊛ d z) (y ⊛ d z) :=
  applyRule r11_3_3 Table.ok11 (slots x y z S S S S S)
theorem p15_3_3 (x y z : Tree) :
    Path 3 3 (view x (d y) ⊛ d z) (x ⊛ d z) :=
  applyRule r15_3_3 Table.ok15 (slots x y z S S S S S)
theorem p19_3_3 (x y z : Tree) :
    Path 3 3 (view x (e y) ⊛ d z) (y ⊛ d z) :=
  applyRule r19_3_3 Table.ok19 (slots x y z S S S S S)
theorem p21_3_3 (x z q : Tree) :
    Path 3 3 (Y q x ⊛ d z) (x ⊛ d z) :=
  applyRule r21_3_3 Table.ok21 (slots x S z S q S S S)
theorem p23_3_3 (y z h : Tree) :
    Path 3 3 (K h y ⊛ d z) (y ⊛ d z) :=
  applyRule r23_3_3 Table.ok23 (slots S y z S S h S S)
theorem p26_3_3 (x y z : Tree) :
    Path 3 3 (ret y (t x) ⊛ d z) (y ⊛ d z) :=
  applyRule r26_3_3 Table.ok26 (slots x y z S S S S S)
theorem p29_3_3 (x y z p : Tree) :
    Path 3 3 (ret y (rho p x) ⊛ d z) (y ⊛ d z) :=
  applyRule r29_3_3 Table.ok29 (slots x y z p S S S S)
theorem p38_3_3 (x y z : Tree) :
    Path 3 3 (bridge x z ⊛ d y) (x ⊛ d y) :=
  applyRule r38_3_3 Table.ok38 (slots x y z S S S S S)
theorem p32_3_5 (x p : Tree) :
    Path 3 5 (Orientation.bottom p ⊛ d x) (x ⊛ rho p x) :=
  applyRule r32_3_5 Table.ok32 (slots x S S p S S S S)
theorem p8_4_4 (x y z : Tree) :
    Path 4 4 (plain x y ⊛ e z) (y ⊛ e z) :=
  applyRule r8_4_4 Table.ok8 (slots x y z S S S S S)
theorem p12_4_4 (x y z : Tree) :
    Path 4 4 (view x (t y) ⊛ e z) (y ⊛ e z) :=
  applyRule r12_4_4 Table.ok12 (slots x y z S S S S S)
theorem p16_4_4 (x y z : Tree) :
    Path 4 4 (view x (d y) ⊛ e z) (x ⊛ e z) :=
  applyRule r16_4_4 Table.ok16 (slots x y z S S S S S)
theorem p20_4_4 (x y z : Tree) :
    Path 4 4 (view x (e y) ⊛ e z) (y ⊛ e z) :=
  applyRule r20_4_4 Table.ok20 (slots x y z S S S S S)
theorem p22_4_4 (x z q : Tree) :
    Path 4 4 (Y q x ⊛ e z) (x ⊛ e z) :=
  applyRule r22_4_4 Table.ok22 (slots x S z S q S S S)
theorem p24_4_4 (y z h : Tree) :
    Path 4 4 (K h y ⊛ e z) (y ⊛ e z) :=
  applyRule r24_4_4 Table.ok24 (slots S y z S S h S S)
theorem p27_4_4 (x y z : Tree) :
    Path 4 4 (ret y (t x) ⊛ e z) (y ⊛ e z) :=
  applyRule r27_4_4 Table.ok27 (slots x y z S S S S S)
theorem p30_4_4 (x y z p : Tree) :
    Path 4 4 (ret y (rho p x) ⊛ e z) (y ⊛ e z) :=
  applyRule r30_4_4 Table.ok30 (slots x y z p S S S S)
theorem p39_4_4 (x y z : Tree) :
    Path 4 4 (bridge x z ⊛ e y) (x ⊛ e y) :=
  applyRule r39_4_4 Table.ok39 (slots x y z S S S S S)
theorem p5_2_9 (x y h : Tree) :
    Path 2 9 (cell h x ⊛ y) (h ⊛ view x y) :=
  applyRule r5_2_9 Table.ok5 (slots x y S S S h S S)
theorem p5_3_9 (x y h : Tree) :
    Path 3 9 (cell h x ⊛ y) (h ⊛ view x y) :=
  applyRule r5_3_9 Table.ok5 (slots x y S S S h S S)
theorem p5_4_9 (x y h : Tree) :
    Path 4 9 (cell h x ⊛ y) (h ⊛ view x y) :=
  applyRule r5_4_9 Table.ok5 (slots x y S S S h S S)
theorem p10_5_5 (x y z p : Tree) :
    Path 5 5 (view x (t y) ⊛ rho p z) (x ⊛ rho p z) :=
  applyRule r10_5_5 Table.ok10 (slots x y z p S S S S)
theorem p14_5_5 (x y z p : Tree) :
    Path 5 5 (view x (d y) ⊛ rho p z) (y ⊛ rho p z) :=
  applyRule r14_5_5 Table.ok14 (slots x y z p S S S S)
theorem p34_5_6 (y z p h : Tree) :
    Path 5 6 (K h y ⊛ rho p z) (h ⊛ ret y (rho p z)) :=
  applyRule r34_5_6 Table.ok34 (slots S y z p S h S S)
theorem p31_7_8 (x q h Q : Tree) :
    Path 7 8 (Compile.line Q h q ⊛ t x) (Q ⊛ K h (Y q x)) :=
  applyRule r31_7_8 Table.ok31 (slots x S S S q h Q S)
theorem p1_8_9 (x h k : Tree) :
    Path 8 9 (I k [S,T,D3 h] ⊛ x) (k ⊛ cell h x) :=
  applyRule r1_8_9 Table.ok1 (slots x S S S S h S k)
theorem p2_8_2 (x : Tree) :
    Path 8 2 (A ⊛ x) (x ⊛ t x) :=
  applyRule r2_8_2 Table.ok2 (slots x S S S S S S S)
theorem p3_8_3 (x : Tree) :
    Path 8 3 (B ⊛ x) (x ⊛ d x) :=
  applyRule r3_8_3 Table.ok3 (slots x S S S S S S S)
theorem p4_8_4 (x : Tree) :
    Path 8 4 (G ⊛ x) (x ⊛ e x) :=
  applyRule r4_8_4 Table.ok4 (slots x S S S S S S S)
theorem p1_9_9 (x h k : Tree) :
    Path 9 9 (I k [S,T,D3 h] ⊛ x) (k ⊛ cell h x) :=
  applyRule r1_9_9 Table.ok1 (slots x S S S S h S k)
theorem p2_9_2 (x : Tree) :
    Path 9 2 (A ⊛ x) (x ⊛ t x) :=
  applyRule r2_9_2 Table.ok2 (slots x S S S S S S S)
theorem p3_9_3 (x : Tree) :
    Path 9 3 (B ⊛ x) (x ⊛ d x) :=
  applyRule r3_9_3 Table.ok3 (slots x S S S S S S S)
theorem p4_9_4 (x : Tree) :
    Path 9 4 (G ⊛ x) (x ⊛ e x) :=
  applyRule r4_9_4 Table.ok4 (slots x S S S S S S S)
theorem p18 (x y z p : Tree) :
    Path 5 5 (view x (e y) ⊛ rho p z) (y ⊛ rho p z) :=
  Envelope.sound Table.ok18 eighteen (slots x y z p S S S S)
theorem exampleEval : Machine.Eval G [] [B] true [] :=
  .peek (.right .hit)
#print axioms Relay.Transit.exampleEval
#print axioms Relay.Transit.p18
#print axioms Relay.Transit.p31_7_8
#print axioms Relay.Transit.p32_3_5
#print axioms Relay.Transit.p35_2_7
end Relay.Transit
