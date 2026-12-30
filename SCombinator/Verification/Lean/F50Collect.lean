import F50Grid

/- The order of the proof arguments follows the physical action numbers,
   starting at zero. The order of the inhabitants in All is reversed.
   This theorem is independent of every computation of a read or a write. -/
namespace Fixed50.Grid

theorem collect
    (p0 : Paid 0) (p1 : Paid 1) (p2 : Paid 2) (p3 : Paid 3)
    (p4 : Paid 4) (p5 : Paid 5) (p6 : Paid 6) (p7 : Paid 7)
    (p8 : Paid 8) (p9 : Paid 9) (p10 : Paid 10) (p11 : Paid 11)
    (p12 : Paid 12) (p13 : Paid 13) (p14 : Paid 14) (p15 : Paid 15)
    (p16 : Paid 16) (p17 : Paid 17) (p18 : Paid 18) (p19 : Paid 19)
    (p20 : Paid 20) (p21 : Paid 21) (p22 : Paid 22) (p23 : Paid 23)
    (p24 : Paid 24) (p25 : Paid 25) (p26 : Paid 26) (p27 : Paid 27)
    (p28 : Paid 28) (p29 : Paid 29) (p30 : Paid 30) (p31 : Paid 31)
    (p32 : Paid 32) (p33 : Paid 33) (p34 : Paid 34) (p35 : Paid 35)
    (p36 : Paid 36) (p37 : Paid 37) (p38 : Paid 38) (p39 : Paid 39)
    (p40 : Paid 40) (p41 : Paid 41) (p42 : Paid 42) (p43 : Paid 43)
    (p44 : Paid 44) (p45 : Paid 45) (p46 : Paid 46) : Relay.Grid.All Paid 47 :=
  ⟨p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,
   p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,
   p9,p8,p7,p6,p5,p4,p3,p2,p1,p0,True.intro⟩

#print axioms Fixed50.Grid.collect
end Fixed50.Grid
