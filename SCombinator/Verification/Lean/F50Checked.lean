import F50FirstGrid
import F50Tickets0
import F50Tickets1
import F50Tickets2
import F50Tickets3
import F50Tickets4
import F50Tickets5
import F50Tickets6
import F50Tickets7
import F50Tickets8
import F50Tickets9
import F50Tickets10
import F50Tickets11
import F50Tickets12
import F50Tickets13
import F50Tickets14
import F50Tickets15
import F50Tickets16
import F50Tickets17
import F50Tickets18
import F50Tickets19
import F50Tickets20
import F50Tickets21
import F50Tickets22
import F50Tickets23
import F50Tickets24
import F50Tickets25
import F50Tickets26
import F50Tickets27
import F50Tickets28
import F50Tickets29
import F50Tickets30
import F50Tickets31
import F50Tickets32
import F50Tickets33
import F50Tickets34
import F50Tickets35
import F50Tickets36
import F50Tickets37
import F50Tickets38
import F50Tickets39
import F50Tickets40
import F50Tickets41
import F50Tickets42
import F50Tickets43
import F50Tickets44
import F50Tickets45
import F50Tickets46

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem allPaid : Relay.Grid.All Paid 47 :=
  ⟨paid46,paid45,paid44,paid43,paid42,paid41,paid40,paid39,paid38,paid37,paid36,paid35,paid34,paid33,paid32,paid31,paid30,paid29,paid28,paid27,paid26,paid25,paid24,paid23,paid22,paid21,paid20,paid19,paid18,paid17,paid16,paid15,paid14,paid13,paid12,paid11,paid10,paid9,paid8,paid7,paid6,paid5,paid4,paid3,paid2,paid1,paid0,True.intro⟩

theorem laws : Boundaries.Reads ∧ Boundaries.Writes ∧ Boundaries.Finite :=
  complete initialQuestions allPaid

#print axioms Fixed50.Grid.allPaid
#print axioms Fixed50.Grid.laws
end Fixed50.Grid
