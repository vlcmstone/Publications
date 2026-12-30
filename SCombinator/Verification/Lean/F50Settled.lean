import F50Collect
import F50Splice
import F50ChainBank
import F50ChainSource
import F50ChainColumn
import F50FirstGrid
import F50Tickets0
import F50Parts1
import F50Parts2
import F50Parts3
import F50Parts4
import F50Parts5
import F50Parts6
import F50Parts7
import F50Parts8
import F50Parts9
import F50Parts10
import F50Parts11
import F50Parts12
import F50Parts13
import F50Parts14
import F50Tickets15
import F50Tickets16
import F50Parts17
import F50Parts18
import F50Parts19
import F50Parts20
import F50Parts21
import F50Parts22
import F50Parts23
import F50Parts24
import F50Parts25
import F50Parts26
import F50Parts27
import F50Parts28
import F50Parts29
import F50Parts30
import F50Parts31
import F50Parts32
import F50Parts33
import F50Parts34
import F50Parts35
import F50Parts36
import F50Parts37
import F50Parts38
import F50Parts39
import F50Parts40
import F50Tickets41
import F50Tickets42
import F50Tickets43
import F50Tickets44
import F50Tickets45
import F50Tickets46

/- Only applications of the exported declarations. Each leaf proves the
   proposition for its own position in the physical action table.
   The original theorem Grid.allPaid is not used in either body. -/
namespace Fixed50.Chain
open Fixed50.Parts

theorem discharged : Relay.Grid.All Grid.Paid 47 :=
  Grid.collect Grid.paid0 One.paid Item2.paid Item3.paid Item4.paid
    Item5.paid Item6.paid Item7.paid Item8.paid Item9.paid
    Item10.paid Item11.paid Item12.paid Item13.paid Item14.paid
    Grid.paid15 Grid.paid16 Item17.paid Item18.paid Item19.paid
    Item20.paid Item21.paid Item22.paid Item23.paid Item24.paid
    Item25.paid Item26.paid Item27.paid Item28.paid Item29.paid
    Item30.paid Item31.paid Item32.paid Item33.paid Item34.paid
    Item35.paid Item36.paid Item37.paid Item38.paid Item39.paid
    Item40.paid Grid.paid41 Grid.paid42 Grid.paid43 Grid.paid44
    Grid.paid45 Grid.paid46

theorem checked : Claim :=
  splice Physical.fold Physical.measures (@Grid.initialQuestions) discharged source bank transfer

#print axioms Fixed50.Chain.discharged
#print axioms Fixed50.Chain.checked
end Fixed50.Chain
