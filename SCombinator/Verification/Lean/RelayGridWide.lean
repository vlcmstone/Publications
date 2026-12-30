import RelayGridWide0
import RelayGridWide1
import RelayGridWide2
import RelayGridWide3
import RelayGridWide4
import RelayGridWide5
import RelayGridWide6
import RelayGridWide7
import RelayGridWide8
import RelayGridWide9
import RelayGridWide10
import RelayGridWide11

namespace Relay.Grid.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem allLayers : Layers.Finite .relay :=
  complete ⟨(redeem .relay 46 [] True.intro),line45,(redeem .relay 44 [] True.intro),line43,line42,(redeem .relay 41 [] True.intro),line40,line39,line38,line37,line36,line35,line34,line33,line32,line31,line30,line29,line28,line27,line26,line25,line24,line23,line22,line21,line20,line19,line18,line17,line16,line15,line14,line13,line12,line11,line10,line9,line8,line7,line6,line5,line4,line3,line2,line1,(redeem .relay 0 [] True.intro),True.intro⟩

#print axioms Relay.Grid.Wide.allLayers
end Relay.Grid.Wide
