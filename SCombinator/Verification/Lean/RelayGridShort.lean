import RelayGridShort0
import RelayGridShort1
import RelayGridShort2
import RelayGridShort3
import RelayGridShort4
import RelayGridShort5
import RelayGridShort6
import RelayGridShort7
import RelayGridShort8
import RelayGridShort9
import RelayGridShort10
import RelayGridShort11

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem allLayers : Layers.Finite .balanced :=
  complete ⟨(redeem .balanced 46 [] True.intro),line45,(redeem .balanced 44 [] True.intro),line43,line42,(redeem .balanced 41 [] True.intro),line40,line39,line38,line37,line36,line35,line34,line33,line32,line31,line30,line29,line28,line27,line26,line25,line24,line23,line22,line21,line20,line19,line18,line17,line16,line15,line14,line13,line12,line11,line10,line9,line8,line7,line6,line5,line4,line3,line2,line1,(redeem .balanced 0 [] True.intro),True.intro⟩

#print axioms Relay.Grid.Short.allLayers
end Relay.Grid.Short
