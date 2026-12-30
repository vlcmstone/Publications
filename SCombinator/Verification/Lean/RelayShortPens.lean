import RelayShortPen0
import RelayShortPen1
import RelayShortPen2
import RelayShortPen3
import RelayShortPen4
import RelayShortPen5
import RelayShortPen6

namespace Relay.Invoice.Short
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem writes : Bank.Writes .balanced := by
  apply complete
  intro j h
  match j with
  | 0 => exact .miss []
  | 1 => exact pay1
  | 2 => exact pay2
  | 3 => exact pay3
  | 4 => exact pay4
  | 5 => exact pay5
  | 6 => exact pay6
  | 7 => exact pay7
  | 8 => exact pay8
  | 9 => exact pay9
  | 10 => exact pay10
  | 11 => exact pay11
  | 12 => exact pay12
  | 13 => exact pay13
  | 14 => exact pay14
  | 15 => exact pay15
  | 16 => exact pay16
  | 17 => exact pay17
  | 18 => exact pay18
  | 19 => exact pay19
  | 20 => exact pay20
  | 21 => exact pay21
  | 22 => exact pay22
  | 23 => exact pay23
  | 24 => exact pay24
  | 25 => exact pay25
  | 26 => exact pay26
  | 27 => exact pay27
  | 28 => exact pay28
  | 29 => exact pay29
  | 30 => exact pay30
  | 31 => exact pay31
  | 32 => exact pay32
  | 33 => exact pay33
  | 34 => exact pay34
  | 35 => exact pay35
  | 36 => exact pay36
  | 37 => exact pay37
  | 38 => exact pay38
  | 39 => exact pay39
  | 40 => exact pay40
  | 41 => exact .miss []
  | 42 => exact pay42
  | 43 => exact pay43
  | 44 => exact .miss []
  | 45 => exact pay45
  | 46 => exact .miss []
  | n+47 => omega

#print axioms Relay.Invoice.Short.writes
end Relay.Invoice.Short
