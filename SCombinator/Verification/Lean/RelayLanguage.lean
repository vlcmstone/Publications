import RelayProduct

/- Each edge supplies an increment word, a destination and a tag.
   Tags 2 and 3 are respectively the short and long probes.
   A short probe contributes one unit. A long probe pays the accumulated
   units on its seventeenth letter and clears the counter. Three consecutive
   short probes finish on the last letter of the third probe. -/
namespace Relay.Language
open Product
set_option maxHeartbeats 4800000
set_option maxRecDepth 12288

abbrev Arc := Nat × Nat × List Bool
def entries : Nat → List (Nat × Nat)
  | 0 => [(1,0)]
  | 1 => [(2,0),(3,0)]
  | 2 => [(5,0),(7,0),(10,0),(6,0),(3,0),(2,0),(4,0),(8,0),(12,0),(15,0),(21,0),(33,1),(36,1),(37,1),(35,1),(30,1),(31,1),(32,1),(34,1),(39,1),(41,1),(67,2),(70,2),(51,1),(71,2),(69,2),(64,2),(65,2),(66,2),(68,2),(73,2),(75,2),(85,2)]
  | 3 => [(8,0),(2,0),(12,0),(3,0),(6,0),(7,0),(5,0),(11,0),(13,0),(9,0),(14,0),(21,0),(34,1),(31,1),(39,1),(30,1),(35,1),(36,1),(33,1),(42,1),(40,1),(38,1),(49,1),(51,1),(68,2),(65,2),(73,2),(64,2),(69,2),(70,2),(67,2),(76,2),(74,2),(72,2),(83,2),(85,2)]
  | 4 => [(5,0),(16,0),(8,0),(10,0),(7,0),(2,0),(13,0),(3,0),(9,0),(14,0),(33,1),(54,1),(34,1),(37,1),(36,1),(31,1),(40,1),(30,1),(38,1),(49,1),(67,2),(88,2),(68,2),(71,2),(70,2),(65,2),(74,2),(64,2),(72,2),(83,2)]
  | 5 => [(7,0),(5,0),(10,0),(8,0),(36,1),(33,1),(37,1),(34,1),(70,2),(67,2),(71,2),(68,2)]
  | 6 => [(4,0),(7,0),(15,0),(9,0),(8,0),(2,0),(3,0),(5,0),(11,0),(10,0),(32,1),(36,1),(41,1),(38,1),(34,1),(31,1),(30,1),(33,1),(42,1),(37,1),(66,2),(70,2),(75,2),(72,2),(68,2),(65,2),(64,2),(67,2),(76,2),(71,2)]
  | 7 => [(5,0),(7,0),(10,0),(6,0),(3,0),(2,0),(4,0),(8,0),(12,0),(33,1),(36,1),(67,2),(70,2),(37,1),(35,1),(30,1),(31,1),(32,1),(34,1),(39,1),(71,2),(69,2),(64,2),(65,2),(66,2),(68,2),(73,2)]
  | 8 => [(12,0),(7,0),(5,0),(14,0),(39,1),(36,1),(33,1),(49,1),(73,2),(70,2),(67,2),(83,2)]
  | 9 => [(5,0),(9,0),(3,0),(12,0),(6,0),(10,0),(20,0),(2,0),(4,0),(7,0),(11,0),(16,0),(15,0),(17,0),(13,0),(8,0),(18,0),(22,0),(37,1),(36,1),(33,1),(34,1),(14,0),(38,1),(30,1),(39,1),(35,1),(31,1),(50,1),(32,1),(42,1),(54,1),(41,1),(55,1),(40,1),(52,1),(71,2),(70,2),(67,2),(68,2),(56,1),(49,1),(72,2),(64,2),(73,2),(69,2),(65,2),(84,2),(66,2),(76,2),(88,2),(75,2),(89,2),(74,2),(86,2),(90,2),(83,2)]
  | 10 => [(5,0),(3,0),(2,0),(6,0),(4,0),(7,0)]
  | _ => []

def offers : Nat → List Arc
  | 0 => [ -- start
    (1,0,[true]),
    (1,0,[false])]
  | 1 => [ -- boot
    (10,0,[true,true]),
    (10,0,[true,false]),
    (10,0,[false,true]),
    (10,0,[false,false])]
  | 2 => [ -- a
    (2,0,[true,true,true,true,true,true,true]),
    (2,0,[true,true,true,false,false,false,true]),
    (2,0,[true,false,false,true,true,false,false]),
    (2,0,[true,false,false,false,false,true,false]),
    (2,0,[false,true,true,true,true,false,true]),
    (2,0,[false,true,true,false,false,true,true]),
    (2,0,[false,false,false,true,true,true,false]),
    (2,0,[false,false,false,false,false,false,false]),
    (2,0,[true,true,true,true,true,true,true,true,true]),
    (2,0,[true,true,false,true,true,true,true,false,true]),
    (2,0,[true,false,true,false,false,false,false,true,false]),
    (2,0,[true,false,false,false,false,false,false,false,false]),
    (2,0,[false,true,true,true,true,false,false,false,true]),
    (2,0,[false,true,false,true,true,false,false,true,true]),
    (2,0,[false,false,true,false,false,true,true,false,false]),
    (2,0,[false,false,false,false,false,true,true,true,false]),
    (2,0,[true,true,true,true,true,true,true]),
    (2,0,[true,true,true,true,false,true,false]),
    (2,0,[true,true,false,false,true,false,true]),
    (2,0,[true,true,false,false,false,false,false]),
    (2,0,[false,false,true,false,true,true,true]),
    (2,0,[false,false,true,false,false,true,false]),
    (2,0,[false,false,false,true,true,false,true]),
    (2,0,[false,false,false,true,false,false,false]),
    (2,0,[true,true,true,true,true,false]),
    (2,0,[true,true,true,false,false,true]),
    (2,0,[false,false,false,true,true,true]),
    (2,0,[false,false,false,false,false,false]),
    (2,0,[true,true,true,true,true,true,true,true,true]),
    (2,0,[true,true,true,true,false,true,false,false,false]),
    (2,0,[true,true,false,false,true,true,true,true,false]),
    (2,0,[true,true,false,false,false,true,false,false,true]),
    (2,0,[false,false,true,true,true,false,true,true,true]),
    (2,0,[false,false,true,true,false,false,false,false,false]),
    (2,0,[false,false,false,false,true,false,true,true,false]),
    (2,0,[false,false,false,false,false,false,false,false,true]),
    (2,0,[true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true]),
    (2,0,[true,true,true,true,true,true,true,true,true,true,false,false,false,true,false,false]),
    (2,0,[true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true]),
    (2,0,[true,true,true,true,false,true,true,true,true,true,false,false,false,true,false,false]),
    (2,0,[true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true]),
    (2,0,[true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,false]),
    (2,0,[true,true,false,false,false,true,true,true,true,true,true,true,true,false,false,true]),
    (2,0,[true,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false]),
    (2,0,[false,false,true,true,true,false,false,false,false,false,true,true,true,false,false,false]),
    (2,0,[false,false,true,true,true,false,false,false,false,false,false,false,false,true,false,true]),
    (2,0,[false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,false]),
    (2,0,[false,false,true,true,false,false,false,false,false,false,false,false,false,true,false,true]),
    (2,0,[false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false]),
    (2,0,[false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true]),
    (2,0,[false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false]),
    (2,0,[false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true]),
    (6,0,[true,true,true,true,true,true,true,true,false,true,true]),
    (6,0,[true,true,true,false,false,false,false,false,false,false,false]),
    (6,0,[true,false,false,true,true,true,false,false,true,true,true]),
    (6,0,[true,false,false,false,false,false,true,true,true,false,false]),
    (6,0,[false,true,false,true,true,true,true,true,true,true,false]),
    (6,0,[false,true,false,false,false,false,false,false,true,false,true]),
    (6,0,[false,false,true,true,true,true,false,false,false,true,false]),
    (6,0,[false,false,true,false,false,false,true,true,false,false,true]),
    (7,0,[true,true,true,true,true,true,true,true,false,true,true,true,true]),
    (7,0,[true,true,true,false,false,false,false,false,false,false,false,false,false]),
    (7,0,[true,false,false,true,true,true,false,false,true,true,true,true,true]),
    (7,0,[true,false,false,false,false,false,true,true,true,false,false,false,false]),
    (7,0,[false,true,false,true,true,true,true,true,true,true,false,false,false]),
    (7,0,[false,true,false,false,false,false,false,false,true,false,true,true,true]),
    (7,0,[false,false,true,true,true,true,false,false,false,true,false,false,false]),
    (7,0,[false,false,true,false,false,false,true,true,false,false,true,true,true]),
    (7,0,[true,true,true,true,true,true,true]),
    (7,0,[true,true,true,false,false,false,true]),
    (7,0,[true,false,false,true,true,false,false]),
    (7,0,[true,false,false,false,false,true,false]),
    (7,0,[false,true,true,true,true,false,true]),
    (7,0,[false,true,true,false,false,true,true]),
    (7,0,[false,false,false,true,true,true,false]),
    (7,0,[false,false,false,false,false,false,false]),
    (7,0,[true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true]),
    (7,0,[true,true,true,true,true,true,true,true,true,true,false,false,false,true,false,false]),
    (7,0,[true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true]),
    (7,0,[true,true,true,true,false,true,true,true,true,true,false,false,false,true,false,false]),
    (7,0,[true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true]),
    (7,0,[true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,false]),
    (7,0,[true,true,false,false,false,true,true,true,true,true,true,true,true,false,false,true]),
    (7,0,[true,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false]),
    (7,0,[false,false,true,true,true,false,false,false,false,false,true,true,true,false,false,false]),
    (7,0,[false,false,true,true,true,false,false,false,false,false,false,false,false,true,false,true]),
    (7,0,[false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,false]),
    (7,0,[false,false,true,true,false,false,false,false,false,false,false,false,false,true,false,true]),
    (7,0,[false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false]),
    (7,0,[false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true]),
    (7,0,[false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false]),
    (7,0,[false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true]),
    (9,0,[true,true,true]),
    (9,0,[true,false,false]),
    (9,0,[false,true,false]),
    (9,0,[false,false,true])]
  | 3 => [ -- b
    (3,0,[true,true,true,true,true,true,false,false,true]),
    (3,0,[true,true,true,false,false,false,true,false,true]),
    (3,0,[true,false,false,true,false,false,false,true,false]),
    (3,0,[true,false,false,false,true,true,true,true,false]),
    (3,0,[false,true,true,true,false,false,true,false,false]),
    (3,0,[false,true,true,false,true,true,false,false,false]),
    (3,0,[false,false,false,true,true,true,true,true,true]),
    (3,0,[false,false,false,false,false,false,false,true,true]),
    (3,0,[true,true,true,true,true,true,true,true,false,false,true]),
    (3,0,[true,true,false,true,true,true,false,false,true,false,false]),
    (3,0,[true,false,true,false,false,false,true,true,true,true,false]),
    (3,0,[true,false,false,false,false,false,false,false,false,true,true]),
    (3,0,[false,true,true,true,true,false,false,false,true,false,true]),
    (3,0,[false,true,false,true,true,false,true,true,false,false,false]),
    (3,0,[false,false,true,false,false,true,false,false,false,true,false]),
    (3,0,[false,false,false,false,false,true,true,true,true,true,true]),
    (3,0,[true,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true]),
    (3,0,[true,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true,false,true]),
    (3,0,[true,true,false,false,true,true,true,false,false,false,true,true,true,true,false,false,true,true]),
    (3,0,[true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,false,true]),
    (3,0,[false,false,true,false,true,true,true,true,true,true,true,false,true,true,false,false,false,false]),
    (3,0,[false,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false]),
    (3,0,[false,false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false]),
    (3,0,[false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false]),
    (3,0,[true,true,true,true,false,false,true,false,false,true,true,true,false,false,true]),
    (3,0,[true,true,true,false,true,true,false,false,false,false,true,true,false,false,false]),
    (3,0,[false,false,false,true,true,true,true,true,true,true,true,true,true,true,true]),
    (3,0,[false,false,false,false,false,false,false,true,true,false,true,true,true,true,false]),
    (3,0,[true,true,true,true,true,true,true,false,false,true,false,false]),
    (3,0,[true,true,true,false,false,false,false,false,false,false,true,true]),
    (3,0,[true,false,false,true,true,true,false,true,true,false,false,false]),
    (3,0,[true,false,false,false,false,false,true,true,true,true,true,true]),
    (3,0,[false,true,false,true,true,true,true,true,true,false,false,true]),
    (3,0,[false,true,false,false,false,false,false,true,true,true,true,false]),
    (3,0,[false,false,true,true,true,true,false,false,false,true,false,true]),
    (3,0,[false,false,true,false,false,false,true,false,false,false,true,false]),
    (3,0,[true,true,true,true,true,true,true,false,false,true,false,false]),
    (3,0,[true,true,true,false,false,false,false,false,false,false,true,true]),
    (3,0,[true,false,false,true,true,true,false,true,true,false,false,false]),
    (3,0,[true,false,false,false,false,false,true,true,true,true,true,true]),
    (3,0,[false,true,false,true,true,true,true,true,true,false,false,true]),
    (3,0,[false,true,false,false,false,false,false,true,true,true,true,false]),
    (3,0,[false,false,true,true,true,true,false,false,false,true,false,true]),
    (3,0,[false,false,true,false,false,false,true,false,false,false,true,false]),
    (3,0,[true,true,true,true,true,false,false,true]),
    (3,0,[true,true,true,false,false,true,false,false]),
    (3,0,[true,true,false,true,true,false,false,false]),
    (3,0,[true,true,false,false,false,true,false,true]),
    (3,0,[false,false,true,true,true,true,true,true]),
    (3,0,[false,false,true,false,false,false,true,false]),
    (3,0,[false,false,false,true,true,true,true,false]),
    (3,0,[false,false,false,false,false,false,true,true]),
    (3,0,[true,true,true,true,true,false,false,true]),
    (3,0,[true,true,true,false,false,true,false,false]),
    (3,0,[true,true,false,true,true,false,false,false]),
    (3,0,[true,true,false,false,false,true,false,true]),
    (3,0,[false,false,true,true,true,true,true,true]),
    (3,0,[false,false,true,false,false,false,true,false]),
    (3,0,[false,false,false,true,true,true,true,false]),
    (3,0,[false,false,false,false,false,false,true,true]),
    (3,0,[true,true,true,true,true,false,false,true]),
    (3,0,[true,true,true,false,false,true,false,false]),
    (3,0,[true,true,false,true,true,false,false,false]),
    (3,0,[true,true,false,false,false,true,false,true]),
    (3,0,[false,false,true,true,true,true,true,true]),
    (3,0,[false,false,true,false,false,false,true,false]),
    (3,0,[false,false,false,true,true,true,true,false]),
    (3,0,[false,false,false,false,false,false,true,true]),
    (5,0,[true,true,false,false,true,true,true,false,false,false,false,false,false,false]),
    (5,0,[true,true,false,false,false,false,false,true,false,true,true,true,true,true]),
    (5,0,[false,false,true,false,true,true,true,true,true,true,true,true,true,true]),
    (5,0,[false,false,true,false,false,false,false,false,true,false,false,false,false,false]),
    (9,0,[true,true,true]),
    (9,0,[true,false,false]),
    (9,0,[false,true,false]),
    (9,0,[false,false,true])]
  | 4 => [ -- c
    (4,0,[true,true,true,true,true,true,true,false]),
    (4,0,[true,true,true,false,false,false,false,true]),
    (4,0,[true,false,false,true,false,false,false,false]),
    (4,0,[true,false,false,false,true,true,true,true]),
    (4,0,[false,true,true,true,false,false,false,true]),
    (4,0,[false,true,true,false,true,true,true,false]),
    (4,0,[false,false,false,true,true,true,true,true]),
    (4,0,[false,false,false,false,false,false,false,false]),
    (4,0,[true,true,true,true,true,true,true,true,true,false]),
    (4,0,[true,true,false,true,true,true,false,false,false,true]),
    (4,0,[true,false,true,false,false,false,true,true,true,true]),
    (4,0,[true,false,false,false,false,false,false,false,false,false]),
    (4,0,[false,true,true,true,true,false,false,false,false,true]),
    (4,0,[false,true,false,true,true,false,true,true,true,false]),
    (4,0,[false,false,true,false,false,true,false,false,false,false]),
    (4,0,[false,false,false,false,false,true,true,true,true,true]),
    (4,0,[true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true]),
    (4,0,[true,true,true,true,false,false,false,false,true,false,true,false,false,false,true,false,true]),
    (4,0,[true,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true]),
    (4,0,[true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true]),
    (4,0,[false,false,true,false,true,true,true,true,true,true,false,true,true,false,false,false,false]),
    (4,0,[false,false,true,false,false,false,false,false,false,true,false,false,false,true,false,true,false]),
    (4,0,[false,false,false,true,true,true,true,true,true,false,false,true,true,true,true,false,false]),
    (4,0,[false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false]),
    (4,0,[true,true,true,true,false,false,false,true,true,true,true,true,false]),
    (4,0,[true,true,true,false,true,true,true,false,false,true,true,true,false]),
    (4,0,[false,false,false,true,true,true,true,true,true,true,true,true,true]),
    (4,0,[false,false,false,false,false,false,false,false,false,true,true,true,true]),
    (4,0,[true,true,true,true,true,true,true,false,false,false,true]),
    (4,0,[true,true,true,false,false,false,false,false,false,false,false]),
    (4,0,[true,false,false,true,true,true,false,true,true,true,false]),
    (4,0,[true,false,false,false,false,false,true,true,true,true,true]),
    (4,0,[false,true,false,true,true,true,true,true,true,true,false]),
    (4,0,[false,true,false,false,false,false,false,true,true,true,true]),
    (4,0,[false,false,true,true,true,true,false,false,false,false,true]),
    (4,0,[false,false,true,false,false,false,true,false,false,false,false]),
    (4,0,[true,true,true,true,true,true,true,false,false,false,true]),
    (4,0,[true,true,true,false,false,false,false,false,false,false,false]),
    (4,0,[true,false,false,true,true,true,false,true,true,true,false]),
    (4,0,[true,false,false,false,false,false,true,true,true,true,true]),
    (4,0,[false,true,false,true,true,true,true,true,true,true,false]),
    (4,0,[false,true,false,false,false,false,false,true,true,true,true]),
    (4,0,[false,false,true,true,true,true,false,false,false,false,true]),
    (4,0,[false,false,true,false,false,false,true,false,false,false,false]),
    (4,0,[true,true,true,true,true,true,false]),
    (4,0,[true,true,true,false,false,false,true]),
    (4,0,[true,true,false,true,true,true,false]),
    (4,0,[true,true,false,false,false,false,true]),
    (4,0,[false,false,true,true,true,true,true]),
    (4,0,[false,false,true,false,false,false,false]),
    (4,0,[false,false,false,true,true,true,true]),
    (4,0,[false,false,false,false,false,false,false]),
    (4,0,[true,true,true,true,true,true,false]),
    (4,0,[true,true,true,false,false,false,true]),
    (4,0,[true,true,false,true,true,true,false]),
    (4,0,[true,true,false,false,false,false,true]),
    (4,0,[false,false,true,true,true,true,true]),
    (4,0,[false,false,true,false,false,false,false]),
    (4,0,[false,false,false,true,true,true,true]),
    (4,0,[false,false,false,false,false,false,false]),
    (4,0,[true,true,true,true,true,true,false]),
    (4,0,[true,true,true,false,false,false,true]),
    (4,0,[true,true,false,true,true,true,false]),
    (4,0,[true,true,false,false,false,false,true]),
    (4,0,[false,false,true,true,true,true,true]),
    (4,0,[false,false,true,false,false,false,false]),
    (4,0,[false,false,false,true,true,true,true]),
    (4,0,[false,false,false,false,false,false,false]),
    (9,0,[true,true,true]),
    (9,0,[true,false,false]),
    (9,0,[false,true,false]),
    (9,0,[false,false,true])]
  | 5 => [ -- rho
    (5,0,[true,true,true,true,true,true,true,true,true,true,true]),
    (5,0,[true,true,false,true,true,true,true,true,true,true,true]),
    (5,0,[true,false,true,false,false,false,false,false,false,false,false]),
    (5,0,[true,false,false,false,false,false,false,false,false,false,false]),
    (5,0,[false,true,true,true,true,false,false,false,false,false,true]),
    (5,0,[false,true,false,true,true,false,false,false,false,false,true]),
    (5,0,[false,false,true,false,false,true,true,true,true,true,false]),
    (5,0,[false,false,false,false,false,true,true,true,true,true,false]),
    (5,0,[true,true,true,true,true,true,true,true,true]),
    (5,0,[true,true,true,true,false,true,true,true,true]),
    (5,0,[true,true,false,false,true,false,false,false,false]),
    (5,0,[true,true,false,false,false,false,false,false,false]),
    (5,0,[false,false,true,false,true,true,true,true,true]),
    (5,0,[false,false,true,false,false,true,true,true,true]),
    (5,0,[false,false,false,true,true,false,false,false,false]),
    (5,0,[false,false,false,true,false,false,false,false,false]),
    (6,0,[true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (6,0,[true,true,true,false,false,false,false,false,false,false,false,false,false]),
    (6,0,[true,false,false,true,true,true,false,false,false,false,false,true,true]),
    (6,0,[true,false,false,false,false,false,true,true,true,true,true,false,false]),
    (6,0,[false,true,false,true,true,true,true,true,true,true,true,true,false]),
    (6,0,[false,true,false,false,false,false,false,false,false,false,false,false,true]),
    (6,0,[false,false,true,true,true,true,false,false,false,false,false,true,false]),
    (6,0,[false,false,true,false,false,false,true,true,true,true,true,false,true])]
  | 6 => [ -- writer
    (9,0,[true]),
    (9,0,[false]),
    (9,0,[]),
    (9,0,[true,true]),
    (9,0,[false,false])]
  | 7 => [ -- line
    (8,0,[true,false,false,true,true,true,true,false,false,true]),
    (8,0,[true,false,false,true,true,true,true,false,false,false]),
    (8,0,[true,false,false,false,false,false,false,true,true,true]),
    (8,0,[true,false,false,false,false,false,false,true,true,false]),
    (8,0,[false,true,true,true,true,true,true,false,false,true]),
    (8,0,[false,true,true,true,true,true,true,false,false,false]),
    (8,0,[false,true,true,false,false,false,false,true,true,true]),
    (8,0,[false,true,true,false,false,false,false,true,true,false])]
  | 8 => [ -- ask
    (9,0,[true,false,false,false,false,true]),
    (9,0,[true,false,false,false,false,false]),
    (9,0,[false,true,true,true,true,true]),
    (9,0,[false,true,true,true,true,false]),
    (2,0,[true,true,true]),
    (2,0,[false,false,false]),
    (3,0,[true,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false]),
    (3,0,[false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,true]),
    (4,0,[true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true]),
    (4,0,[false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false]),
    (7,2,[true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true]),
    (7,2,[true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,false]),
    (7,2,[false,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true]),
    (7,2,[false,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,false,false,false]),
    (7,3,[true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,true,true,true,false,false,false,false]),
    (7,3,[true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true]),
    (7,3,[false,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false]),
    (7,3,[false,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,true,false,false,false,false,false,false,true,false,true,true,true])]
  | 9 => [ -- op
    (9,0,[true,false,false,false,false,true]),
    (9,0,[true,false,false,false,false,false]),
    (9,0,[false,true,true,true,true,true]),
    (9,0,[false,true,true,true,true,false]),
    (2,0,[true,true,true]),
    (2,0,[false,false,false]),
    (3,0,[true,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false]),
    (3,0,[false,false,false,false,true,true,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,true]),
    (4,0,[true,true,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true]),
    (4,0,[false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,false])]
  | 10 => [ -- intro
    (2,0,[true,true,true]),
    (2,0,[false,false,false])]
  | _ => []

def count (c tag : Nat) := if tag=2 then c+1 else if tag=3 then 0 else c
def cues (c tag : Nat) : Nat → List Bool → List Nat
  | _,[] => []
  | i,_::xs =>
      (if tag=3 ∧ i=16 then c else if tag=2 ∧ c=2 ∧ xs=[] then 3 else 0)
        :: cues c tag (i+1) xs
def advance : Nat → List Bool → Nat
  | q,[] => q
  | q,b::w => advance (next q b) w
def Good (s c q : Nat) : Prop :=
  if c=3 then q=103 else (q,c) ∈ entries s
instance (s c q) : Decidable (Good s c q) := by unfold Good; split <;> infer_instance
def inspect (x : Nat × Nat) (a : Arc) : Bool :=
  let q := x.1
  let c := x.2
  let t := advance q a.2.2
  decide (t ≠ 0 ∧ Good a.1 (count c a.2.1) t ∧
    expected q a.2.2 = cues c a.2.1 0 a.2.2)
def closed (s : Nat) := (entries s).all fun x => (offers s).all (inspect x)

def Batch (s : Nat) (xs : List (Nat × Nat)) :=
  (xs.all fun x => (offers s).all (inspect x)) = true
theorem glue {s l r} (a : Batch s l) (b : Batch s r) : Batch s (l++r) := by
  unfold Batch at *
  rw [List.all_append,a,b]
  rfl

theorem checked0_0 : Batch 0 [(1,0)] := by rfl'
theorem checked1_0 : Batch 1 [(2,0),(3,0)] := by rfl'
theorem checked2_0 : Batch 2 [(5,0),(7,0),(10,0),(6,0)] := by rfl'
theorem checked2_4 : Batch 2 [(3,0),(2,0),(4,0),(8,0)] := by rfl'
theorem checked2_8 : Batch 2 [(12,0),(15,0),(21,0),(33,1)] := by rfl'
theorem checked2_12 : Batch 2 [(36,1),(37,1),(35,1),(30,1)] := by rfl'
theorem checked2_16 : Batch 2 [(31,1),(32,1),(34,1),(39,1)] := by rfl'
theorem checked2_20 : Batch 2 [(41,1),(67,2),(70,2),(51,1)] := by rfl'
theorem checked2_24 : Batch 2 [(71,2),(69,2),(64,2),(65,2)] := by rfl'
theorem checked2_28 : Batch 2 [(66,2),(68,2),(73,2),(75,2)] := by rfl'
theorem checked2_32 : Batch 2 [(85,2)] := by rfl'
theorem checked3_0 : Batch 3 [(8,0),(2,0),(12,0),(3,0),(6,0)] := by rfl'
theorem checked3_5 : Batch 3 [(7,0),(5,0),(11,0),(13,0),(9,0)] := by rfl'
theorem checked3_10 : Batch 3 [(14,0),(21,0),(34,1),(31,1),(39,1)] := by rfl'
theorem checked3_15 : Batch 3 [(30,1),(35,1),(36,1),(33,1),(42,1)] := by rfl'
theorem checked3_20 : Batch 3 [(40,1),(38,1),(49,1),(51,1),(68,2)] := by rfl'
theorem checked3_25 : Batch 3 [(65,2),(73,2),(64,2),(69,2),(70,2)] := by rfl'
theorem checked3_30 : Batch 3 [(67,2),(76,2),(74,2),(72,2),(83,2)] := by rfl'
theorem checked3_35 : Batch 3 [(85,2)] := by rfl'
theorem checked4_0 : Batch 4 [(5,0),(16,0),(8,0),(10,0),(7,0),(2,0)] := by rfl'
theorem checked4_6 : Batch 4 [(13,0),(3,0),(9,0),(14,0),(33,1),(54,1)] := by rfl'
theorem checked4_12 : Batch 4 [(34,1),(37,1),(36,1),(31,1),(40,1),(30,1)] := by rfl'
theorem checked4_18 : Batch 4 [(38,1),(49,1),(67,2),(88,2),(68,2),(71,2)] := by rfl'
theorem checked4_24 : Batch 4 [(70,2),(65,2),(74,2),(64,2),(72,2),(83,2)] := by rfl'
theorem checked5_0 : Batch 5 [(7,0),(5,0),(10,0),(8,0),(36,1),(33,1),(37,1),(34,1),(70,2),(67,2),(71,2),(68,2)] := by rfl'
theorem checked6_0 : Batch 6 [(4,0),(7,0),(15,0),(9,0),(8,0),(2,0),(3,0),(5,0),(11,0),(10,0),(32,1),(36,1),(41,1),(38,1),(34,1),(31,1),(30,1),(33,1),(42,1),(37,1),(66,2),(70,2),(75,2),(72,2),(68,2),(65,2),(64,2),(67,2),(76,2),(71,2)] := by rfl'
theorem checked7_0 : Batch 7 [(5,0),(7,0),(10,0),(6,0),(3,0),(2,0),(4,0),(8,0),(12,0),(33,1),(36,1),(67,2),(70,2),(37,1),(35,1),(30,1),(31,1),(32,1),(34,1),(39,1),(71,2),(69,2),(64,2),(65,2),(66,2),(68,2),(73,2)] := by rfl'
theorem checked8_0 : Batch 8 [(12,0),(7,0),(5,0),(14,0),(39,1),(36,1)] := by rfl'
theorem checked8_6 : Batch 8 [(33,1),(49,1),(73,2),(70,2),(67,2),(83,2)] := by rfl'
theorem checked9_0 : Batch 9 [(5,0),(9,0),(3,0),(12,0),(6,0),(10,0),(20,0),(2,0),(4,0),(7,0),(11,0),(16,0),(15,0),(17,0),(13,0),(8,0),(18,0),(22,0),(37,1),(36,1),(33,1),(34,1),(14,0),(38,1),(30,1),(39,1),(35,1),(31,1),(50,1),(32,1),(42,1),(54,1),(41,1),(55,1)] := by rfl'
theorem checked9_34 : Batch 9 [(40,1),(52,1),(71,2),(70,2),(67,2),(68,2),(56,1),(49,1),(72,2),(64,2),(73,2),(69,2),(65,2),(84,2),(66,2),(76,2),(88,2),(75,2),(89,2),(74,2),(86,2),(90,2),(83,2)] := by rfl'
theorem checked10_0 : Batch 10 [(5,0),(3,0),(2,0),(6,0),(4,0),(7,0)] := by rfl'

theorem certificate (s : Nat) : closed s = true := by
  match s with
  | 0 => exact checked0_0
  | 1 => exact checked1_0
  | 2 => exact (glue checked2_0 (glue checked2_4 (glue checked2_8 (glue checked2_12 (glue checked2_16 (glue checked2_20 (glue checked2_24 (glue checked2_28 checked2_32))))))))
  | 3 => exact (glue checked3_0 (glue checked3_5 (glue checked3_10 (glue checked3_15 (glue checked3_20 (glue checked3_25 (glue checked3_30 checked3_35)))))))
  | 4 => exact (glue checked4_0 (glue checked4_6 (glue checked4_12 (glue checked4_18 checked4_24))))
  | 5 => exact checked5_0
  | 6 => exact checked6_0
  | 7 => exact checked7_0
  | 8 => exact (glue checked8_0 checked8_6)
  | 9 => exact (glue checked9_0 checked9_34)
  | 10 => exact checked10_0
  | _+11 => rfl

theorem initial : Good 0 0 1 := by decide

inductive Walk : Nat → Nat → List Bool → List Nat → Prop where
  | nil (s c : Nat) : Walk s c [] []
  | step {s c : Nat} {a : Arc} {bs os} :
      c ≠ 3 → a ∈ offers s →
      Walk a.1 (count c a.2.1) bs os →
      Walk s c (a.2.2 ++ bs) (cues c a.2.1 0 a.2.2 ++ os)
  | done (s : Nat) (bs : List Bool) : Walk s 3 bs (bs.map (fun _ => 0))

theorem zero (w : List Bool) : advance 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons b w h =>
    have e : next 0 b = 0 := by cases b <;> decide
    rw [advance,e,h]

theorem join (w r : List Bool) (q : Nat) (p : advance q w ≠ 0)
    (u : allowed (advance q w) r) :
    allowed q (w++r) ∧ expected q (w++r) = expected q w ++ expected (advance q w) r := by
  induction w generalizing q with
  | nil => exact ⟨u,rfl⟩
  | cons b w ih =>
    rw [advance] at p u
    have d : next q b ≠ 0 := by
      intro e
      rw [e,zero] at p
      exact p rfl
    obtain ⟨h,g⟩ := ih _ p u
    simp only [List.cons_append,allowed,expected,advance,g]
    exact ⟨⟨d,h⟩,True.intro⟩

theorem quiet (bs : List Bool) :
    allowed 103 bs ∧ expected 103 bs = bs.map (fun _ => 0) := by
  induction bs with
  | nil => exact ⟨True.intro,rfl⟩
  | cons b bs ih =>
    have t : next 103 b = 103 ∧ event 103 b = 0 := by cases b <;> decide
    rw [allowed,expected,t.1,t.2,List.map_cons,ih.2]
    exact ⟨⟨by decide,ih.1⟩,rfl⟩

theorem invariant {s c w u} (p : Walk s c w u) {q : Nat} (h : Good s c q) :
    allowed q w ∧ expected q w = u := by
  induction p generalizing q with
  | nil => exact ⟨True.intro,rfl⟩
  | done s bs =>
    have e : q=103 := h
    subst q
    exact quiet bs
  | @step s c a bs os nc mem _ ih =>
    rw [Good,ite_eq_right nc] at h
    have d := List.all_eq_true.mp (List.all_eq_true.mp (certificate s) (q,c) h) a mem
    change decide (advance q a.2.2 ≠ 0 ∧ Good a.1 (count c a.2.1) (advance q a.2.2) ∧
      expected q a.2.2 = cues c a.2.1 0 a.2.2) = true at d
    obtain ⟨n,t,v⟩ := of_decide_eq_true d
    obtain ⟨safe,e⟩ := ih t
    obtain ⟨safe',f⟩ := join _ _ _ n safe
    exact ⟨safe',by rw [f,v,e]⟩

theorem signals {bs os} (p : Walk 0 0 bs os) :
    read small 1 bs = os ∧ read large 1 bs = os ∧ read word 1 bs = os.map erase := by
  obtain ⟨safe,e⟩ := invariant p initial
  have g := accurate bs 1 ⟨by decide,by decide⟩ safe
  rw [Product.start.1,Product.start.2.1,Product.start.2.2,e] at g
  exact g

theorem take (r q n : Nat) (bs : List Bool) :
    read r q (bs.take n) = (read r q bs).take n := by
  induction n generalizing q bs with
  | zero => simp [Product.read]
  | succ n ih => cases bs <;> simp [Product.read,ih]

theorem prefixes {bs os} (p : Walk 0 0 bs os) (k : Nat) :
    read small 1 (bs.take k) = os.take k ∧
    read large 1 (bs.take k) = os.take k ∧
    read word 1 (bs.take k) = (os.take k).map erase := by
  obtain ⟨a,b,c⟩ := signals p
  rw [take,take,take,a,b,c,List.map_take]
  exact ⟨rfl,rfl,rfl⟩

#print axioms Relay.Language.certificate
#print axioms Relay.Language.initial
#print axioms Relay.Language.quiet
#print axioms Relay.Language.invariant
#print axioms Relay.Language.signals
#print axioms Relay.Language.prefixes
end Relay.Language
