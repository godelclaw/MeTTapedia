import MettapediaFourColor.LocalPortResponseWord
import MettapediaFourColor.LocalPortMomentIndex

/-!
# The two equations for the four exits at a seven

In rim order, the four free spokes have positions 1 through 4, and the
middle five has position 6. The same signed probes and their reflection
express both discrepancies on each stalled word. Every probe has sum
zero by a reversible switch on actual exterior colourings.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def direct : Index 8 :=
  .fork 4 6
    (.fork 1 5
      (.fork 0 4
        (.fork 0 2
          (.fork 0 3
            (.fork 0 7
              (.leaf [
                (716, ⟨![true,false,true,true,true,false,true,true], 1,2,5,6, 0⟩)])
              (.leaf [
                (529, ⟨![true,false,true,true,true,false,true,false], 0,1,2,5, 0⟩),
                (727, ⟨![true,false,true,true,true,false,true,false], 0,1,2,7, 0⟩),
                (-427, ⟨![true,false,true,true,true,false,true,false], 0,1,6,7, 0⟩),
                (108, ⟨![true,false,true,true,true,false,true,false], 0,5,6,7, 5⟩),
                (-581, ⟨![true,false,true,true,true,false,true,false], 1,2,5,6, 1⟩)]))
            (.fork 0 7
              (.leaf [
                (230, ⟨![true,false,true,false,true,false,true,true], 1,2,3,4, 1⟩),
                (-102, ⟨![true,false,true,false,true,false,true,true], 2,3,4,5, 2⟩)])
              (.fork 0 1
                (.leaf [
                  (-588, ⟨![true,true,true,false,true,true,true,false], 0,3,4,7, 2⟩)])
                (.leaf [
                  (-92, ⟨![true,false,true,false,true,false,true,false], 1,2,5,6, 1⟩)]))))
          (.fork 0 3
            (.fork 0 1
              (.leaf [
                (88, ⟨![true,true,false,true,true,true,true,false], 0,2,3,7, 1⟩)])
              (.leaf [
                (-523, ⟨![true,false,false,true,true,false,true,false], 0,1,3,5, 0⟩),
                (495, ⟨![true,false,false,true,true,false,true,false], 0,1,3,7, 0⟩),
                (-541, ⟨![true,false,false,true,true,false,true,false], 0,1,6,7, 0⟩),
                (331, ⟨![true,false,false,true,true,false,true,false], 0,5,6,7, 5⟩),
                (556, ⟨![true,false,false,true,true,false,true,false], 3,5,6,7, 4⟩)]))
            (.fork 1 7
              (.leaf [
                (-226, ⟨![true,false,false,false,true,false,true,false], 0,1,6,7, 0⟩),
                (26, ⟨![true,false,false,false,true,false,true,false], 1,4,5,6, 3⟩)])
              (.fork 0 1
                (.leaf [
                  (-1912, ⟨![true,true,false,false,true,true,true,false], 0,2,4,7, 1⟩)])
                (.leaf [
                  (-144, ⟨![true,false,false,false,true,false,true,true], 1,4,5,6, 0⟩)])))))
        (.fork 0 7
          (.fork 0 2
            (.fork 0 1
              (.fork 0 3
                (.leaf [
                  (-1364, ⟨![true,true,true,true,false,true,false,true], 4,5,6,7, 3⟩)])
                (.leaf [
                  (120, ⟨![true,true,true,false,false,true,false,true], 3,5,6,7, 2⟩)]))
              (.fork 0 3
                (.leaf [
                  (-636, ⟨![true,false,true,true,false,false,false,true], 1,2,4,7, 0⟩)])
                (.leaf [
                  (596, ⟨![true,false,true,false,false,false,false,true], 1,2,3,7, 0⟩)])))
            (.fork 0 1
              (.leaf [
                (227, ⟨![true,true,false,true,false,true,false,true], 2,3,4,5, 2⟩),
                (-291, ⟨![true,true,false,true,false,true,false,true], 2,3,4,7, 1⟩),
                (-113, ⟨![true,true,false,true,false,true,false,true], 2,3,6,7, 1⟩),
                (-163, ⟨![true,true,false,true,false,true,false,true], 2,5,6,7, 1⟩),
                (700, ⟨![true,true,false,true,false,true,false,true], 4,5,6,7, 4⟩)])
              (.leaf [
                (-572, ⟨![true,false,false,true,false,false,false,true], 1,3,4,7, 0⟩)])))
          (.fork 0 2
            (.fork 0 1
              (.fork 0 3
                (.leaf [
                  (-504, ⟨![true,true,true,true,false,true,false,false], 0,4,5,6, 3⟩)])
                (.leaf [
                  (664, ⟨![true,true,true,false,false,true,false,false], 0,3,5,6, 2⟩)]))
              (.fork 0 3
                (.leaf [
                  (-148, ⟨![true,false,true,true,false,false,false,false], 0,1,2,4, 0⟩)])
                (.leaf [
                  (1292, ⟨![true,false,true,false,false,false,false,false], 0,1,2,3, 0⟩)])))
            (.fork 0 3
              (.leaf [
                (560, ⟨![true,true,false,true,false,true,false,false], 0,2,3,4, 1⟩),
                (-356, ⟨![true,true,false,true,false,true,false,false], 0,2,3,6, 1⟩),
                (-64, ⟨![true,true,false,true,false,true,false,false], 0,2,5,6, 1⟩),
                (162, ⟨![true,true,false,true,false,true,false,false], 0,4,5,6, 4⟩),
                (374, ⟨![true,true,false,true,false,true,false,false], 2,3,4,5, 2⟩)])
              (.leaf [
                (1304, ⟨![true,true,false,false,false,true,false,false], 0,2,5,6, 1⟩)])))))
      (.fork 3 7
        (.fork 0 2
          (.fork 1 4
            (.fork 0 1
              (.leaf [
                (82, ⟨![true,true,true,false,true,false,true,false], 0,3,4,5, 2⟩),
                (-66, ⟨![true,true,true,false,true,false,true,false], 0,5,6,7, 5⟩)])
              (.fork 0 3
                (.leaf [
                  (-790, ⟨![true,false,true,true,false,true,false,true], 1,2,6,7, 0⟩),
                  (770, ⟨![true,false,true,true,false,true,false,true], 4,5,6,7, 4⟩)])
                (.leaf [
                  (572, ⟨![true,false,true,false,false,true,false,false], 0,1,2,3, 0⟩)])))
            (.leaf [
              (-1042, ⟨![true,false,true,false,true,true,true,false], 0,1,2,7, 0⟩),
              (340, ⟨![true,false,true,false,true,true,true,false], 0,1,4,7, 0⟩),
              (268, ⟨![true,false,true,false,true,true,true,false], 0,3,4,7, 3⟩),
              (698, ⟨![true,false,true,false,true,true,true,false], 1,2,3,4, 1⟩),
              (-448, ⟨![true,false,true,false,true,true,true,false], 2,3,4,7, 2⟩)]))
          (.fork 1 3
            (.fork 0 1
              (.fork 0 4
                (.leaf [
                  (1112, ⟨![true,true,false,true,true,false,true,true], 2,3,5,6, 1⟩)])
                (.leaf [
                  (-372, ⟨![true,true,false,true,false,false,false,true], 2,3,4,7, 1⟩)]))
              (.fork 0 4
                (.leaf [
                  (-804, ⟨![true,false,false,false,true,true,true,false], 0,1,4,7, 0⟩)])
                (.leaf [
                  (-392, ⟨![true,false,false,false,false,true,false,false], 0,1,5,6, 0⟩)])))
            (.leaf [
              (-1042, ⟨![true,false,false,true,false,true,false,true], 1,3,4,5, 2⟩),
              (-224, ⟨![true,false,false,true,false,true,false,true], 1,3,4,7, 0⟩),
              (248, ⟨![true,false,false,true,false,true,false,true], 1,3,6,7, 0⟩),
              (142, ⟨![true,false,false,true,false,true,false,true], 3,4,5,6, 3⟩),
              (-416, ⟨![true,false,false,true,false,true,false,true], 4,5,6,7, 4⟩)])))
        (.fork 2 4
          (.fork 1 3
            (.fork 0 1
              (.fork 0 2
                (.leaf [
                  (52, ⟨![true,true,true,true,true,false,true,false], 0,5,6,7, 4⟩)])
                (.leaf [
                  (252, ⟨![true,true,false,true,false,false,false,false], 0,2,3,4, 1⟩)]))
              (.fork 0 2
                (.leaf [
                  (-288, ⟨![true,false,true,false,true,true,true,true], 1,2,3,4, 0⟩)])
                (.leaf [
                  (-80, ⟨![true,false,false,false,false,true,false,true], 1,5,6,7, 0⟩)])))
            (.fork 0 2
              (.leaf [
                (-184, ⟨![true,false,true,true,true,true,true,false], 0,1,2,7, 0⟩)])
              (.leaf [
                (421, ⟨![true,false,false,true,false,true,false,false], 0,1,3,4, 0⟩),
                (237, ⟨![true,false,false,true,false,true,false,false], 0,1,3,6, 0⟩),
                (-715, ⟨![true,false,false,true,false,true,false,false], 0,1,5,6, 0⟩),
                (495, ⟨![true,false,false,true,false,true,false,false], 0,4,5,6, 4⟩),
                (1209, ⟨![true,false,false,true,false,true,false,false], 1,3,4,5, 2⟩),
                (-175, ⟨![true,false,false,true,false,true,false,false], 3,4,5,6, 3⟩)])))
          (.fork 0 2
            (.leaf [
              (1380, ⟨![true,false,true,true,false,true,false,false], 0,1,2,4, 0⟩),
              (-1310, ⟨![true,false,true,true,false,true,false,false], 0,1,2,6, 0⟩),
              (592, ⟨![true,false,true,true,false,true,false,false], 0,1,5,6, 0⟩),
              (-730, ⟨![true,false,true,true,false,true,false,false], 1,2,4,5, 1⟩),
              (656, ⟨![true,false,true,true,false,true,false,false], 2,4,5,6, 3⟩)])
            (.fork 1 3
              (.leaf [
                (314, ⟨![true,true,false,true,true,false,true,false], 0,2,3,7, 1⟩),
                (220, ⟨![true,true,false,true,true,false,true,false], 0,5,6,7, 5⟩),
                (166, ⟨![true,true,false,true,true,false,true,false], 3,5,6,7, 4⟩)])
              (.fork 0 1
                (.leaf [
                  (928, ⟨![true,true,false,false,true,false,true,true], 2,4,5,6, 1⟩)])
                (.leaf [
                  (-332, ⟨![true,false,false,true,true,true,true,false], 0,1,3,7, 0⟩)])))))))
    (.fork 3 5
      (.fork 1 3
        (.fork 0 2
          (.fork 0 4
            (.fork 0 7
              (.leaf [
                (52, ⟨![true,false,true,false,true,false,false,true], 1,4,5,7, 0⟩)])
              (.leaf [
                (-378, ⟨![true,false,true,false,true,false,false,false], 0,1,2,3, 0⟩),
                (102, ⟨![true,false,true,false,true,false,false,false], 0,1,2,5, 0⟩),
                (-958, ⟨![true,false,true,false,true,false,false,false], 0,1,4,5, 0⟩),
                (1100, ⟨![true,false,true,false,true,false,false,false], 0,3,4,5, 3⟩),
                (-42, ⟨![true,false,true,false,true,false,false,false], 2,3,4,5, 2⟩)]))
            (.fork 1 7
              (.leaf [
                (178, ⟨![true,false,true,false,false,false,true,false], 0,1,2,3, 0⟩),
                (-86, ⟨![true,false,true,false,false,false,true,false], 0,3,6,7, 5⟩)])
              (.fork 0 1
                (.leaf [
                  (100, ⟨![true,true,true,true,false,true,true,false], 0,4,5,7, 3⟩)])
                (.leaf [
                  (-8, ⟨![true,false,true,false,false,false,true,true], 1,2,3,6, 0⟩)]))))
          (.fork 0 4
            (.fork 0 1
              (.fork 0 7
                (.leaf [
                  (1096, ⟨![true,true,false,true,true,true,false,true], 2,3,6,7, 1⟩)])
                (.leaf [
                  (340, ⟨![true,true,false,true,true,true,false,false], 0,2,3,6, 1⟩)]))
              (.fork 0 7
                (.leaf [
                  (-468, ⟨![true,false,false,false,true,false,false,true], 1,4,5,7, 0⟩)])
                (.leaf [
                  (-1004, ⟨![true,false,false,false,true,false,false,false], 0,1,4,5, 0⟩)])))
            (.fork 1 7
              (.fork 0 1
                (.leaf [
                  (-516, ⟨![true,true,false,true,false,true,true,true], 2,3,4,5, 1⟩)])
                (.leaf [
                  (336, ⟨![true,false,false,false,false,false,true,false], 0,1,6,7, 0⟩)]))
              (.leaf [
                (-18, ⟨![true,true,false,true,false,true,true,false], 0,2,5,7, 1⟩),
                (-106, ⟨![true,true,false,true,false,true,true,false], 0,4,5,7, 4⟩),
                (112, ⟨![true,true,false,true,false,true,true,false], 2,3,4,5, 2⟩),
                (8, ⟨![true,true,false,true,false,true,true,false], 3,4,5,7, 3⟩)]))))
        (.fork 0 2
          (.fork 0 4
            (.fork 0 1
              (.fork 0 7
                (.leaf [
                  (-40, ⟨![true,true,true,false,true,false,false,true], 3,4,5,7, 2⟩)])
                (.leaf [
                  (-1740, ⟨![true,true,true,false,true,false,false,false], 0,3,4,5, 2⟩)]))
              (.fork 0 7
                (.leaf [
                  (2432, ⟨![true,false,true,true,true,true,false,true], 1,2,6,7, 0⟩)])
                (.leaf [
                  (-64, ⟨![true,false,true,true,true,true,false,false], 0,1,2,6, 0⟩)])))
            (.fork 1 7
              (.leaf [
                (-392, ⟨![true,false,true,true,false,true,true,false], 0,4,5,7, 4⟩),
                (-50, ⟨![true,false,true,true,false,true,true,false], 1,2,4,5, 1⟩),
                (350, ⟨![true,false,true,true,false,true,true,false], 2,4,5,7, 3⟩)])
              (.fork 0 1
                (.leaf [
                  (324, ⟨![true,true,true,false,false,false,true,false], 0,3,6,7, 2⟩)])
                (.leaf [
                  (-416, ⟨![true,false,true,true,false,true,true,true], 1,2,4,5, 0⟩)]))))
          (.fork 0 1
            (.fork 0 4
              (.fork 0 7
                (.leaf [
                  (1072, ⟨![true,true,false,false,true,false,false,true], 2,4,5,7, 1⟩)])
                (.leaf [
                  (980, ⟨![true,true,false,false,true,false,false,false], 0,2,4,5, 1⟩)]))
              (.leaf [
                (400, ⟨![true,true,false,false,false,false,true,false], 0,2,6,7, 1⟩)]))
            (.fork 4 7
              (.leaf [
                (198, ⟨![true,false,false,true,false,true,true,false], 0,1,3,4, 0⟩),
                (102, ⟨![true,false,false,true,false,true,true,false], 0,1,3,7, 0⟩),
                (-132, ⟨![true,false,false,true,false,true,true,false], 0,1,5,7, 0⟩),
                (840, ⟨![true,false,false,true,false,true,true,false], 0,4,5,7, 4⟩),
                (-394, ⟨![true,false,false,true,false,true,true,false], 1,3,4,5, 2⟩),
                (210, ⟨![true,false,false,true,false,true,true,false], 3,4,5,7, 3⟩)])
              (.fork 0 4
                (.leaf [
                  (52, ⟨![true,false,false,true,true,true,false,false], 0,1,3,6, 0⟩)])
                (.leaf [
                  (-88, ⟨![true,false,false,true,false,true,true,true], 1,3,4,5, 0⟩)]))))))
      (.fork 2 4
        (.fork 1 7
          (.fork 0 2
            (.fork 0 1
              (.leaf [
                (700, ⟨![true,true,true,false,true,true,false,true], 3,4,6,7, 2⟩)])
              (.fork 0 3
                (.leaf [
                  (-656, ⟨![true,false,true,true,true,false,false,false], 0,1,2,5, 0⟩)])
                (.leaf [
                  (-100, ⟨![true,false,true,false,true,true,false,false], 2,3,4,6, 2⟩)])))
            (.fork 1 3
              (.fork 0 1
                (.leaf [
                  (132, ⟨![true,true,false,true,false,false,true,true], 2,3,4,6, 1⟩)])
                (.leaf [
                  (-228, ⟨![true,false,false,false,false,true,true,false], 0,1,5,7, 0⟩)]))
              (.leaf [
                (-346, ⟨![true,false,false,true,false,false,true,false], 0,1,3,4, 0⟩),
                (-234, ⟨![true,false,false,true,false,false,true,false], 0,1,6,7, 0⟩),
                (518, ⟨![true,false,false,true,false,false,true,false], 0,4,6,7, 5⟩),
                (-678, ⟨![true,false,false,true,false,false,true,false], 1,3,4,6, 2⟩),
                (-1028, ⟨![true,false,false,true,false,false,true,false], 3,4,6,7, 3⟩)])))
          (.fork 1 3
            (.fork 0 1
              (.leaf [
                (-520, ⟨![true,true,false,true,false,false,true,false], 0,2,3,7, 1⟩),
                (234, ⟨![true,true,false,true,false,false,true,false], 0,2,6,7, 1⟩),
                (1152, ⟨![true,true,false,true,false,false,true,false], 0,4,6,7, 5⟩),
                (-554, ⟨![true,true,false,true,false,false,true,false], 2,3,4,6, 2⟩),
                (988, ⟨![true,true,false,true,false,false,true,false], 3,4,6,7, 3⟩)])
              (.leaf [
                (636, ⟨![true,false,true,false,true,true,false,true], 2,3,4,6, 2⟩)]))
            (.fork 0 1
              (.fork 0 2
                (.leaf [
                  (-8, ⟨![true,true,true,false,true,true,false,false], 0,3,4,6, 2⟩)])
                (.leaf [
                  (628, ⟨![true,true,false,false,false,true,true,false], 0,2,5,7, 1⟩)]))
              (.fork 0 2
                (.leaf [
                  (56, ⟨![true,false,true,true,true,false,false,true], 1,2,5,7, 0⟩)])
                (.leaf [
                  (1496, ⟨![true,false,false,true,false,false,true,true], 1,3,4,6, 0⟩)])))))
        (.fork 0 3
          (.fork 0 2
            (.fork 1 7
              (.leaf [
                (-1006, ⟨![true,false,true,true,false,false,true,false], 0,1,2,7, 0⟩),
                (222, ⟨![true,false,true,true,false,false,true,false], 0,1,6,7, 0⟩),
                (-280, ⟨![true,false,true,true,false,false,true,false], 0,4,6,7, 5⟩),
                (-648, ⟨![true,false,true,true,false,false,true,false], 1,2,4,6, 1⟩),
                (144, ⟨![true,false,true,true,false,false,true,false], 2,4,6,7, 3⟩)])
              (.fork 0 1
                (.leaf [
                  (380, ⟨![true,true,true,true,false,false,true,false], 0,4,6,7, 3⟩)])
                (.leaf [
                  (1332, ⟨![true,false,true,true,false,false,true,true], 1,2,4,6, 0⟩)])))
            (.fork 0 1
              (.fork 0 7
                (.leaf [
                  (-116, ⟨![true,true,false,true,true,false,false,true], 2,3,5,7, 1⟩)])
                (.leaf [
                  (304, ⟨![true,true,false,true,true,false,false,false], 0,2,3,5, 1⟩)]))
              (.fork 0 7
                (.leaf [
                  (-104, ⟨![true,false,false,true,true,false,false,true], 1,3,5,7, 0⟩)])
                (.leaf [
                  (-636, ⟨![true,false,false,true,true,false,false,false], 0,1,3,5, 0⟩)]))))
          (.fork 0 2
            (.fork 1 7
              (.leaf [
                (704, ⟨![true,false,true,false,false,true,true,false], 0,1,2,7, 0⟩),
                (12, ⟨![true,false,true,false,false,true,true,false], 0,1,5,7, 0⟩),
                (784, ⟨![true,false,true,false,false,true,true,false], 2,3,5,7, 2⟩)])
              (.fork 0 1
                (.leaf [
                  (-1424, ⟨![true,true,true,false,false,true,true,false], 0,3,5,7, 2⟩)])
                (.leaf [
                  (-288, ⟨![true,false,true,false,false,true,true,true], 1,2,3,5, 0⟩)])))
            (.fork 0 1
              (.fork 0 7
                (.leaf [
                  (1164, ⟨![true,true,false,false,true,true,false,true], 2,4,6,7, 1⟩)])
                (.leaf [
                  (200, ⟨![true,true,false,false,true,true,false,false], 0,2,4,6, 1⟩)]))
              (.fork 0 7
                (.leaf [
                  (556, ⟨![true,false,false,false,true,true,false,true], 1,4,6,7, 0⟩)])
                (.leaf [
                  (208, ⟨![true,false,false,false,true,true,false,false], 0,1,4,6, 0⟩)])))))))

def floorTest : Index 8 :=
  .fork 1 6
    (.fork 0 1
      (.fork 0 2
        (.fork 0 5
          (.leaf [
            (-8, ⟨![true,true,true,false,true,true,true,false], 0,3,4,7, 2⟩)])
          (.leaf [
            (-6, ⟨![true,true,true,false,true,false,true,false], 0,3,4,7, 2⟩),
            (2, ⟨![true,true,true,false,true,false,true,false], 0,3,6,7, 2⟩),
            (2, ⟨![true,true,true,false,true,false,true,false], 4,5,6,7, 4⟩)]))
        (.fork 0 4
          (.leaf [
            (2, ⟨![true,true,false,true,true,false,true,false], 0,2,3,5, 1⟩)])
          (.leaf [
            (4, ⟨![true,true,false,true,false,false,true,false], 0,2,3,4, 1⟩),
            (-4, ⟨![true,true,false,true,false,false,true,false], 0,2,3,7, 1⟩),
            (8, ⟨![true,true,false,true,false,false,true,false], 0,2,6,7, 1⟩)])))
      (.fork 2 3
        (.fork 0 7
          (.fork 0 2
            (.leaf [
              (-6, ⟨![true,false,true,true,false,true,false,true], 2,4,5,6, 3⟩)])
            (.leaf [
              (-4, ⟨![true,false,false,false,false,true,false,true], 1,5,6,7, 0⟩)]))
          (.leaf [
            (4, ⟨![true,false,true,true,false,true,false,false], 0,4,5,6, 4⟩),
            (4, ⟨![true,false,true,true,false,true,false,false], 2,4,5,6, 3⟩)]))
        (.fork 0 5
          (.leaf [
            (2, ⟨![true,false,true,false,true,true,false,false], 0,1,2,3, 0⟩),
            (2, ⟨![true,false,true,false,true,true,false,false], 0,1,4,6, 0⟩)])
          (.fork 0 7
            (.leaf [
              (4, ⟨![true,false,true,false,true,false,false,true], 1,2,3,4, 1⟩)])
            (.leaf [
              (-2, ⟨![true,false,true,false,true,false,false,false], 1,2,3,4, 1⟩)])))))
    (.fork 2 5
      (.fork 0 2
        (.fork 0 4
          (.leaf [
            (-4, ⟨![true,false,true,false,true,true,true,false], 1,2,3,4, 1⟩),
            (-6, ⟨![true,false,true,false,true,true,true,false], 2,3,4,7, 2⟩)])
          (.leaf [
            (-4, ⟨![true,false,true,false,false,true,true,false], 0,1,2,3, 0⟩)]))
        (.fork 0 1
          (.leaf [
            (-4, ⟨![true,true,false,true,true,false,false,false], 0,2,3,5, 1⟩)])
          (.leaf [
            (-2, ⟨![true,false,false,false,true,false,true,false], 0,1,6,7, 0⟩),
            (-2, ⟨![true,false,false,false,true,false,true,false], 0,5,6,7, 5⟩),
            (-2, ⟨![true,false,false,false,true,false,true,false], 1,4,5,6, 3⟩)])))
      (.fork 0 3
        (.fork 0 1
          (.fork 0 7
            (.leaf [
              (8, ⟨![true,true,false,true,false,true,false,true], 2,3,4,5, 2⟩)])
            (.leaf [
              (8, ⟨![true,true,false,true,false,true,false,false], 0,2,3,4, 1⟩)]))
          (.leaf [
            (-8, ⟨![true,false,true,true,false,false,true,false], 0,4,6,7, 5⟩)]))
        (.leaf [
          (-2, ⟨![true,false,true,false,true,false,true,false], 0,1,2,7, 0⟩),
          (-1, ⟨![true,false,true,false,true,false,true,false], 1,2,5,6, 1⟩),
          (-2, ⟨![true,false,true,false,true,false,true,false], 2,3,4,7, 2⟩),
          (1, ⟨![true,false,true,false,true,false,true,false], 4,5,6,7, 4⟩)])))

def flip : Index 8 → Index 8
  | .leaf l => .leaf (l.map fun t => (t.1,mirror t.2))
  | .fork i j l r => .fork (3-i) (3-j) (flip l) (flip r)

def tests := direct.terms
def reflected := (flip direct).terms

set_option maxHeartbeats 4000000 in
-- Verify the membership tests of every branch.
theorem indexed : direct.checked = true := by decide +kernel
set_option maxHeartbeats 4000000 in
-- The reflected tree uses a different order of coordinates.
theorem reversed : (flip direct).checked = true := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Check all 160 marked cuts by reduction.
theorem tests_valid : Valid tests := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Check all 160 marked cuts by reduction.
theorem reflected_valid : Valid reflected := by decide +kernel

set_option maxHeartbeats 2000000 in
-- Check the shorter, two-sided lower bound at the same time.
theorem lower_valid : floorTest.checked = true ∧ (flip floorTest).checked = true ∧
    Valid floorTest.terms ∧ Valid (flip floorTest).terms := by decide +kernel

abbrev lowerBill (w : Rim) := 8 * (fee w 1 + fee w 4 - fee w 6)

abbrev bill (w : Rim) (i j : Fin 7) := 4 * (fee w i + 9 * fee w j - 23 * fee w 6)

abbrev balance (w : Rim) :=
  weight w tests = bill w 1 2 ∧ weight w reflected = bill w 4 3 ∧
  weight w floorTest.terms + weight w (flip floorTest).terms ≤ lowerBill w

abbrev Check (w : Rim) := Proper w → ¬ fill w →
  (Index.total w direct = bill w 1 2 ∧ Index.total w (flip direct) = bill w 4 3 ∧
    Index.total w floorTest + Index.total w (flip floorTest) ≤ lowerBill w) ∨ escape w

set_option maxHeartbeats 16000000 in
-- Normalize three sites, then check the remaining five by reduction.
private theorem back : ∀ i j k l m : Ink, Check ![0,(0,1),0,i,j,k,l,m] := by
  decide +kernel

set_option maxHeartbeats 16000000 in
-- Normalize three sites, then check the remaining five by reduction.
private theorem across : ∀ i j k l m : Ink, Check ![0,(0,1),(1,0),i,j,k,l,m] := by
  decide +kernel

variable {W : Type} [Finite W] {H : SimpleGraph W} {z : Fin 8 → W} {p : W → Ink}

private theorem permute (ok : Vertex.Proper H p) (x y : Ink) :
    Vertex.Route H p (fix x y ∘ p) := Crown.paint ok (y+x+(0,1)) x

theorem pointwise (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (stall : ∀ q, Vertex.Route H p q → ¬ fill (q ∘ z)) : balance (p ∘ z) := by
  have named (q : W → Ink) (rq : Vertex.Route H p q) (zero : q (z 0) = 0)
      (one : q (z 1) = (0,1)) (two : q (z 2) = 0 ∨ q (z 2) = (1,0)) :
      balance (q ∘ z) := by
    let w := q ∘ z
    have test : Check w := by
      have e : ![0,(0,1),w 2,w 3,w 4,w 5,w 6,w 7] = w := by
        funext i
        fin_cases i
        · exact zero.symm
        · exact one.symm
        all_goals rfl
      rw [← e]
      change w 2 = 0 ∨ w 2 = (1,0) at two
      rcases two with t|t
      · rw [t]; exact back _ _ _ _ _
      rw [t]; exact across _ _ _ _ _
    have good := Vertex.route_proper ok rq
    rw [balance,tests,reflected,← Index.total_eq _ indexed,← Index.total_eq _ reversed,
      ← Index.total_eq _ lower_valid.1,← Index.total_eq _ lower_valid.2.1]
    apply (test (fun i => good (disk.rim i)) (stall q rq)).resolve_right
    intro h
    obtain ⟨r,s,f⟩ := escape_route h disk q good rfl
    exact stall r (rq.trans s) f
  let x := p (z 0)
  let y := p (z 1)
  let q := fix x y ∘ p
  have rq : Vertex.Route H p q := Crown.paint ok (y+x+(0,1)) x
  have zero : q (z 0) = 0 := fix_first _ _
  have one : q (z 1) = (0,1) := fix_next (ok (disk.rim 0))
  have no : q (z 2) ≠ (0,1) := by
    rw [← one]
    exact (Vertex.route_proper ok rq (disk.rim 1)).symm
  have result : balance (q ∘ z) := by
    have cases : q (z 2) = 0 ∨ q (z 2) = (1,0) ∨ q (z 2) = (1,1) :=
      (show ∀ x : Ink, x ≠ (0,1) → x = 0 ∨ x = (1, 0) ∨ x = (1,1) by decide +kernel) _ no
    rcases cases with t|t|t
    · exact named q rq zero one (.inl t)
    · exact named q rq zero one (.inr t)
    have r : Vertex.Route H q (fix 0 0 ∘ q) :=
      permute (Vertex.route_proper ok rq) 0 0
    have u := named _ (rq.trans r) (by simp only [Function.comp_apply,zero]; decide +kernel)
      (by simp only [Function.comp_apply,one]; decide +kernel)
      (.inr (by simp only [Function.comp_apply,t]; decide +kernel))
    simpa only [balance,bill,lowerBill,Function.comp_assoc,fixed_weight,fee_fix] using u
  simpa only [q,balance,bill,lowerBill,Function.comp_assoc,fixed_weight,fee_fix] using result

theorem equal_sum (disk : PlanarCuts H z) {S : Finset (W → Ink)} (cl : Closed H S)
    (stall : ∀ p ∈ S, ¬ fill (p ∘ z)) :
    let u (i : Fin 7) := ∑ p ∈ S, fee (p ∘ z) i
    u 1 + 9 * u 2 = 23 * u 6 ∧ u 4 + 9 * u 3 = 23 * u 6 ∧ u 6 ≤ u 1 + u 4 := by
  intro u
  have stay (p) (hp : p ∈ S) (q) (r : Vertex.Route H p q) : q ∈ S := by
    induction r with
    | refl => exact hp
    | tail _ h ih => exact cl.step _ ih _ h
  have h (p) (hp : p ∈ S) :=
    pointwise disk (cl.good p hp) (fun q r => stall q (stay p hp q r))
  have side (i j : Fin 7) (l : Law 8) (v : Valid l)
      (g : ∀ p ∈ S, weight (p ∘ z) l = bill (p ∘ z) i j) :
      u i + 9 * u j = 23 * u 6 := by
    have e := Finset.sum_congr (s₁ := S) rfl g
    simp only [bill, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_zero disk.divides v cl] at e
    unfold u
    omega
  have low := Finset.sum_le_sum (s := S) fun p hp => (h p hp).2.2
  simp only [lowerBill, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_zero disk.divides lower_valid.2.2.1 cl, sum_zero disk.divides lower_valid.2.2.2 cl] at low
  refine ⟨side _ _ _ tests_valid fun p hp => (h p hp).1,
    side _ _ _ reflected_valid fun p hp => (h p hp).2.1,?_⟩
  unfold u
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
