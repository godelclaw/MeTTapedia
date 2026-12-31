import MettapediaFourColor.HexEarAgree

/-!
# Five contractions and thirty returns with two independent tip positions
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
namespace Twin
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}


def requests : List Request :=
  [(616343663,[121212,121232,121343,121313,121323]),
   (72347077,[121342,121312,123432,123412,123142,123132]),
   (17371177,[121212,121312,123432,123232,123132]),
   (17375077,[123434,123432,123234,123232,123134,123132]),
   (616365666,[121212,121213,121312,121313,121314])]

def questions : List Question :=
  [(121212,3,0,[121313,123214,123232]),
   (121212,3,2,[121312,121343,123212]),
   (121212,3,4,[121213,121232,123432]),
   (121213,3,0,[121314,123213]),
   (121234,4,0,[121324,123243]),
   (121312,3,0,[121314,123132]),
   (121312,4,1,[121213,123232,123412]),
   (121313,2,2,[121314,121323]),
   (121314,3,0,[121312,123134]),
   (121314,4,0,[121213,123413]),
   (121323,4,0,[121232,123424]),
   (121324,4,0,[121234,123423]),
   (121342,3,0,[121324,123142]),
   (121343,3,0,[121323,123143]),
   (121343,4,2,[121212,121234,123434]),
   (123132,4,0,[123123,123432]),
   (123132,3,0,[121312,123134]),
   (123134,2,1,[123143,123234]),
   (123142,2,1,[123132,123242]),
   (123142,3,0,[121342,123124]),
   (123143,4,0,[123142,123413]),
   (123143,3,0,[121343,123123]),
   (123212,3,4,[121342,123214,123232]),
   (123232,2,1,[123132,123242]),
   (123234,2,1,[123134,123243]),
   (123242,4,0,[123212,123243]),
   (123412,4,0,[123142,123413]),
   (123413,2,1,[123414,123423]),
   (123432,4,0,[123132,123423]),
   (123434,3,4,[121213,123414,123432])]

set_option maxHeartbeats 3000000 in
-- Check all rim words and all three concealed names.
theorem sound_requests : ∀ r ∈ requests, soundRequest r := by decide +kernel

set_option maxHeartbeats 3000000 in
-- Each question checks every possible return on the rim.
theorem sound_turns : ∀ r ∈ questions, soundTurn r := by decide +kernel

end Twin

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
