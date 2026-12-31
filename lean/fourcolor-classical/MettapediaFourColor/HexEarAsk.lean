import MettapediaFourColor.HexEarCap

/-!
# The possible replies to the nine requests
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}

abbrev Request := ℕ × List ℕ

/-- Each row gives the map and all permitted six-digit replies.
The first row retains a triangle. The other eight fold each hidden
site onto the visible boundary. -/
def requests : List Request :=
  [(12345678,[121232,121234,121314,121324,121342,123134,123212,
             123232,123234,123242,123412,123413,123414,123434]),
   (17371177,[121212,121312,123132,123232,123432]),
   (616343663,[121212,121232,121313,121323,121343]),
   (12341122,[121232,121342,123142,123212,123242,123412]),
   (616345663,[121213,121234,121312,121314,121324,121342]),
   (12145010,[121232,121234,123232,123234,123242,123243]),
   (32343033,[121212,121232,123212,123232,123242]),
   (612365666,[123212,123213,123214,123412,123413,123414]),
   (12343003,[123212,123232,123242,123414,123424,123434])]

abbrev soundRequest (r : Request) := r.1 ∈ maps ∧
  ∀ n ∈ names, n ∈ r.2 ∨ ∀ a, Tip (group r.1) (word n) a →
    ∀ b, Left (group r.1) (word n) a b →
    ∀ c, ¬ Right (group r.1) (word n) a b c

set_option maxHeartbeats 3000000 in
-- Three hidden names and the twelve contacts off the hexagon.
theorem sound_requests : ∀ r ∈ requests, soundRequest r := by decide +kernel

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
