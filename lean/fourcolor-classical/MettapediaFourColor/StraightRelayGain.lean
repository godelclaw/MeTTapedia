import MettapediaFourColor.StraightRelayEuler
import MettapediaFourColor.StraightBareGain
import MettapediaFourColor.StraightPoleIncidenceGain

/-!
# Colouring from transfers between large vertices
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)

local notation "H" => (dual D sph)

open Surround
variable (six : CubicDualInternallySixConnected G)
include g six

theorem relay_needed (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    120 + Relay.reserve H ≤ Relay.burden H + 4 * Relay.partners H :=
  Relay.required (geometry D sph (unique_edges D sph g six.1) g six)
    (strip_rules D sph g six start fail)

theorem relay_colour (start : EraseLow H ∨ ¬CrowdedHigh H)
    (low : Relay.burden H + 4 * Relay.partners H < 120 + Relay.reserve H) :
    TaitColorable G := by
  by_contra fail
  exact low.not_ge (relay_needed D sph g six start fail)

/-- A bound using just the number of oriented five-five edges and
the number of vertices of degrees seven to nine meeting both a five
and another large vertex. -/
theorem relay_sparse (start : EraseLow H ∨ ¬CrowdedHigh H)
    (low : 7 * (Relay.sites H).card + 2 * Relay.partners H < 60) :
    TaitColorable G := by
  apply relay_colour D sph g six start
  have lim : Relay.burden H ≤ 14 * (Relay.sites H).card :=
    Relay.limit_sum (geometry D sph (unique_edges D sph g six.1) g six)
  omega

theorem relay_separate (start : EraseLow H ∨ ¬CrowdedHigh H) (sep : Relay.Separate H)
    (few : (Relay.sites H).card ≤ 8) : TaitColorable G := by
  apply relay_sparse D sph g six start
  rw [Relay.none sep]
  omega

theorem relay_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (low : Relay.burden H + 4 * Relay.partners H < 120 + Relay.reserve H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (relay_colour D sph g six (.inl (erase_single D sph g all)) low)

end
end Sphere
end FourColor.Augment.Local.Straight
