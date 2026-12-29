import MettapediaFourColor.LocalPortTollSelect
import MettapediaFourColor.LocalPortTollStar
import MettapediaFourColor.StraightWideGain
import MettapediaFourColor.StraightPoleHookStart

/-!
# From the diamond alternative to five disjoint contacts
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))


open BentStrip Port.Height PlanarCuts
open scoped Plate

set_option maxHeartbeats 2600000 in
-- Discharge the two reflected disk checks with their actual cyclic boundaries.
theorem reflected_strips (erase : EraseLow H) (laws : StripRules B)
    (fail : ¬TaitColorable G) : Toll.Block (Plate.reflect B) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  refine ⟨laws.backShort,?_,?_,laws.backHook⟩
  · intro z chart
    exact fail (capped_back D sph shared g ok (.inl erase) laws.cov chart
      (by unfold Plate.mirrors; decide +kernel) (by decide +kernel)
      (Junction.connectedVia Tip.frame.back (2 : Fin 7) (by decide +kernel))
      (by unfold twoInside; decide +kernel) ⟨0,by decide⟩ (by decide +kernel)
      (by decide +kernel) (Tip.repair (Plate.reflect_geo ok) chart))
  intro z chart
  exact fail (capped_back D sph shared g ok (.inl erase) laws.cov chart
    (by unfold Plate.mirrors; decide +kernel) (by decide +kernel)
    (Junction.connectedVia Turn.frame.back (2 : Fin 8) (by decide +kernel))
    (by unfold twoInside; decide +kernel) ⟨0,by decide⟩ (by decide +kernel)
    (by decide +kernel) (Turn.repair (Plate.reflect_geo ok) chart))

/-- The extra diamond hypothesis isolates the one repair which
needs a smaller plane map rather than an erased neighbour. -/
theorem forced_contacts (erase : EraseLow H) (diamond : Toll.NoDiamond B)
    (fail : ¬TaitColorable G) : Toll.Contacts H := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  have rules := strip_rules D sph g six (.inl erase) fail
  refine Toll.network geo ?_ rules.balance
  exact Toll.quiet geo rules diamond
    (fun op => fail (contract_tait D sph _ g geo erase op))
    (reflected_strips D sph g six erase rules fail)

theorem contact_gain (erase : EraseLow H) (diamond : Toll.NoDiamond B)
    (shortfall : ¬Toll.Contacts H) {r : V → F2} {U : Finset V} (state : Narrow G r U) :
    ∃ q, Better G r q :=
  gain_of_tait g state (Classical.byContradiction fun fail =>
    shortfall (forced_contacts D sph g six erase diamond fail))

theorem isolated_pair_tait (erase : EraseLow H) (sep : Relay.Separate H)
    (diamond : Toll.NoDiamond B) : TaitColorable G :=
  Classical.byContradiction fun fail => (forced_contacts D sph g six erase diamond fail).touch sep

theorem isolated_pair_gain (erase : EraseLow H) (sep : Relay.Separate H)
    (diamond : Toll.NoDiamond B)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (isolated_pair_tait D sph g six erase sep diamond)

end
end Sphere
end FourColor.Augment.Local.Straight
