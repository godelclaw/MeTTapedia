import MettapediaFourColor.StraightCrownPair
import MettapediaFourColor.StraightSoleEscape

/-!
# An eight-site repair with a high vertex on the boundary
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
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)


open Surround Surround.Incidence EvenWheelBoundaryReading
open Port.Wheel.Parallel Port.Wheel Surround.Pay

open Pay.Angle.Isolated.Rebate Junction.DoubleCrown

include g geo in
theorem no_crown (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    NoCrown R := by
  intro z high chart
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  have disk := plate_divides D sph uniq g geo chart room Junction.DoubleCrown.connected
  let c : frame.Cell := ⟨0, by decide⟩
  have field : ∃ f, Vertex.Proper (frame.chartGraph H z) f := by
    rcases start with erase|clear
    · have a : frame.AtCell c (frame.rim 4) := by decide
      have low : frame.count c ≤ 6 := by decide
      obtain ⟨f,ok⟩ := erase high (chart.adj a).symm ((chart.size c).trans_le low)
      exact ⟨f,fun _ _ e => ok e.2.2 (fun t => e.1 ⟨c,t.symm⟩)
        (fun t => e.2.1 ⟨c,t.symm⟩)⟩
    exact chart_field geo (actual D sph uniq g geo) clear chart room Junction.DoubleCrown.inside c
  obtain ⟨_,f⟩ := field
  obtain ⟨_,_,proper⟩ := chart.route geo room disk f (Plate.possible _ _ Junction.DoubleCrown.cover)
    (Junction.DoubleCrown.reach _ (fun i => f (chart.sides geo room i)))
  exact fail (read.colour sph g proper)

end
end Sphere
end FourColor.Augment.Local.Straight
