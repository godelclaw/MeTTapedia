import MettapediaFourColor.StraightPoleStairAt
import MettapediaFourColor.LocalPortPlateExterior
import MettapediaFourColor.LocalPortStripTipSupply
import MettapediaFourColor.LocalPortStripTurnSupply

/-!
# Geometric supply for the three continuations of a strip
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


open Port.Wheel.Parallel RimWord Surround ExceptionalOverlap ExceptionalCoreCollision
open BentStrip Port.Height PlanarCuts
include g geo

theorem plate_tait {P : Plate} {z : P.Label → Face D}
    (clear : ¬CrowdedHigh H) (h : Plate.Chart P R z) (room : P.Boundary)
    (connected : ∀ i j : P.Cell, Relation.ReflTransGen (fun c d => P.AtCell c (P.base d)) i j)
    (inside : twoInside P) (c : P.Cell)
    (repair : Divides (P.chartGraph H z) (z ∘ P.rim) →
      ∀ {q}, Vertex.Proper (P.chartGraph H z) q →
        ∃ f, Vertex.Route (P.chartGraph H z) q f ∧ Vertex.Proper H f) :
    TaitColorable G := by
  obtain ⟨_,field⟩ := chart_field geo (actual D sph uniq g geo) clear h room inside c
  obtain ⟨f,_,proper⟩ := repair (plate_divides D sph uniq g geo h room connected) field
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact read.colour sph g proper

theorem short_strip (clear : ¬CrowdedHigh H) {z : Stair.frame.Label → Face D}
    (h : Plate.Chart Stair.frame R z) : TaitColorable G :=
  plate_tait D sph uniq g geo clear h Stair.room Stair.connected (by
    unfold twoInside
    decide +kernel) ⟨0,by decide⟩ (Stair.repair geo h)

theorem tip_strip (clear : ¬CrowdedHigh H) {z : Tip.frame.Label → Face D}
    (h : Plate.Chart Tip.frame R z) : TaitColorable G :=
  plate_tait D sph uniq g geo clear h Tip.room Tip.connected (by
    unfold twoInside
    decide +kernel) ⟨0,by decide⟩ (Tip.repair geo h)

theorem turn_strip (clear : ¬CrowdedHigh H) {z : Turn.frame.Label → Face D}
    (h : Plate.Chart Turn.frame R z) : TaitColorable G :=
  plate_tait D sph uniq g geo clear h Turn.room Turn.connected (by
    unfold twoInside
    decide +kernel) ⟨0,by decide⟩ (Turn.repair geo h)

end
end Sphere
end FourColor.Augment.Local.Straight
