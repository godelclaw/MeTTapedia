import MettapediaFourColor.LocalPortDiamondAtlas
import MettapediaFourColor.LocalPortTripleDisk
import MettapediaFourColor.StraightAxisGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# All required cuts on the spherical dual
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


include g geo

theorem basic_atlas : Triple.Atlas R where
  geo := geo
  five := fun c => at_hub D sph uniq g c (by decide)
  six := fun c => at_hub D sph uniq g c (by decide)
  triangle := fun c => (at_triangle D sph uniq g geo c).patch
  seven := by
    intro h J Y b
    have a := b.seven
    refine planar_disk D sph uniq g (I := Triangle.inside (J 2) (J 1) (J 0)) (h := J 1)
      (.inr (.inl rfl)) a.xy.symm ?_ b.distinct (by decide) b.far b.sectors b.account
    rintro i (rfl|rfl|rfl)
    exacts [.inr a.xy.symm,.inl rfl,.inr a.yu]

theorem diamond_atlas : Diamond.Atlas R where
  basic := basic_atlas D sph uniq g geo
  cuts := by
    intro x t y h b f
    refine (planar_disk D sph uniq g (I := Diamond.Core x t y h) (h := h)
      (.inr (.inr (.inr rfl))) (f.top.spoke 1) ?_ (f.distinct geo) (by decide)
      (f.far geo) f.sector (fun _ _ _ => f.account)).divides
    rintro _ (rfl|rfl|rfl|rfl)
    exacts [.inr (f.top.spoke 0),.inr (f.top.spoke 1),.inr (f.top.spoke 2),.inl rfl]

end
end Sphere
end FourColor.Augment.Local.Straight
