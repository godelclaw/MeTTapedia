import MettapediaFourColor.LocalPortConfluenceReal
import MettapediaFourColor.StraightSlope

/-!
# A decagonal boundary on a spherical triangulation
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

open Port.Dual.Rolling.Confluence

theorem merge_disk {z : Fin 10 → Face D} {f : Fin 5 → Face D} (rows : Rows R z f)
    (j : Fin 10) :
    PlanarCuts (erase H (inner f)) (fun l => z (j+l)) := by
  refine planar_disk D sph uniq g (h := f 0) ⟨0,rfl⟩ (rows.hub.spoke 0) rows.star
    (fun _ _ e => add_left_cancel (rows.ext geo e)) (by decide)
    (fun _ => rows.far geo _) ?_ ?_
  · intro l
    rw [← add_assoc]
    exact rows.sectors _
  · intro a s t ha hs ht c
    obtain ⟨l,u,v⟩ := rows.account a s t ha hs ht c
    exact ⟨l-j,by rw [add_sub_cancel, u],by rw [← add_assoc,add_sub_cancel,v]⟩

end
end Sphere
end FourColor.Augment.Local.Straight
