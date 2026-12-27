import MettapediaFourColor.StraightSphereDisk

/-!
# The disk supplied at every actual five-six contact
-/
namespace FourColor.Augment.Local.Straight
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

include g geo in
theorem window_disk {x y : Face D} (five : (dual D sph).degree x = 5)
    (six : (dual D sph).degree y = 6) (edge : (dual D sph).Adj x y) :
    ∃ (s : Strip (dual D sph) 1) (t : s.Seat),
      s.c 0 = x ∧ s.c 1 = y ∧ (s.window t).Disk := by
  obtain ⟨s,rfl,rfl,t,a,b⟩ := oriented_contact geo five six edge
  exact ⟨s,t,rfl,rfl,facing_disk D sph uniq g geo s t ⟨a,b⟩⟩

end
end FourColor.Augment.Local.Straight
