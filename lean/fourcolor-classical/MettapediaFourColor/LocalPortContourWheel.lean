import MettapediaFourColor.LocalPortContourConflict
import MettapediaFourColor.LocalPortFloodMultiArc

/-!
# Every aligned wheel exterior integrates binary triangle data
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (turn D sph uniq))
  {n k s : ℕ} [NeZero k] [NeZero s] {keep : Index n → Bool} {O : Layout n s} {L : Layout n k}
  (d : (dual D sph).Dart)

local notation "I" => MultiArc.hidden keep (turn D sph uniq) d



include g geo in
theorem multi_integrates (align : MultiArc.Align keep O L)
    (arity : (dual D sph).degree d.fst = n + 5)
    (profile' : ∀ i : Index n,
      (dual D sph).degree (petal (turn D sph uniq) d (-i)) = L.width i + 4) :
    Contour.Integrates (MultiArc.graph keep (turn D sph uniq) d) := by
  let w := MultiArc.boundary align geo d arity profile'
  have sectors (j : Fin s) : sector D I (w j) (w (j+1)) := by
    obtain ⟨i,ne,c⟩ := MultiArc.forward align geo d arity profile' j
    obtain ⟨e,h,v,w⟩ := corner D sph uniq c
    refine ⟨e,?_,w,v⟩
    rw [h]
    exact ne
  have account (e : G.Dart) (h : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = w j ∧ outer D e = w (j+1) := by
    exact MultiArc.backward align geo d arity profile' h (read_corner D sph uniq e) fv fw
  obtain ⟨_,_,_,exhaust⟩ := zone_ring sph
    g (wire_inj D sph uniq) (multi_inside D sph uniq (keep := keep) d)
    (MultiArc.distinct align geo d arity profile') align.order.long
    (MultiArc.off align geo d arity profile') sectors account
  have eq : MultiArc.graph keep (turn D sph uniq) d = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,e,rfl,rfl⟩
      exact outside_link sph
        (fun h => exhaust e h.1 h.2 ⟨hv,hw⟩)
    rintro ⟨_,e,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,e,rfl,rfl⟩
  rw [eq]
  exact Contour.exterior sph g (multi_inside D sph uniq (keep := keep) d)

end Flood

end
end FourColor.Augment.Local.Port.Height
