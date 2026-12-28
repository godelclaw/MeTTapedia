import MettapediaFourColor.LocalPortPlateInside

/-!
# Reading the planar boundary of a connected chart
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

open FourColor.Augment.Local.Port.Wheel.Parallel Plate
variable {P : Plate}

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (turn D sph uniq))
  {z : P.Label → Face D} (h : Chart P (turn D sph uniq) z)

include g geo h in
theorem plate_divides (room : P.Boundary)
    (connected : ∀ i j : P.Cell, Relation.ReflTransGen (fun c d => P.AtCell c (P.base d)) i j) :
    Divides (P.chartGraph (dual D sph) z) (z ∘ P.rim) := by
  let I := P.support z
  have sectors (j : P.Site) : sector D I (z (P.rim j)) (z (P.rim (j+1))) := by
    obtain ⟨c,m⟩ := room.order j
    obtain ⟨e,u,v,w⟩ := corner D sph uniq (h.corner m)
    exact ⟨e,⟨c,u.symm⟩,w,v⟩
  have account (e : G.Dart) (s : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = z (P.rim j) ∧ outer D e = z (P.rim (j+1)) :=
    h.perimeter geo room s (read_corner D sph uniq e) fv fw
  obtain ⟨f,ring,read,exhaust⟩ := zone_sides (z := z ∘ P.rim) sph
    g (wire_inj D sph uniq) (plate_inside D sph uniq h connected)
    (h.same geo room) (h.reverse geo room) (h.outside geo room) sectors account
  have eq : P.chartGraph (dual D sph) z = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,e,rfl,rfl⟩
      exact outside_link sph (fun h => exhaust e h.1 h.2 ⟨hv,hw⟩)
    rintro ⟨_,e,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,e,rfl,rfl⟩
  rw [eq,← read]
  exact (ring.planar sph g).divides

end Flood
end
end FourColor.Augment.Local.Port.Height
