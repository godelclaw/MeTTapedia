import MettapediaFourColor.LocalPortCubeFive
import MettapediaFourColor.LocalPortPlateDivide
import MettapediaFourColor.LocalPortContourDisk
import MettapediaFourColor.LocalPortExchangeSample

/-!
# Integrating edge differences around an erased connected chart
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

include sph g in
theorem outside_triangles {S : V → Prop} : Vertex.Cube.Triangles (Outside D S) := by
  have third (e : G.Dart) (out : ¬S e.snd) :
      ∃ k, (Outside D S).Adj (outer D e) k ∧ (Outside D S).Adj k (left D e) := by
    have d := outside_link (S := S) (e := advance D e) sph
      (fun h => out ((Dual.ends e).1 ▸ h.1))
    have v := outside_link (S := S) (e := spoke D e) sph (fun h => out h.1)
    rw [advance_left] at d
    rw [Dual.beside,Dual.behind sph g] at v
    exact ⟨_,v.symm,d.symm⟩
  rintro _ _ ⟨_,e,t,rfl,rfl⟩
  by_cases out : S e.snd
  · obtain ⟨k,d,v⟩ := third e.symm (fun h => t ⟨h,out⟩)
    exact ⟨k,v.symm,d.symm⟩
  exact third e out

include g geo h in
theorem plate_integrates (room : P.Boundary)
    (connected : P.Joined) :
    Contour.Integrates (P.chartGraph (dual D sph) z) ∧
      Vertex.Cube.Triangles (P.chartGraph (dual D sph) z) := by
  let I := P.support z
  have sectors (j : P.Site) : sector D I (z (P.rim j)) (z (P.rim (j+1))) := by
    obtain ⟨c,m⟩ := room.order j
    obtain ⟨e,u,v,w⟩ := corner D sph uniq (h.corner m)
    exact ⟨e,⟨c,u.symm⟩,w,v⟩
  have account (e : G.Dart) (s : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = z (P.rim j) ∧ outer D e = z (P.rim (j+1)) :=
    h.perimeter geo room s (read_corner D sph uniq e) fv fw
  obtain ⟨_,_,_,exhaust⟩ := zone_sides (z := z ∘ P.rim) sph
    g (wire_inj D sph uniq) (plate_inside D sph uniq h connected)
    (h.same geo room) (h.reverse geo room) (h.outside geo room) sectors account
  have eq : P.chartGraph (dual D sph) z = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,e,rfl,rfl⟩
      exact outside_link sph (fun h => exhaust e h.1 h.2 ⟨hv,hw⟩)
    rintro ⟨_,e,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,e,rfl,rfl⟩
  rw [eq]
  exact ⟨Contour.exterior sph g (plate_inside D sph uniq h connected),outside_triangles D sph g⟩

end Flood
end
end FourColor.Augment.Local.Port.Height
