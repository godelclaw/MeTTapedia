import MettapediaFourColor.LocalPortWingsInside

/-!
# One planar boundary for both wings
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

open FourColor.Augment.Local.Port.Wheel.Parallel Wings

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (turn D sph uniq))
  {z : Label → Face D} (h : Chart (turn D sph uniq) z)

include g geo h in
theorem wings_divides (inj : Function.Injective z) :
    Divides (chartGraph (dual D sph) z) (z ∘ Wings.rim) := by
  let I := support z
  have sectors (j : Wings.Site) : sector D I (z (Wings.rim j)) (z (Wings.rim (j+1))) := by
    obtain ⟨c,m⟩ := Wings.order j
    obtain ⟨e,u,v,w⟩ := corner D sph uniq (h.corner m)
    exact ⟨e,⟨c,u.symm⟩,w,v⟩
  have account (e : G.Dart) (s : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = z (Wings.rim j) ∧ outer D e = z (Wings.rim (j+1)) :=
    h.perimeter geo s (read_corner D sph uniq e) fv fw
  obtain ⟨f,ring,read,exhaust⟩ := zone_ring sph
    g (wire_inj D sph uniq) (wings_inside D sph uniq h)
    (inj.comp rim_inj) (by decide +kernel) (Wings.outside inj) sectors account
  have eq : chartGraph (dual D sph) z = Outside D (zone D I) := by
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
