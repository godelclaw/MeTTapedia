import MettapediaFourColor.LocalPortFloodOneSpoke

/-!
# Pentagons with no large face in two steps need two distinct approaches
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
  (six : CubicDualInternallySixConnected G)


variable (fields : WheelFields (dual D sph))


include g six fields in
theorem one_spoke_colour {p : Face D}
    (wide : Belts (dual D sph))
    (iso : ∀ a, (dual D sph).degree a = 5 → Isolated (dual D sph) a)
    (five : (dual D sph).degree p = 5) (low : SmallBall (dual D sph) 2 p)
    (one : OneSpoke (dual D sph) p) : TaitColorable G := by
  obtain ⟨_,e,t,a⟩ := OneSpoke.free (geometry D sph (unique_edges D sph g six.1) g six)
    wide low (iso p five) one
  exact open_neighbour D sph g six fields iso five e t a

include g six in
theorem separated_belts (none : ¬LargePair (dual D sph) 5)
    (no : ¬TaitColorable G) : Belts (dual D sph) ∧
    ∀ a, (dual D sph).degree a = 5 → Isolated (dual D sph) a := by
  have zone (i) (t : 7 ≤ (dual D sph).degree i) : ExceptBall (dual D sph) i 5 i := by
    by_contra miss
    obtain ⟨w,d,k,t',u⟩ := not_except_iff.mp miss
    exact none ⟨i,w,d.symm,t,k,t',u⟩
  have fields := fields_from_geometry D sph g six (.inl (thin_of_no_pair none).uncrowded)
  exact ⟨fun i t => ⟨zone i t,belt D sph g six fields (zone i t) no⟩,
    fun _ h => rays_isolated D sph g six fields h (fun i t _ => zone i t) no⟩

include g six in
theorem separated_one_spoke {p : Face D} (none : ¬LargePair (dual D sph) 5)
    (five : (dual D sph).degree p = 5) (low : SmallBall (dual D sph) 2 p)
    (one : OneSpoke (dual D sph) p) : TaitColorable G := by
  by_contra no
  obtain ⟨wide,iso⟩ := separated_belts D sph g six none no
  have fields := fields_from_geometry D sph g six (.inl (thin_of_no_pair none).uncrowded)
  exact no (one_spoke_colour D sph g six fields wide iso five low one)

end Flood

end
end FourColor.Augment.Local.Port.Height
