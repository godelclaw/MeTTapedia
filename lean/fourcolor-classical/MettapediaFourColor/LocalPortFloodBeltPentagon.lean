import MettapediaFourColor.LocalPortFloodSharedPetals

/-!
# An isolated large face cannot have a pentagon within two steps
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
theorem belt_pentagon {v a : Face D}
    (high : 7 ≤ (dual D sph).degree v) (zone : ExceptBall (dual D sph) v 5 v)
    (five : (dual D sph).degree a = 5) (near : CloseTwo (dual D sph) v a) :
    TaitColorable G := by
  by_contra no
  let H := dual D sph
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  have B := belt D sph g six fields zone no
  obtain ⟨s,seat⟩ := seat_of_shared geo (B.near high five near)
  have vs := seat.choose_spec.1.1
  obtain ⟨x,l⟩ := across_hex geo B vs
  have ne : a ≠ v := by rintro rfl; omega
  obtain ⟨e,f⟩ := Ray.seat geo l (B.first _ vs) (.inl seat) ne
  let d : H.Dart := ⟨(x,a),e⟩
  have size : H.degree d.fst = 1 + 5 := B.single x s l.stem l.edge l.far l.one
  have small := (zone.step l.edge.symm).step l.stem.symm
  have link := read_hex geo d size
  obtain ⟨r,eq,cases⟩ := Ray.seam_play geo l small B five f link
  have ray : Ray H v (petal (turn D sph u) d (-r)) d.fst := by
    change petal (turn D sph u) d (-r) = s at eq
    rw [eq]
    exact l
  have full : Nonempty (H.Coloring Color) := by
    rcases cases with ⟨k,inst,L,A,ord,test,play,w⟩|ac
    · exact private_wheel geo d size w ord (actual D sph u g geo) fields small high
        ray test play (disk D sph u g geo L d size w ord).divides
    · have cross := ray_across geo link r
      rw [eq] at cross
      exact (no (axial_colour_at D sph g six fields high zone l cross ac.1
        ac.2 five e f)).elim
  obtain ⟨col⟩ := full
  apply no
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (col i)) sph g
  exact fun l w => col.valid (show H.Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

end Flood

end
end FourColor.Augment.Local.Port.Height
