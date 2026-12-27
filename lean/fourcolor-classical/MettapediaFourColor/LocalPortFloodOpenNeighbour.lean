import MettapediaFourColor.LocalPortFloodChooseWheel

/-!
# Opening any hexagonal neighbour with adjacent contacts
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
theorem open_neighbour {p x : Face D}
    (iso : ∀ a, (dual D sph).degree a = 5 → Isolated (dual D sph) a)
    (five : (dual D sph).degree p = 5) (px : (dual D sph).Adj p x)
    (low : SmallBall (dual D sph) 2 x) (close : ¬SpreadSites (dual D sph) x) :
    TaitColorable G := by
  let H := dual D sph
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let d : H.Dart := ⟨(x,p),px.symm⟩
  let z (i : Index 1) := petal (turn D sph u) d (-i)
  have size : H.degree d.fst = 1 + 5 := (iso _ five).2 _ px
  have link : HexLink H x p z := read_hex geo d size
  have small (i) : H.degree (z i) = 5 ∨ H.degree (z i) = 6 := by
    have mn : 5 ≤ H.degree (z i) := geo.minimum_degree _
    have mx : H.degree (z i) ≤ 6 := (low.step (link.2.2.1 i)).here
    omega
  have sep (i j) (e : Near i j) (m : H.degree (z i) = 5) : H.degree (z j) = 6 :=
    (iso _ m).2 _ ((link.2.2.2.2 i j).mpr e)
  obtain ⟨k,inst,L,ord,test,w⟩ := plays_for (fun i => H.degree (z i)) five small sep
  obtain ⟨col⟩ := choose_wheel geo d size w ord (actual D sph u g geo) fields low close test
    (disk D sph u g geo L d size w ord).divides
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (col i)) sph g
  exact fun l w => col.valid (show H.Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

end Flood

end
end FourColor.Augment.Local.Port.Height
