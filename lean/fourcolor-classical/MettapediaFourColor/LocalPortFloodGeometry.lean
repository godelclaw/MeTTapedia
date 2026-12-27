import MettapediaFourColor.LocalPortFloodCentre

/-!
# All the wheel hypotheses from the residual geometry alone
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

include g six in
theorem geometry : WheelGeometricDomain.Data (turn D sph uniq) where
  cyclic := ActualDualRotation.cyclic _ _ _
  triangular := triangle_faces D sph uniq
  triangle_facial := fun _ _ _ => triangle_facial D sph uniq g six.1
  four_cycle_chord := fun _ _ _ _ => chord D sph uniq g six.1
  five_filling := common_neighbor D sph uniq g six
  minimum_degree := fun i => by
    rw [dual_degree D sph uniq]
    exact Contact.girth D sph g i

/-- Only primal darts and the lengths of their actual face orbits enter the profile. -/
def Run (n : ℕ) (e : G.Dart) : Prop :=
  ShortFaces.size D.toRotationSystem (left D e) = 5 ∧
  ∀ i : Index 0, ShortFaces.across D.toRotationSystem
    ((advance D)^[(-i).val] e) = if i.val < n then 5 else 6

theorem transport (e : G.Dart) (i : ℕ) :
    WheelNeighborhood.around (turn D sph uniq) (wire D sph uniq e) i =
      wire D sph uniq ((advance D)^[i] e) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← WheelNeighborhood.around_step,ih,Function.iterate_succ_apply']
    exact ActualDualRotation.data_step _ _ _ _

theorem read_run {n : ℕ} {e : G.Dart} (h : Run D n e) :
    (dual D sph).degree (wire D sph uniq e).fst = 5 ∧
    ∀ i : Index 0,
      (dual D sph).degree (petal (turn D sph uniq) (wire D sph uniq e) (-i)) =
        if i.val < n then 5 else 6 := by
  constructor
  · rw [dual_degree D sph uniq]
    exact h.1
  intro i
  unfold petal WheelNeighborhood.neighbor
  rw [transport,dual_degree D sph uniq]
  exact h.2 i

end Flood

end
end FourColor.Augment.Local.Port.Height
