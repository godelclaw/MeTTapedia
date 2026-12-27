import MettapediaFourColor.LocalPortFloodGeometry

/-!
# A strict improvement from the primal incidence pattern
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

variable (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)

include sph g six low

theorem run_colour {e : G.Dart} (h : Run D 1 e ∨ Run D 3 e) : TaitColorable G := by
  let u := unique_edges D sph g six.1
  have geo := geometry D sph u g six
  have upper (i) : (dual D sph).degree i ≤ 6 := by
    rw [dual_degree D sph u]
    exact low i
  rcases h with h | h
  · obtain ⟨hd,t⟩ := read_run D sph u h
    have profile : ∀ i : Index 0,
        (dual D sph).degree (petal (turn D sph u) (wire D sph u e) (-i)) =
          Rim56666.shell.width i + 4 := by
      intro i
      rw [t]
      fin_cases i <;> rfl
    exact colour D sph u g geo _ (wire D sph u e) hd profile Rim56666.order
      oneRun_pattern Rim56666.allowed Rim56666.solve (fun i _ => upper i)
  obtain ⟨hd,t⟩ := read_run D sph u h
  refine three_fives D sph u g geo (wire D sph u e) upper hd ?_
  intro i
  rw [t]
  fin_cases i <;> rfl

theorem run_gain {e : G.Dart} (h : Run D 1 e ∨ Run D 3 e) {r : V → F2} {U : Finset V}
    (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (run_colour D sph g six low h)

end Flood

end
end FourColor.Augment.Local.Port.Height
