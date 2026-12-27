import MettapediaFourColor.LocalPortFloodSoloTriangle
import MettapediaFourColor.LocalPortLowFaces

/-!
# The four words remaining after the overlap repair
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


open Moment.Chamber

theorem clear_flags : ∀ w : Fin 5 → Bool, w 0 = true →
    (∀ i, w i = true → w (i + 1) = true → w (i + 1 + 1) = true → False) →
    ∃ a : Fin 5, ReadsFlags arcEight w a ∨ ReadsFlags Rim56556.shell w a ∨
      ReadsFlags Rim56666.shell w a ∨ ReadsFlags Rim56566.shell w a := by
  unfold ReadsFlags
  decide +kernel

include sph g in
theorem read_clear {p : Face D} {d : Fin 5 → G.Dart} (cy : Cycle D p d)
    (five : ShortFaces.size D.toRotationSystem p = 5)
    (clear : LowFaces.Clear D) (i : Fin 5) : flags D d i = true →
    flags D d (i + 1) = true → flags D d (i + 1 + 1) = true → False := by
  unfold flags
  simp only [decide_eq_true_eq]
  intro a c e
  apply clear (d (i + 1)) (by rw [cy.mem]; exact five) c
  · rw [cy.next]; exact e
  have eq := Layer.Bend.preceding sph g (d i)
  rw [cy.next] at eq
  rw [eq]; exact a

end Flood

end
end FourColor.Augment.Local.Port.Height
