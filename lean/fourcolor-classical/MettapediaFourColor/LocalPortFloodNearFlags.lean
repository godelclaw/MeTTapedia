import MettapediaFourColor.LocalPortFloodRunTests

/-!
# Read all seven nonempty patterns using only the degrees around the chosen face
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


variable (thin : Thin (dual D sph))

theorem touched_flags : ∀ w : Fin 5 → Bool, w 0 = true →
    ∃ a : Fin 5, ReadsFlags arcEight w a ∨ ReadsFlags Rim56556.shell w a ∨
      ReadsFlags arcSix w a ∨ ReadsFlags Rim55555.shell w a ∨
      ReadsFlags Rim55566.shell w a ∨ ReadsFlags Rim56666.shell w a ∨
      ReadsFlags Rim56566.shell w a := by
  unfold ReadsFlags
  decide +kernel

include sph g six in
theorem read_near {p : Face D} {d : Fin 5 → G.Dart} (cy : Cycle D p d)
    (small : SmallBall (dual D sph) 2 p) (a : Fin 5)
    {k : ℕ} [NeZero k] {L : Layout 0 k} (width : ∀ i, L.width i = 1 ∨ L.width i = 2)
    (h : ReadsFlags L (flags D d) a) (i : Index 0) :
    ShortFaces.across D.toRotationSystem ((advance D)^[(-i).val] (d a)) = L.width i + 4 := by
  rw [offset D cy a,show ((-i).val : Fin 5) = -i by fin_cases i <;> rfl]
  have z := h i
  unfold flags at z
  rw [decide_eq_true_eq] at z
  let v := outer D (d (a + -i))
  have edge : (dual D sph).Adj p v := ⟨_,cy.mem _,rfl⟩
  have l := Contact.girth D sph g v
  have u : ShortFaces.size D.toRotationSystem v ≤ 6 :=
    (dual_degree D sph (unique_edges D sph g six.1) v).symm.le.trans (small.step edge).here
  change ShortFaces.size D.toRotationSystem v = 5 ↔ L.width i = 1 at z
  change ShortFaces.size D.toRotationSystem v = L.width i + 4
  rcases width i with m|m <;> omega

end Flood

end
end FourColor.Augment.Local.Port.Height
