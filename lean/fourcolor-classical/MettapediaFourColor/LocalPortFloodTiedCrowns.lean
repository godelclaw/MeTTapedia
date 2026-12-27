import MettapediaFourColor.LocalPortFloodMixedLink

/-!
# Necessary restrictions at every surviving large neighbour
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


def CrownsTied : Prop :=
  ∀ p : Face D, ShortFaces.size D.toRotationSystem p = 5 →
    ∀ v, (dual D sph).Adj p v → 7 ≤ ShortFaces.size D.toRotationSystem v →
      (∀ x, (dual D sph).Adj p x → v ∉ Wheel.core (dual D sph) x →
        SecondLarge D sph v x 3 ∨ (dual D sph).degree x ≠ 5) ∧
      (SecondLarge D sph v p 4 ∨ ∀ j, (dual D sph).Adj p j → (dual D sph).Adj v j →
        (dual D sph).degree j = 5) ∧
      (SecondLarge D sph v v 5 ∨ ∀ j, (dual D sph).Adj v j → (dual D sph).degree j = 5)

include g six fields in
theorem tied_crowns (no : ¬TaitColorable G) : CrownsTied D sph := by
  let u := unique_edges D sph g six.1
  intro p h v link _
  have small {x n} (s : ¬SecondLarge D sph v x n) : ExceptBall (dual D sph) v n x := by
    by_contra fail
    obtain ⟨i,d,m,w⟩ := not_except_iff.mp fail
    exact s ⟨i,d,m.trans (dual_degree D sph u i).le,w⟩
  have five := (dual_degree D sph u p).trans h
  refine ⟨?_,?_,?_⟩
  · intro x e z
    exact or_iff_not_imp_left.mpr fun s short =>
      no (pentagon_pivot D sph g six fields five link e z (small s) short)
  · apply or_iff_not_imp_left.mpr
    intro s y e t
    by_contra wide
    exact no (touching_transition D sph g six fields five link e t wide (small s))
  exact or_iff_not_imp_left.mpr fun s =>
    entire_link D sph g six fields five link.symm (small s) no

end Flood

end
end FourColor.Augment.Local.Port.Height
