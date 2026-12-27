import MettapediaFourColor.LocalPortFloodIsolatedContact

/-!
# An isolated large face can have only hexagonal neighbours in the residual problem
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


include g six in
theorem large_contact {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (ball : ExceptBall (dual D sph) v 5 v)
    (space : ¬CrowdedHigh (dual D sph)) : TaitColorable G :=
  isolated_contact D sph g six (fields_from_geometry D sph g six (.inl space)) five link ball

include g six in
theorem sole_high_contact {p v : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v)
    (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v) : TaitColorable G :=
  large_contact D sph g six five link (ExceptBall.of_global major) (one_large major)

/-- For each contact, the large face has a second large face nearby.
If the pentagon cannot see it, *both* common neighbours must do so. -/
def CrownsJoined : Prop :=
  ∀ p : Face D, ShortFaces.size D.toRotationSystem p = 5 →
    ∀ v, (dual D sph).Adj p v → 7 ≤ ShortFaces.size D.toRotationSystem v →
      SecondLarge D sph v v 5 ∧
      (SecondLarge D sph v p 4 ∨ ∀ j, (dual D sph).Adj p j → (dual D sph).Adj v j →
        (dual D sph).degree j = 5 ∧ SecondLarge D sph v j 4)

include g six fields in
theorem joined_crowns (no : ¬TaitColorable G) : CrownsJoined D sph := by
  let u := unique_edges D sph g six.1
  intro p h v link _
  have small {x n} (s : ¬SecondLarge D sph v x n) : ExceptBall (dual D sph) v n x := by
    by_contra fail
    obtain ⟨i,d,m,w⟩ := not_except_iff.mp fail
    exact s ⟨i,d,m.trans (dual_degree D sph u i).le,w⟩
  have five := (dual_degree D sph u p).trans h
  constructor
  · by_contra e
    exact no (isolated_contact D sph g six fields five link (small e))
  apply or_iff_not_imp_left.mpr
  intro s j adj edge
  have pen : (dual D sph).degree j = 5 := by
    by_contra e
    exact no (touching_transition D sph g six fields five link adj edge e (small s))
  refine ⟨pen,?_⟩
  by_contra e
  exact no (paired_pentagons D sph g six fields five pen link adj edge (small s) (small e))

end Flood

end
end FourColor.Augment.Local.Port.Height
