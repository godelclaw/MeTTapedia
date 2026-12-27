import MettapediaFourColor.LocalPortFloodGeometryFields

/-!
# Every contact with a large face requires another large face or another pentagon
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


def SecondLarge (v x : Face D) (n : ℕ) :=
  ∃ q, q ≠ v ∧ 7 ≤ ShortFaces.size D.toRotationSystem q ∧
    ∃ w : (dual D sph).Walk x q, w.length ≤ n

def CrownsAnchored : Prop :=
  ∀ p : Face D, ShortFaces.size D.toRotationSystem p = 5 →
    ∀ v, (dual D sph).Adj p v → 7 ≤ ShortFaces.size D.toRotationSystem v →
    (SecondLarge D sph v p 4 ∨ Paired (dual D sph) p ∨
      ∃ i, (dual D sph).Adj p i ∧ (dual D sph).degree i = 5) ∧
    ∀ x, (dual D sph).Adj p x → v ∉ Wheel.core (dual D sph) x →
      SecondLarge D sph v x 3 ∨ ∃ i, (dual D sph).Adj x i ∧ i ≠ p ∧ (dual D sph).degree i = 5

include g six in
theorem anchored_crowns (fields : WheelFields (dual D sph)) (no : ¬TaitColorable G) :
    CrownsAnchored D sph := by
  let u := unique_edges D sph g six.1
  intro p h v link _
  have small {x n} (s : ¬SecondLarge D sph v x n) : ExceptBall (dual D sph) v n x := by
    by_contra fail
    obtain ⟨i,d,m,w⟩ := not_except_iff.mp fail
    exact s ⟨i,d,m.trans (dual_degree D sph u i).le,w⟩
  have five := (dual_degree D sph u p).trans h
  constructor
  · by_cases s : SecondLarge D sph v p 4
    · exact .inl s
    by_cases t : Paired (dual D sph) p
    · exact .inr (.inl t)
    refine .inr (.inr ?_)
    by_contra m
    exact no (anchor_lonely D sph g six fields five link (small s)
      (fun i a b => m ⟨i,a,b⟩) t)
  intro x near far
  by_cases s : SecondLarge D sph v x 3
  · exact .inl s
  right
  by_contra m
  exact no (anchor_single D sph g six fields five link near far (small s)
    (fun i a d b => m ⟨i,a,d,b⟩))

end Flood

end
end FourColor.Augment.Local.Port.Height
