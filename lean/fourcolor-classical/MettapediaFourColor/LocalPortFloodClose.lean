import MettapediaFourColor.LocalPortFloodBreakdown

/-!
# Both ends of a short contact help locate the larger faces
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


variable (space : ¬CrowdedHigh (dual D sph))

def CrownsClose : Prop :=
  ∀ p : Face D, ShortFaces.size D.toRotationSystem p = 5 →
    NearLarge D sph p 3 ∨ (Isolated (dual D sph) p ∧
      ∀ x, (dual D sph).Adj p x → NearLarge D sph x 3)

include g six in
theorem no_large_iff {p : Face D} {n : ℕ} :
    ¬NearLarge D sph p n ↔ SmallBall (dual D sph) n p := by
  let u := unique_edges D sph g six.1
  constructor
  · intro no
    by_contra fail
    obtain ⟨i,m,w⟩ := not_small_iff.mp fail
    exact no ⟨i,m.trans (dual_degree D sph u i).le,w⟩
  rintro h ⟨q,m,w⟩
  exact not_small_iff.mpr ⟨q,m.trans (dual_degree D sph u q).symm.le,w⟩ h

include g six space in
theorem close_crowns {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : CrownsClose D sph := by
  intro p five
  by_cases n : NearLarge D sph p 3
  · exact .inl n
  have center := (no_large_iff D sph g six).mp n
  let u := unique_edges D sph g six.1
  have iso : Isolated (dual D sph) p := by
    refine ⟨(dual_degree D sph u _).trans five,?_⟩
    intro i e
    have low : 5 ≤ (dual D sph).degree i := (geometry D sph u g six).minimum_degree i
    have high := (center.step e).here
    have off : (dual D sph).degree i ≠ 5 := by
      intro m
      obtain ⟨a,rfl,rfl⟩ := e
      exact no (gain_of_tait g state (distant_touch D sph g six space five center
        (e := a) rfl ((dual_degree D sph u _).symm.trans m)))
    omega
  refine .inr ⟨iso,?_⟩
  intro x e
  by_contra far
  exact no (gain_of_tait g state (distant_isolated D sph g six space iso e
    ((no_large_iff D sph g six).mp far) center))

end Flood

end
end FourColor.Augment.Local.Port.Height
