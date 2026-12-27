import MettapediaFourColor.LocalPortFloodNearby

/-!
# What a failure of strict gain forces in the actual face graph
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

def NearLarge (p : Face D) (n : ℕ) :=
  ∃ q, 7 ≤ ShortFaces.size D.toRotationSystem q ∧
    ∃ w : (dual D sph).Walk p q, w.length ≤ n

def Concentrated :=
  ∀ p : Face D, ShortFaces.size D.toRotationSystem p = 5 →
    NearLarge D sph p 4 ∧
      (∀ i, (dual D sph).Adj p i → ShortFaces.size D.toRotationSystem i = 5 →
        NearLarge D sph p 3)

include g six space in
theorem concentrated {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (no : ¬∃ q, Better G r q) : Concentrated D sph := by
  intro p five
  have force (n : ℕ) (play : SmallBall (dual D sph) n p → TaitColorable G) :
      NearLarge D sph p n := by
    have fail : ¬SmallBall (dual D sph) n p :=
      fun small => no (gain_of_tait g state (play small))
    obtain ⟨i,m,w⟩ := not_small_iff.mp fail
    exact ⟨i,m.trans (dual_degree D sph (unique_edges D sph g six.1) i).le,w⟩
  refine ⟨force 4 (distant_five D sph g six space five),?_⟩
  rintro i ⟨e,rfl,rfl⟩ m
  exact force 3 fun small => distant_touch D sph g six space five small (e := e) rfl m

end Flood

end
end FourColor.Augment.Local.Port.Height
