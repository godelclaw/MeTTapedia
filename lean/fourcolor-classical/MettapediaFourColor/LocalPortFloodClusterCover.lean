import MettapediaFourColor.LocalPortFloodShortApproach

/-!
# A close pair of large faces near every pentagon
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


/-- Every pentagon has a large face within four steps that has another
large face within five. Within three steps every large face must do so. -/
def ClusterCover (H : SimpleGraph W) [H.LocallyFinite] :=
  ∀ p, H.degree p = 5 → NearCluster H 4 p ∧
    ∀ v, 7 ≤ H.degree v → (∃ r : H.Walk p v, r.length ≤ 3) → ¬ExceptBall H v 5 v

include g six fields in
theorem cluster_cover (no : ¬TaitColorable G) : ClusterCover (dual D sph) := by
  intro p h
  have paired : ∀ v, 7 ≤ (dual D sph).degree v →
      (∃ r : (dual D sph).Walk p v, r.length ≤ 3) → ¬ExceptBall (dual D sph) v 5 v :=
    fun _ k e z => no (short_approach D sph g six fields h k z e)
  refine ⟨?_,paired⟩
  by_cases low : SmallBall (dual D sph) 3 p
  · obtain ⟨v,k,r,w,t,l,s⟩ := fourth_fork D sph g six fields h low no
    exact ⟨v,w,t,k,l,r,s⟩
  obtain ⟨v,k,r,i⟩ := not_small_iff.mp low
  obtain ⟨w,t,l,s⟩ := not_except_iff.mp (paired v k ⟨r,i⟩)
  exact ⟨v,w,t.symm,k,l,⟨r,Nat.le_succ_of_le i⟩,s⟩

include g six in
theorem uncrowded_far_colour {p : Face D}
    (few : ¬CrowdedHigh (dual D sph)) (five : (dual D sph).degree p = 5)
    (safe : FarClusters (dual D sph) 4 p) : TaitColorable G := by
  by_contra no
  have f := fields_from_geometry D sph g six (.inl few)
  exact near_cluster_iff.mp (cluster_cover D sph g six f no p five).1 safe

def CoveredRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (data : Data H) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected H → 20 ≤ Fintype.card W → Geometry H →
    (∀ i j, H.Adj i j → ∃ f, FourColor.Augment.Local.Single H i j f) →
    ClusterCover (dual data sphere) →
    ∀ r U, Residual H (FourColor.Augment.Local.around data) r U → ∃ q, Better H r q

theorem covered_iff : ResidualGain ↔ CoveredRemaining := by
  constructor
  · intro gain W _ _ H _ data sphere internal count geom all _ r U state
    exact gain H data sphere internal count geom all r U state
  intro rest W _ _ H _ data sphere internal count geom all r U state
  by_cases col : TaitColorable H
  · exact gain_of_tait geom state.narrow col
  apply rest H data sphere internal count geom all _ r U state
  exact cluster_cover data sphere geom internal (wheel_fields data sphere geom all) col

theorem onePair_of_cover (h : CoveredRemaining) : OnePair :=
  onePair_of_residual (covered_iff.mpr h)

end Flood

end
end FourColor.Augment.Local.Port.Height
