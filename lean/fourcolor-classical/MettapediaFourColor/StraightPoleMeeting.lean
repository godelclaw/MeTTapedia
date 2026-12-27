import MettapediaFourColor.StraightPoleMiddleGain
import MettapediaFourColor.LocalPortFloodClusterCover
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The residual triangle or adjacent middles
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

open Surround

/-- Two companions lie within three steps of one another, or
a four-step geodesic between them admits an adjacent middle. -/
def Meeting (K : SimpleGraph V) [K.LocallyFinite] :=
  ∃ v a b, 7 ≤ K.degree v ∧ PartnerOf K v a ∧ PartnerOf K v b ∧ a ≠ b ∧
    ((∃ t : K.Walk a b, t.length ≤ 3) ∨
      (MiddleEdge K v a b ∧ (∃ t : K.Walk a b, t.length = 4) ∧
        ∀ t : K.Walk a b, 4 ≤ t.length))

omit [Fintype V] [DecidableEq V] in
theorem meeting_of_closed {K : SimpleGraph V} [K.LocallyFinite] (no : ¬OpenRims K) :
    Meeting K := by
  by_cases free : NoTriangle K
  · obtain ⟨v,a,b,h,u,w,e,x⟩ := OpenRims.obstruction no free
    exact ⟨v,a,b,h,u,w,e,.inr x⟩
  apply Classical.byContradiction
  intro skip
  apply free
  intro v d a b t s p
  exact Classical.byContradiction fun ne => skip ⟨v,a,b,d,t,s,ne,.inl p⟩

def MeetingRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (data : Data K) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected K → 20 ≤ Fintype.card W → Geometry K →
    (∀ i j, K.Adj i j → ∃ f, FourColor.Augment.Local.Single K i j f) →
    ClusterCover (dual data sphere) → Meeting (dual data sphere) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem meeting_iff : ResidualGain ↔ MeetingRemaining := by
  rw [covered_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover _ r U state
    exact solve K data sphere internal count geom all cover r U state
  intro rest W _ _ K _ data sphere internal count geom all cover r U state
  by_contra no
  have locked : ¬OpenRims (dual data sphere) :=
    fun h => no (middle_gain data sphere geom internal count all state.narrow h)
  exact no (rest K data sphere internal count geom all cover (meeting_of_closed locked) r U state)

theorem onePair_of_meeting (h : MeetingRemaining) : OnePair :=
  onePair_of_residual (meeting_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
