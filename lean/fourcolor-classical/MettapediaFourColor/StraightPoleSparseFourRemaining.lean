import MettapediaFourColor.StraightPoleChoicesGain

/-!
# Four separated large vertices in the remaining problem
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

open Surround Port.Wheel

def SparseFourRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (data : Data K) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    ∀ (conn : CubicDualInternallySixConnected K), 20 ≤ Fintype.card W → ∀ (geom : Geometry K),
    (∀ i j, K.Adj i j → ∃ f, FourColor.Augment.Local.Single K i j f) →
    ClusterCover (dual data sphere) → Meeting (dual data sphere) →
    (NoTriangle (dual data sphere) → 12 ≤ crossLoad (dual data sphere)) →
    (NoTriangle (dual data sphere) → 48 ≤ quarters (dual data sphere)) →
    (NoTriangle (dual data sphere) → 72 ≤ debtSix (dual data sphere)) →
    SlotCondition (dual data sphere) →
    (NoTriangle (dual data sphere) → 72 ≤ Surround.deficit (dual data sphere)) →
    (Directions (dual data sphere)).card + 40 ≤ 20 * (LargeFaces (dual data sphere)).card →
    9 ≤ (LargeFaces (dual data sphere)).card →
    120 ≤ rimCapacity (dual data sphere) →
    ¬ HasWindow (Port.Height.Flood.turn data sphere (unique_edges data sphere geom conn.1)) →
    (∃ t ⊆ sparseLarge (dual data sphere), Separate (dual data sphere) t ∧ 4 ≤ t.card) →
    16 ≤ sevenCount (dual data sphere) + (exposedFives (dual data sphere)).card →
    ApartBare (dual data sphere) →
    30 + tallExtras (dual data sphere) ≤
      sevenCount (dual data sphere) + 2 * (exposedFives (dual data sphere)).card →
    NoStair (Port.Height.Flood.turn data sphere (unique_edges data sphere geom conn.1)) →
    36 + stairTax (dual data sphere) ≤ 3 * (exposedFives (dual data sphere)).card →
    120 ≤ fairBill (dual data sphere) (LargeFaces (dual data sphere)) →
    ¬ RichPair (dual data sphere) →
    ¬ SharedTip (dual data sphere) →
    ¬ SoleTurn (dual data sphere) →
    Pruned (dual data sphere) →
    ¬ StaggerContact (Port.Height.Flood.turn data sphere (unique_edges data sphere geom conn.1)) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem sparse_four_iff : ResidualGain ↔ SparseFourRemaining := by
  rw [spaced_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet
      a b c d e f n bill shut spare need apart cost step fee cap excluded tip turn keep hit r U q
    obtain ⟨t,sub,free,big⟩ := spare
    exact solve K data sphere internal count geom all cover meet
      a b c d e f n bill shut ⟨t,sub,free,by omega⟩ need apart cost step fee cap excluded tip turn
      keep hit r U q
  intro rest W _ _ K _ data sphere internal count geom all cover meet
    a b c d e f n bill shut _ need apart cost step fee cap excluded tip turn keep hit r U q
  by_cases small : ThreeIndependent (dual data sphere) (sparseLarge (dual data sphere))
  · exact three_choices_gain data sphere geom internal all q.narrow small
  unfold ThreeIndependent at small
  push Not at small
  obtain ⟨t,sub,free,big⟩ := small
  exact rest K data sphere internal count geom all cover meet
    a b c d e f n bill shut ⟨t,sub,free,by omega⟩ need apart cost step fee cap excluded tip turn
    keep hit r U q

theorem onePair_of_sparse_four (h : SparseFourRemaining) : OnePair :=
  onePair_of_residual (sparse_four_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
