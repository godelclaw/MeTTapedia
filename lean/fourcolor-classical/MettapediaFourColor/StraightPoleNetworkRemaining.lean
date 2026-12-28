import MettapediaFourColor.StraightPoleLeafRemaining
import MettapediaFourColor.StraightPoleTriangleGain

/-!
# Residual gain after the forced six-site interactions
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

abbrev SiteClaim :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {J : SimpleGraph U} [J.LocallyFinite],
    Data J → Prop

def SiteRemaining (claim : SiteClaim) : Prop :=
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
    (∃ t ⊆ sparseLarge (dual data sphere), Separate (dual data sphere) t ∧ 5 ≤ t.card) →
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
    Pruned (dual data sphere) → ClusterBound (dual data sphere) →
    EndCount.Required (dual data sphere) →
    ¬ Balance.MixedCover (dual data sphere) →
    ¬ OppositeWings (dual data sphere) → CrowdedApart (dual data sphere) →
    Allocated (dual data sphere) →
    EndCount.QuietWings (dual data sphere) → EndCount.WingBudget (dual data sphere) →
    ¬ StaggerContact (Port.Height.Flood.turn data sphere (unique_edges data sphere geom conn.1)) →
    10 ≤ (LargeFaces (dual data sphere)).card →
    (∃ z, JointAt (dual data sphere) z) →
    72 ≤ (∑ a ∈ LargeFaces (dual data sphere), Incidence.excess (dual data sphere) a) →
    12 ≤ Incidence.total (dual data sphere) →
    12 ≤ Incidence.toll (dual data sphere) →
    ¬ Incidence.funded (dual data sphere) →
    (Directions (dual data sphere)).card + 2 * Incidence.largeEnds (dual data sphere) + 36 ≤
      18 * (LargeFaces (dual data sphere)).card →
    ¬ Incidence.enough (dual data sphere) →
    4 ≤ (Incidence.candidates (dual data sphere)).card →
    ¬ Incidence.endBudget (dual data sphere) →
    ¬ Incidence.endTest (dual data sphere) →
    ¬ Incidence.pairBudget (dual data sphere) →
    4 ≤ (Incidence.exposedRims (dual data sphere)).card →
    ¬ LeafPay.shortage (dual data sphere) →
    claim (Port.Height.Flood.turn data sphere (unique_edges data sphere geom conn.1)) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem site_iff (claim : SiteClaim)
    (supply : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
      (g : Geometry G) (six : CubicDualInternallySixConnected G),
      EraseLow (dual D sph) → ¬TaitColorable G →
      claim (Port.Height.Flood.turn D sph (unique_edges D sph g six.1))) :
    ResidualGain ↔ SiteRemaining claim := by
  rw [leaf_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet
      a b c d e f n bill shut spare need apart cost step fee cap excluded tip turn
        keep few fees frac wings independent inj quiet budget hit ten joint excess total
        toll short edges paid sites ends test pair fewRims loss _
    exact solve K data sphere internal count geom all cover meet
      a b c d e f n bill shut spare need apart cost step fee cap excluded tip turn
        keep few fees frac wings independent inj quiet budget hit ten joint excess total
        toll short edges paid sites ends test pair fewRims loss
  intro rest W _ _ K _ data sphere internal count geom all cover meet
    a b c d e f n bill shut spare need apart cost step fee cap excluded tip turn
      keep few fees frac wings independent inj quiet budget hit ten joint excess total
        toll short edges paid sites ends test pair fewRims loss r U q
  by_cases good : TaitColorable K
  · exact gain_of_tait geom q.narrow good
  exact rest K data sphere internal count geom all cover meet
    a b c d e f n bill shut spare need apart cost step fee cap excluded tip turn
      keep few fees frac wings independent inj quiet budget hit ten joint excess total toll short
      edges paid sites ends test pair fewRims loss
      (supply data sphere geom internal (erase_single data sphere geom all) good) r U q

def NetworkRemaining : Prop := SiteRemaining (fun r => TriangleSupply r)

theorem network_iff : ResidualGain ↔ NetworkRemaining :=
  site_iff _ (fun d s g six => triangle_supply d s g six)

theorem onePair_of_network (h : NetworkRemaining) : OnePair :=
  onePair_of_residual (network_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
