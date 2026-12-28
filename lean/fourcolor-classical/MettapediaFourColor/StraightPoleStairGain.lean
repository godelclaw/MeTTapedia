import MettapediaFourColor.StraightPoleTwelveExposed
import MettapediaFourColor.StraightPoleThirtyGain

/-!
# The residual problem requires direct exposure to a tall vertex or a cluster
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
variable {r : V → F2} {U : Finset V} (six : CubicDualInternallySixConnected G)
include g six

theorem stair_needed (erase : EraseLow H) (fail : ¬TaitColorable G) :
    NoStair (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) ∧
    36 + stairTax H ≤ 3 * (exposedFives H).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have fields := low_wheels (actual D sph shared g ok) erase
  have cov := low_covered D sph g six fields fail
  have alone : ApartBare H := fun _ _ => no_partner D sph g six fields fail
  have shut : NoStair (Port.Height.Flood.turn D sph shared) :=
    fun _ _ _ a b l s => fail (stair_colour D sph shared g ok cov alone erase a b l s)
  refine ⟨shut,twelve_exposed ok cov alone shut (direction_balance D sph g six) ?_⟩
  intro a d lone p e f
  exact fail (lone_fits D sph shared g ok fields lone (single_seven d lone e f))

theorem stair_of_erase (erase : EraseLow H)
    (few : 3 * (exposedFives H).card < 36 + stairTax H) : TaitColorable G := by
  by_contra no
  exact few.not_ge (stair_needed D sph g six erase no).2

theorem stair_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (few : 3 * (exposedFives H).card < 36 + stairTax H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (stair_of_erase D sph g six (erase_single D sph g all) few)

omit g six in
theorem no_exposure (small : LowSeven H) : (exposedFives H).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x m
  obtain ⟨_,a,_,d,h⟩ := Finset.mem_filter.mp m
  obtain ⟨eq,n⟩ := small _ d
  exact (h.resolve_right n).not_gt (by omega)

theorem isolated_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (small : LowSeven H) : ∃ q, Better G r q :=
  stair_gain D sph g six all state (by rw [no_exposure D sph small]; omega)

end
end Sphere
end FourColor.Augment.Local.Straight
