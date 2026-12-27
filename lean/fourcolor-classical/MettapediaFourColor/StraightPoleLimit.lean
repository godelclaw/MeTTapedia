import MettapediaFourColor.StraightPoleTwelve
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Twelve units of curvature force four contributions or a fork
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

open Port.Wheel Surround Port.Dual.Moment.Chamber
variable {r : V → F2} {U : Finset V}
  (six : CubicDualInternallySixConnected G)
  (size : 20 ≤ Fintype.card V)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include g six size all

theorem pair_limits (pairs : PairedOnly H) (bad : ¬TaitColorable G) :
    12 + (∑ v ∈ LargeFaces H, ((H).degree v + 2) / 3) ≤ 6 * (LargeFaces H).card ∧
    4 ≤ ((LargeFaces H).filter fun v => Pays H v).card ∧
    ∀ v, 7 ≤ (H).degree v → Pays H v → (¬Surround.Fan H v ∧ ∃ w, Only H v w) := by
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  have cov := covered D sph g six (wheel_fields D sph g all) bad
  have s := sparse D sph g six size all bad
  have t := direction_balance D sph g six
  have l : (Fives H).card + (∑ v ∈ LargeFaces H, ((H).degree v + 2) / 3) ≤
      (Directions H).card := price_count ok cov s pairs
  refine ⟨by omega, pay_count ok cov s pairs t, ?_⟩
  intro v d a
  exact ⟨fun fan => pairs v d (fan_fork ok cov s d fan), pays_only ok cov pairs d a⟩

theorem gain_of_price (state : Narrow G r U) (pairs : PairedOnly H)
    (short : 6 * (LargeFaces H).card < 12 + (∑ v ∈ LargeFaces H, ((H).degree v + 2) / 3) ∨
      ((LargeFaces H).filter fun v => Pays H v).card < 4) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  obtain ⟨a,b,_⟩ := pair_limits D sph g six size all pairs no
  exact short.elim (Nat.not_lt.mpr a) (Nat.not_lt.mpr b)

/-- A failure of improvement supplies a fork or at least four contributing rims. -/
theorem fork_or_four (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (no : ¬∃ q, Better G r q) :
    (∃ v, 7 ≤ (H).degree v ∧ Surround.Fork H v) ∨
    ∃ A : Finset (Face D), 4 ≤ A.card ∧ ∀ v ∈ A, 7 ≤ (H).degree v ∧ Pays H v ∧
      ¬Surround.Fan H v ∧ ∃ w, Only H v w := by
  apply or_iff_not_imp_left.mpr
  intro nf
  have pairs : PairedOnly H := fun v d h => nf ⟨v,d,h⟩
  obtain ⟨_,four,each⟩ := pair_limits D sph g six size all pairs
    (fun c => no (gain_of_tait g initial.narrow c))
  refine ⟨_,four,?_⟩
  intro v h
  obtain ⟨a,b⟩ := Finset.mem_filter.mp h
  have d : 7 ≤ (H).degree v := (Finset.mem_filter.mp a).2
  exact ⟨d,b,each v d b⟩

end
end Sphere
end FourColor.Augment.Local.Straight
