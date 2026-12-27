import MettapediaFourColor.StraightPoleBudget
import MettapediaFourColor.StraightPolePairs
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Colouring from the branching budget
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
include g six

theorem budget_tait (fields : WheelFields H)
    (thin : ¬TaitColorable G → Surround.Sparse H)
    (short : NoShort H) (room : budget H < 12) : TaitColorable G := by
  by_contra no
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  have cov := covered D sph g six fields no
  exact no (seven_colour D sph g six fields
    (budget_rule ok cov (thin no) short room (direction_balance D sph g six)))

theorem forest_colour (tree : Surround.Acyclic H) (room : budget H < 12) :
    TaitColorable G :=
  budget_tait D sph g six (fields_from_geometry D sph g six (.inl tree.clear))
    (uncrowded_sparse D sph g six tree.clear) tree.short room

theorem three_branches_colour (few : (branches H).card ≤ 3) (free : NoTriangle H) :
    TaitColorable G :=
  forest_colour D sph g six (small_forest few free) (low_budget few)

include size all

theorem budget_gain (state : Narrow G r U) (short : NoShort H) (room : budget H < 12) :
    ∃ q, Better G r q :=
  gain_of_tait g state (budget_tait D sph g six (wheel_fields D sph g all)
    (sparse D sph g six size all) short room)

/-- A failure needs a cycle on at most five large faces, or twelve
units from branching faces of length seven through fifteen. -/
theorem budget_forced (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (no : ¬∃ q, Better G r q) :
      (∃ X : Finset (Face D), X.card ≤ 5 ∧ ClosedSet H X) ∨ 12 ≤ budget H := by
  apply or_iff_not_imp_right.mpr
  intro small
  by_contra absent
  exact no (budget_gain D sph g six size all initial.narrow
    (fun X h t => absent ⟨X,h,t⟩) (Nat.lt_of_not_ge small))

end
end Sphere
end FourColor.Augment.Local.Straight
