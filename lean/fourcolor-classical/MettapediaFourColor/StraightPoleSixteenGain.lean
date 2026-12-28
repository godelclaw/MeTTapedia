import MettapediaFourColor.StraightPolePackingGain
import MettapediaFourColor.StraightPolePressure
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The sixteen-site requirement in the spherical dual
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

theorem sixteen_needed (fields : LowWheels H) (fail : ¬TaitColorable G) :
    16 ≤ sevenCount H + (exposedFives H).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply sixteen ok (low_covered D sph g six fields fail) (direction_balance D sph g six)
  intro a d lone p e f
  exact fail (lone_fits D sph shared g ok fields lone (single_seven d lone e f))

theorem sixteen_of_erase (erase : EraseLow H)
    (few : sevenCount H + (exposedFives H).card < 16) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let st := actual D sph shared g (geometry D sph shared g six)
  by_contra no
  exact few.not_ge (sixteen_needed D sph g six (low_wheels st erase) no)

variable (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include all

theorem sixteen_gain (state : Narrow G r U)
    (few : sevenCount H + (exposedFives H).card < 16) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  exact few.not_ge (sixteen_needed D sph g six
    (low_of_wheels (wheel_fields D sph g all)) no)

theorem sparse_sevens_gain (state : Narrow G r U)
    (few : sevenCount H < 16)
    (lone : ∀ a, 7 ≤ (H).degree a → (H).degree a = 7 ∧ ¬Touch H a) :
    ∃ q, Better G r q := by
  have empty : exposedFives H = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p m
    obtain ⟨_,a,_,h,w⟩ := Finset.mem_filter.mp m
    obtain ⟨d,t⟩ := lone a h
    exact (by omega : ¬8 ≤ (H).degree a) (w.resolve_right t)
  exact sixteen_gain D sph g six all state (by simpa only [empty,Finset.card_empty,Nat.add_zero])

end
end Sphere
end FourColor.Augment.Local.Straight
