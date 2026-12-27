import MettapediaFourColor.StraightPoleEuler
import MettapediaFourColor.StraightSevenWheel
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A fork is necessary for residual failure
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

theorem seven_colour (fields : WheelFields H) (occ : ∃ v, Seven H v) :
    TaitColorable G := by
  obtain ⟨v,d,low,x,y,a,b,c,s,t⟩ := occ
  exact seven_tait D sph g six d a b c s t low fields

theorem paired_tait (fields : WheelFields H) (pairs : PairedOnly H)
    (thin : ¬TaitColorable G → Surround.Sparse H) : TaitColorable G := by
  by_contra no
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  have cov := covered D sph g six fields no
  exact no (seven_colour D sph g six fields
    (seven_supplied ok cov pairs (thin no) (direction_balance D sph g six)))

include size all

theorem paired_gain (state : Narrow G r U) (pairs : PairedOnly H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (paired_tait D sph g six (wheel_fields D sph g all) pairs
    (sparse D sph g six size all))

theorem fork_forced (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (no : ¬∃ q, Better G r q) : ∃ v, 7 ≤ (H).degree v ∧ Surround.Fork H v := by
  by_contra nf
  exact no (paired_gain D sph g six size all initial.narrow fun v d h => nf ⟨v,d,h⟩)

end
end Sphere
end FourColor.Augment.Local.Straight
