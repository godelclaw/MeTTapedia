import MettapediaFourColor.StraightPoleSoleSupply
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleGuards

/-!
# A second pentagon at distance two yields a native gain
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

include g in
theorem small_tait_from
    (fields : ∀ ⦃x z⦄, (H).Adj x z → (H).degree x = 5 → (H).degree z ≤ 6 →
      ∃ p, Vertex.Proper (Wheel.puncture H x) p)
    (win : SmallMove geo) : TaitColorable G := by
  obtain ⟨d,hub,small,k,inst,L,ord,profile,i,five,via⟩ := win
  obtain ⟨p,hp⟩ := fields d.adj hub small
  have edge := L.seam_eq geo d hub profile ord i
  obtain ⟨q,hq,u,keep⟩ := L.short_colour geo d hub profile ord i (by rw [edge]; exact five)
    via (divides D sph uniq g geo L d hub profile ord) hp
  let f := fun v => PhysicalKempeBoundary.palette (u v)
  have proper : Vertex.Proper H f :=
    fun _ _ e eq => u.valid e (PhysicalKempeBoundary.palette.injective eq)
  exact Chamber.colour (D := D) (q := f) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

include g in
theorem small_move_tait (fields : LowWheels H) (win : SmallMove geo) : TaitColorable G :=
  small_tait_from D sph uniq g geo (fun _ _ e _ => fields e) win

variable (six : CubicDualInternallySixConnected G)
include g six

theorem sole_turn_tait (erase : EraseLow H) (tip : SoleTurn H) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  exact small_move_tait D sph shared g ok (low_wheels st erase) (sole_supplies ok tip)

variable {r : V → F2} {U : Finset V}
theorem sole_turn_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (tip : SoleTurn H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (sole_turn_tait D sph g six (erase_single D sph g all) tip)

end
end Sphere
end FourColor.Augment.Local.Straight
