import MettapediaFourColor.StraightPoleShortArc
import MettapediaFourColor.StraightPoleLossRim
import MettapediaFourColor.StraightPoleFlankedTait
import MettapediaFourColor.StraightPoleThreeTait
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Exposed flanks force a degree sum test with no separation hypothesis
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
variable (six : CubicDualInternallySixConnected G)
include g six

theorem protected_rims (fields : ArcFields H) (fail : ¬TaitColorable G) : Protected H := by
  intro v p y q high vp vy vq yp yq ne dp dy dq
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  by_contra no
  have low (r) (e : (H).Adj y r) (vr : v ≠ r) : (H).degree r ≤ 6 :=
    le_of_not_gt fun h => no ⟨v,r,vr,vy.symm,high,e,h⟩
  by_cases eq : (H).degree y = 6
  · exact fail (flanked_tait D sph g six fields vp vy vq yp yq ne dp eq dq low)
  have five : (H).degree y = 5 := by
    have bound : 5 ≤ (H).degree y := ok.minimum_degree y
    omega
  obtain ⟨field,start⟩ := fields vy.symm
  obtain ⟨z,_,proper⟩ := short_arc_route ok (arc_disks D sph shared g ok)
    vp vy vq yp yq ne dp five dq low start
  exact fail (Chamber.colour (D := D) (q := z) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem mass_needed (fields : WheelFields H) (arcs : ArcFields H) (fail : ¬TaitColorable G) :
    (Directions H).card + 40 ≤ 20 * (LargeFaces H).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have guard := protected_rims D sph g six arcs fail
  have total := cost_needed D sph g six fields fail
  have bill := Finset.sum_le_sum (s := LargeFaces H) fun x m =>
    loss_rim ok guard (Finset.mem_filter.mp m).2
  have places : (Directions H).card = ∑ p ∈ LargeFaces H, (H).degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree _ p
  change (∑ p ∈ LargeFaces H, 3 * (H).degree p) ≤ ∑ v ∈ LargeFaces H, losses H v at bill
  rw [← Finset.mul_sum,← places] at bill
  omega

theorem mass_colour (clear : ¬CrowdedHigh H)
    (small : 20 * (LargeFaces H).card < (Directions H).card + 40) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  have arcs : ArcFields H := fun _ _ e => arc_field ok st clear e
  by_contra no
  exact small.not_ge (mass_needed D sph g six (fields_from_geometry D sph g six (.inl clear))
    arcs no)

end
end Sphere
end FourColor.Augment.Local.Straight
