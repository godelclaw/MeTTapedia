import MettapediaFourColor.LocalPortBinaryCopies
import MettapediaFourColor.StraightTrailGain

/-!
# Counting actual edge assignments at any adjacent pair of pentagons
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Vertex.Exchange Vertex.Exchange.Star.Double
open GoertzelV24TwoDefectParity

open Port.Vertex.Cube

variable {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {x y : Face D} {z : Fin 8 → Face D} {p : Face D → Ink}

open Vertex.Binary

/-- All edge assignments in a single reachable class of the opened map.
The branch on the left retains a route and restores both centres. -/
theorem binary_pair (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p) :
    (∃ q, Vertex.Route (disk.chartGraph H z) p q ∧ Vertex.Proper H q) ∨
    (216 ≤ (sheets (disk.chartGraph H z) p).card ∧
      ∃ q r, Vertex.Route (disk.chartGraph H z) p q ∧ Vertex.Route (disk.chartGraph H z) p r ∧
        q ∘ z ∘ disk.rim = pair west hinge ∧ r ∘ z ∘ disk.rim = pair west hinge ∧
          Different (disk.chartGraph H z) q r) := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  by_cases win : ∃ q, Vertex.Route (disk.chartGraph H z) p q ∧
      Chamber.Fill (q ∘ z ∘ disk.rim)
  · obtain ⟨q,r,k⟩ := win
    obtain ⟨v,c,e⟩ := h.restore geo room (Vertex.route_proper ok r) (possible k)
    exact .inl ⟨v,r.trans (fill_erased (G := H) (I := disk.support z) e),c⟩
  have t : Trapped (disk.chartGraph H z) (z ∘ disk.rim) p := fun q r k => win ⟨q,r,k⟩
  have d := plate_plane D sph g six h room Star.Double.joined
  have int := plate_integrates D sph (unique_edges D sph g six.1) g geo h room Star.Double.joined
  exact .inr ⟨t.many int.1 int.2 d ok,t.twice int.1 int.2 d ok⟩

include state in
theorem binary_gain (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p)
    (small : (sheets (disk.chartGraph H z) p).card < 216) : ∃ t, Better G s t := by
  rcases binary_pair D sph g six h ok with ⟨_,_,u⟩|larger
  · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
    exact gain_of_tait g state (inc.colour sph g u)
  exact (not_le_of_gt small larger.1).elim

/-- Every contact has an ordered opening. Small classes are repairable
from every start in that class. In the other branch we retain the
two different assignments on one fixed rim. -/
theorem binary_supply (e : (H).Adj x y) (l : (H).degree x = 5) (r : (H).degree y = 5) :
    ∃ z, disk.Chart B z ∧ z (0 : Fin 8) = x ∧ z (1 : Fin 8) = y ∧
      Function.Injective z ∧
      ∀ p, Vertex.Proper (disk.chartGraph H z) p →
      (∃ q, Vertex.Route (disk.chartGraph H z) p q ∧ Vertex.Proper H q) ∨
      (216 ≤ (sheets (disk.chartGraph H z) p).card ∧
        ∃ q r, Vertex.Route (disk.chartGraph H z) p q ∧ Vertex.Route (disk.chartGraph H z) p r ∧
          q ∘ z ∘ disk.rim = pair west hinge ∧ r ∘ z ∘ disk.rim = pair west hinge ∧
            Different (disk.chartGraph H z) q r) := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨z,h,j,k⟩ := Star.Double.read geo e l r
  exact ⟨z,h,j,k,Star.Double.distinct geo h,fun _ => binary_pair D sph g six h⟩

/-- A bipartite union gives a three-phase route to any specified proper
destination. Both phases and the route are on the opened graph. -/
theorem shared_route (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p)
    {q : Face D → Ink} (finish : Vertex.Proper (disk.chartGraph H z) q)
    (fill : Chamber.Fill (q ∘ z ∘ disk.rim)) (joint : Shared (disk.chartGraph H z) p q) :
    Rounds (disk.chartGraph H z) 3 p q ∧
      ∃ r, Vertex.Route (disk.chartGraph H z) p r ∧ Vertex.Proper H r := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  have e := (three_iff ok finish).mpr joint
  obtain ⟨r,c,d⟩ := h.restore geo room finish (possible fill)
  exact ⟨e,r,(e.route ok).trans (fill_erased (G := H) (I := disk.support z) d),c⟩

end
end Sphere
end FourColor.Augment.Local.Straight
