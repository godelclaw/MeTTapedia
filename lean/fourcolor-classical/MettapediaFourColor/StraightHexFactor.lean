import MettapediaFourColor.HexTurnArray
import MettapediaFourColor.StraightTrailGain
import MettapediaFourColor.StraightHexSwitch

/-!
# Every supplied pair has a second, with independent palette tests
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

open HexTurn

variable {I : Type} {t : I → Fin 8 → Face D}
  {l : Face D → F2} {s : V → F2} {U : Finset V} (state : Narrow G s U)

theorem induced_plane (h : ArrayOfPairs B t) (i : I) :
    Divides (removeSites H (core (t i))) (HexTurn.rim (firstRow (t i)) (secondRow (t i))) := by
  rw [read_rim,read_inside]
  exact (plate_plane D sph g six (h.chart i) room
    Vertex.Exchange.Star.Double.joined).divides

theorem induced_factor [Finite I] (h : ArrayOfPairs B t) (val : Bands t l) :
    Reserved H (removed t) l ↔
      LeftPlan H (removed t) l (firstRow ∘ t) (fun _ => .twins) ∧
      RightPlan H (removed t) l (secondRow ∘ t) (fun _ => .twins) := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  exact (h.openings geo).factor (h.alt geo val) (induced_plane D sph g six h)

theorem induced_tait [Finite I] (h : ArrayOfPairs B t) (val : Bands t l)
    (a : LeftPlan H (removed t) l (firstRow ∘ t) (fun _ => .twins))
    (b : RightPlan H (removed t) l (secondRow ∘ t) (fun _ => .twins)) :
    TaitColorable G := by
  obtain ⟨p,hp,_⟩ := (induced_factor D sph g six h val).mpr ⟨a,b⟩
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact inc.colour sph g (q := p) (fun _ _ h => hp _ h)

include state in
theorem induced_gain [Finite I] (h : ArrayOfPairs B t) (val : Bands t l)
    (a : LeftPlan H (removed t) l (firstRow ∘ t) (fun _ => .twins))
    (b : RightPlan H (removed t) l (secondRow ∘ t) (fun _ => .twins)) :
    ∃ r, Better G s r :=
  gain_of_tait g state (induced_tait D sph g six h val a b)

theorem any_pair_has_partner (contacts : Toll.Contacts H) {x y : Face D}
    (dx : (H).degree x = 5) (dy : (H).degree y = 5) (e : (H).Adj x y) :
    ∃ d : Fin 2 → Fin 8 → Face D, ArrayOfPairs B d ∧ d 0 0 = x ∧ d 0 1 = y :=
  supplied (geometry D sph (unique_edges D sph g six.1) g six) contacts dx dy e

include state in
/-- This conclusion is forced in the remaining problem at every pair.
There is no uniform bound on the number of unmarked sites. -/
theorem partner_or_gain (contacts : Toll.Contacts H) {x y : Face D}
    (dx : (H).degree x = 5) (dy : (H).degree y = 5) (e : (H).Adj x y) :
    (∃ r, Better G s r) ∨ ∃ d : Fin 2 → Fin 8 → Face D,
      ArrayOfPairs B d ∧ d 0 0 = x ∧ d 0 1 = y ∧
      ∀ l, Bands d l →
        (¬ LeftPlan H (removed d) l (firstRow ∘ d) (fun _ => .twins)) ∨
        (¬ RightPlan H (removed d) l (secondRow ∘ d) (fun _ => .twins)) := by
  classical
  by_cases ok : ∃ r, Better G s r
  · exact .inl ok
  obtain ⟨d,h,p,q⟩ := any_pair_has_partner D sph g six contacts dx dy e
  refine .inr ⟨d,h,p,q,?_⟩
  intro l t
  exact or_iff_not_imp_left.mpr fun a b => ok (induced_gain D sph g six state h t (not_not.mp a) b)

end
end Sphere
end FourColor.Augment.Local.Straight
