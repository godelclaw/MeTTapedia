import MettapediaFourColor.LocalPortRibbonProfiles
import MettapediaFourColor.StraightBinaryGain
import MettapediaFourColor.StraightStarSupply
import MettapediaFourColor.StraightRibbonSignal

/-!
# Two adjacent pentagons detect a shared nonzero boundary sum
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


open Vertex.Binary Port.Vertex.Tally.Ribbon.Joint
open Port.Vertex.Tally.Triad.Gram Port.Vertex.Tally.Ribbon

local notation "E" => (disk.chartGraph H z)
local notation "R" => (z ∘ disk.rim)

/-- An actual route to a restored colouring, or both specified views
with separated boundary tests for every choice in the class. -/
theorem six_views (h : disk.Chart B z) (ok : Vertex.Proper E p) :
    (∃ q, Vertex.Route E p q ∧ Vertex.Proper H q) ∨ Joint.PairTest E R p := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  by_cases win : ∃ q, Vertex.Route E p q ∧ Chamber.Fill (q ∘ R)
  · obtain ⟨q,r,k⟩ := win
    obtain ⟨v,c,e⟩ := h.restore geo room (Vertex.route_proper ok r) (possible k)
    exact .inl ⟨v,r.trans (fill_erased (G := H) (I := disk.support z) e),c⟩
  have t : Vertex.Binary.Trapped E R p := fun q r k => win ⟨q,r,k⟩
  exact .inr (Joint.test (plate_plane D sph g six h room Star.Double.joined) ok t)

include state

/-- Two explicit starting fields need not be connected to one
another. Choose one successful alternative and restore both centres. -/
theorem six_gain {A I J : Type} [AddCommGroup A] [Fintype I] [Fintype J]
    {q : Face D → Ink} (h : disk.Chart B z)
    (a : Vertex.Proper E p) (b : Vertex.Proper E q)
    (u : p ∘ R = Joint.face true) (v : q ∘ R = Joint.face false)
    (f : I → Spot E) (w : I → A) (f' : J → Spot E) (w' : J → A)
    (ph : Allows E R p f) (qh : Allows E R q f')
    (same : Match R (deposit f w) (deposit f' w')) : ∃ t, Better G s t := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  have d := plate_plane D sph g six h room Star.Double.joined
  obtain ⟨l,r,c,k,j,y⟩ := attack d.divides d.rim a b u v f w f' w' ph qh same
  have ok : Vertex.Proper E l := k.elim (fun m => m.2.1) (fun m => m.2.1)
  obtain ⟨_,out,_⟩ := h.restore geo room (Vertex.route_proper ok (.single j)) (possible y)
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g out)

/-- The input field and both boundary orders are supplied at
every adjacent pair of pentagons under failure of strict gain. -/
theorem six_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ t, Better G s t) ∨ ∀ (x y : Face D), (H).Adj x y → (H).degree x = 5 →
      (H).degree y = 5 → ∃ z, Screen B x y z ∧ ∀ p,
        Vertex.Proper (disk.chartGraph H z) p →
        Joint.PairTest (disk.chartGraph H z) (z ∘ disk.rim) p := by
  refine or_iff_not_imp_left.mpr fun no x y e l r => ?_
  obtain ⟨z,h⟩ := detour_supply D sph g six all state no e l r
  refine ⟨z,h,fun p good => ?_⟩
  rcases six_views D sph g six h.chart good with ⟨_,_,u⟩|t
  · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
    exact (no (gain_of_tait g state (inc.colour sph g u))).elim
  exact t

end
end Sphere
end FourColor.Augment.Local.Straight
