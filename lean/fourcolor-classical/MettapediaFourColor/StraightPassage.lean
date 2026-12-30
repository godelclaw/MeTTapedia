import MettapediaFourColor.LocalPortRollingCrowns
import MettapediaFourColor.StraightRoomResidual
import MettapediaFourColor.StraightOppositeGain

/-!
# One exposed contact for all active regions of a spherical dual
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

open Port.Dual.Rolling

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)

local notation "aGeo" => (geometry D sph (unique_edges D sph g (And.left six)) g six)

open Passage

/-- Only geometric data enter this condition. The pivot for A must
serve all working regions and all choices of routes at once. -/
def Margin {W : Type} {K : SimpleGraph W} [K.LocallyFinite] (R : Data K) (enabled : Bool) :=
  ∀ A : Finset K.Dart, A.Nonempty → ∃ a ∈ A, ∀ S : W → Prop,
    Costly R S A enabled a ∧ Exposed R S A enabled a

theorem seven_disks : Passage.Disks B := by
  intro h z c
  exact at_hub D sph (unique_edges D sph g six.1) g c (by decide)

variable {useStrips : Bool}

theorem enclosed_repair {S : Face D → Prop} {A : Finset (dual D sph).Dart}
    (held : Enclosed B S A)
    {e : (dual D sph).Dart} {p : Face D → Ink} (source : e ∈ A) (start : Defect H e.fst e.snd p) :
    ∃ q, Vertex.Route (erase H S) p q ∧ Vertex.Proper H q :=
  held.repair (basic_atlas D sph _ g aGeo) (seven_disks D sph g six)
    (opposite_cuts D sph _ g) source start

include state all

theorem enclosed_gain {S : Face D → Prop} {A : Finset (dual D sph).Dart}
    (held : Enclosed B S A) (live : A.Nonempty) : ∃ q, Better G r q := by
  obtain ⟨e,mem⟩ := live
  obtain ⟨p,start⟩ := open_edge D sph g e.adj all
  obtain ⟨_,_,ok⟩ := enclosed_repair D sph g six held mem start
  exact from_colour D sph g state ok

theorem saving_gain {S : Face D → Prop} {A : Finset (dual D sph).Dart}
    (pass : useStrips = true → Current.Passed)
    (saved : Saving B S A useStrips) (live : A.Nonempty) : ∃ q, Better G r q := by
  obtain ⟨e,mem⟩ := live
  obtain ⟨p,start⟩ := open_edge D sph g e.adj all
  obtain ⟨_,_,ok⟩ := saved.repair (seven_disks D sph g six) (opposite_cuts D sph _ g)
    (fun h => ⟨pass h,ribbon_plane D sph g six⟩) (basic_atlas D sph _ g aGeo) mem start
  exact from_colour D sph g state ok

theorem passage_margin (pass : useStrips = true → Current.Passed)
    (fail : ¬∃ q, Better G r q) : Margin B useStrips := by
  let P := fun _ : Face D → Ink => True
  intro A live
  obtain ⟨a,ma,cap⟩ := A.exists_max_image (Triple.rate P) live
  obtain ⟨p,start⟩ := open_edge D sph g a.adj all
  have pos : 0 < Triple.rate P a := counted.mpr ⟨p,start,trivial⟩
  have gt : 0 < (Triple.rate P a : ℚ) := by exact_mod_cast pos
  refine ⟨a,ma,fun S => ?_⟩
  have blocked : Triple.Blocked B S P :=
    ⟨basic_atlas D sph _ g aGeo,.all _,fun _ _ ok => fail (from_colour D sph g state ok)⟩
  have limit : Costly B S A useStrips a := by
    intro i tree
    apply le_of_mul_le_mul_right _ gt
    rw [one_mul]
    exact tree.cost (seven_disks D sph g six) (opposite_cuts D sph _ g)
      (fun h => ⟨pass h,ribbon_plane D sph g six⟩) blocked cap
  exact ⟨limit,limit.exposed aGeo⟩

theorem plain_margin (fail : ¬∃ q, Better G r q) : Margin B false :=
  passage_margin D sph g six state all (by simp) fail

end
end Sphere
end FourColor.Augment.Local.Straight
