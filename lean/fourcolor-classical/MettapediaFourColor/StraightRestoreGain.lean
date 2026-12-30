import MettapediaFourColor.LocalPortBinaryRecount
import MettapediaFourColor.StraightIsolatedGain
import MettapediaFourColor.StraightTrailGain

/-!
# Reversible transport on the supplied pentagons of a sphere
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
open Vertex.Binary.Restore

theorem pair_separation : Restore.Cuts B := by
  intro v chart
  exact (plate_plane D sph g six chart Star.Double.room Star.Double.joined).divides

theorem journey_pair (a : Touch H x y) (start : Vertex.Proper (away2 H x y) p) :
    (∃ q, Journey H p q ∧ Vertex.Proper H q) ∨
    ∃ S : Finset (Face D → Ink), (∀ q, q ∈ S ↔ Journey H p q) ∧
      Restore.Sealed H S ∧ ∃ k : ℤ, 0 < k ∧ census H S x k :=
  Restore.alternatives (geometry D sph (unique_edges D sph g six.1) g six)
    (pair_separation D sph g six) a start

include state in
theorem journey_gain (a : Touch H x y) (start : Vertex.Proper (away2 H x y) p)
    (impossible : ∀ S : Finset (Face D → Ink), (∀ q, q ∈ S ↔ Journey H p q) →
      Restore.Sealed H S → ∀ k : ℤ, 0 < k → ¬census H S x k) :
    ∃ r, Better G s r := by
  rcases journey_pair D sph g six a start with ⟨_,_,u⟩|⟨S,exactS,h,k,pk,num⟩
  · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
    exact gain_of_tait g state (inc.colour sph g u)
  exact (impossible S exactS h k pk num).elim

include state in
/-- Each of the disjoint contacts supplies a starting field.
The conclusions concern the class of each actual start, allowing
changes of vacancy at overlapping pairs and triangles. -/
theorem journey_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (diamond : Toll.NoDiamond B) :
    (∃ r, Better G s r) ∨
    ∃ w : Fin 5 × Bool ↪ Face D, ∀ i,
      let a := w (i,false)
      let b := w (i,true)
      Touch H a b ∧ (∃ p, Defect H a b p) ∧
      ∀ p, Vertex.Proper (away2 H a b) p →
        ∃ S : Finset (Face D → Ink), (∀ q, q ∈ S ↔ Journey H p q) ∧
          Restore.Sealed H S ∧ ∃ k : ℤ, 0 < k ∧ census H S a k := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  have fail : ¬TaitColorable G := fun h => no (gain_of_tait g state h)
  obtain ⟨w,alive,pairs⟩ :=
    (forced_contacts D sph g six (erase_single D sph g all) diamond fail).pairs
  refine ⟨w,fun i => ?_⟩
  have a : Touch H (w (i,false)) (w (i,true)) :=
    ⟨pairs i,(Finset.mem_filter.mp (alive _)).2,(Finset.mem_filter.mp (alive _)).2⟩
  refine ⟨a,open_edge D sph g (pairs i) all,?_⟩
  intro p hp
  rcases journey_pair D sph g six a hp with ⟨_,_,u⟩|h
  · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
    exact (fail (inc.colour sph g u)).elim
  exact h

end
end Sphere
end FourColor.Augment.Local.Straight
