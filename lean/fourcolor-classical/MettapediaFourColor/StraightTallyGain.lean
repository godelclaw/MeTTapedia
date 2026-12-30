import MettapediaFourColor.StraightRestoreGain
import MettapediaFourColor.LocalPortTallyEdge
import MettapediaFourColor.StraightPoleReturnGain

/-!
# Colouring by an inexact vacancy count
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

open Port.Vertex.Binary
open Vertex.Binary.Restore

theorem single_vacancy (five : (H).degree x = 5) {S : Finset (Face D → Ink)}
    (cl : Moment.Closed (holeAt H x) S) :
    (∃ q ∈ S, Vertex.Proper H q) ∨ ∃ l, Vertex.Tally.Law H B x l S := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  exact Vertex.Tally.five_cycle (geometry D sph (unique_edges D sph g six.1) g six)
    (Port.Height.Flood.connected D sph) (dual_size D sph g six) five cl
    (fun p hp ok => h ⟨p,hp,ok⟩)

theorem one_contact (a : Touch H x y) (start : Vertex.Proper (away2 H x y) p) :
    (∃ q, Vertex.Route (away2 H x y) p q ∧ Vertex.Proper H q) ∨
      216 ∣ (sheets (away2 H x y) p).card :=
  Vertex.Tally.contact (geometry D sph (unique_edges D sph g six.1) g six)
    (Port.Height.Flood.connected D sph) (dual_size D sph g six)
    (pair_separation D sph g six) a start

include state in
theorem one_gain (five : (H).degree x = 5) {S : Finset (Face D → Ink)}
    (cl : Moment.Closed (holeAt H x) S) (odd : ¬ 1920 ∣ S.card) :
    ∃ r, Better G s r := by
  rcases single_vacancy D sph g six five cl with ⟨_,_,u⟩ | ⟨_,l⟩
  · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
    exact gain_of_tait g state (inc.colour sph g u)
  exact (odd (Vertex.Tally.multiple l)).elim

include state in
theorem tally_gain (a : Touch H x y) (start : Vertex.Proper (away2 H x y) p)
    (odd : ¬ 216 ∣ (sheets (away2 H x y) p).card) :
    ∃ r, Better G s r := by
  obtain ⟨_,_,u⟩ := (one_contact D sph g six a start).resolve_right odd
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g u)

include state in
/-- Each of five disjoint contacts must meet both multiplicity tests
for every start. The moving vacancy has the same scale along a whole
connected group, even after changing openings. -/
theorem tally_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (diamond : Toll.NoDiamond B) :
    (∃ r, Better G s r) ∨
    ∃ w : Fin 5 × Bool ↪ Face D, ∀ i,
      let a := w (i,false)
      let b := w (i,true)
      Touch H a b ∧ (∃ p, Defect H a b p) ∧
      ∀ p, Vertex.Proper (away2 H a b) p →
        216 ∣ (sheets (away2 H a b) p).card ∧
        ∃ S : Finset (Face D → Ink), (∀ q, q ∈ S ↔ Journey H p q) ∧
          Restore.Sealed H S ∧ ∃ n : ℤ, 0 < n ∧ census H S a (96 * n) := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  obtain ⟨w,d⟩ := (journey_supply D sph g six state all diamond).resolve_left no
  refine ⟨w,fun i => ?_⟩
  obtain ⟨a,u,r⟩ := d i
  refine ⟨a,u,fun p start => ⟨?_,?_⟩⟩
  · exact of_not_not fun h => no (tally_gain D sph g six state a start h)
  obtain ⟨S,exactS,h,k,pk,num⟩ := r p start
  have v := Vertex.Tally.sealed (geometry D sph (unique_edges D sph g six.1) g six)
    (Port.Height.Flood.connected D sph) (dual_size D sph g six) a h num
  obtain ⟨j,rfl⟩ := v
  exact ⟨S,exactS,h,j,by omega,num⟩

end
end Sphere
end FourColor.Augment.Local.Straight
