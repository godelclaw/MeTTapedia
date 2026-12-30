import MettapediaFourColor.StraightTallyGain
import MettapediaFourColor.LocalPortDuplexBound

/-!
# The rectangle obstruction for five disjoint contacts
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

theorem duplex (a : Touch H x y) (start : Vertex.Proper (away2 H x y) p) :
    (∃ q, Vertex.Route (away2 H x y) p q ∧ Vertex.Proper H q) ∨
      ∃ n : ℕ, 2 ≤ n ∧ (sheets (away2 H x y) p).card = 216 * n :=
  Vertex.Tally.Duplex.escape (geometry D sph (unique_edges D sph g six.1) g six)
    (Port.Height.Flood.connected D sph) (dual_size D sph g six)
    (pair_separation D sph g six) a start

include state in
theorem duplex_gain (a : Touch H x y) (start : Vertex.Proper (away2 H x y) p)
    (small : (sheets (away2 H x y) p).card < 432) :
    ∃ r, Better G s r := by
  rcases duplex D sph g six a start with ⟨_,_,u⟩ | ⟨_,_,_⟩
  · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
    exact gain_of_tait g state (inc.colour sph g u)
  omega

include state in
/-- Each starting field must support at least 432 distinct physical
edge assignments. A moving vacancy obeys the corresponding bound
throughout the entire connected group of degree-five vertices. -/
theorem duplex_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (diamond : Toll.NoDiamond B) :
    (∃ r, Better G s r) ∨
    ∃ w : Fin 5 × Bool ↪ Face D, ∀ i,
      let a := w (i,false)
      let b := w (i,true)
      Touch H a b ∧ (∃ p, Defect H a b p) ∧
      ∀ p, Vertex.Proper (away2 H a b) p →
        (∃ n : ℕ, 2 ≤ n ∧ (sheets (away2 H a b) p).card = 216 * n) ∧
        ∃ S : Finset (Face D → Ink), (∀ q, q ∈ S ↔ Journey H p q) ∧
          Restore.Sealed H S ∧ ∃ n : ℤ, 2 ≤ n ∧ census H S a (96 * n) := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  obtain ⟨w,d⟩ := (tally_supply D sph g six state all diamond).resolve_left no
  refine ⟨w,fun i => ?_⟩
  obtain ⟨a,u,r⟩ := d i
  refine ⟨a,u,fun p start => ⟨?_,?_⟩⟩
  · rcases duplex D sph g six a start with ⟨_,_,h⟩|h
    · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
      exact (no (gain_of_tait g state (inc.colour sph g h))).elim
    exact h
  obtain ⟨S,exactS,h,k,pk,num⟩ := (r p start).2
  have v := Vertex.Tally.Duplex.moving (geometry D sph (unique_edges D sph g six.1) g six)
    (Port.Height.Flood.connected D sph) (dual_size D sph g six)
    (pair_separation D sph g six) a h pk num
  exact ⟨S,exactS,h,k,v,num⟩

end
end Sphere
end FourColor.Augment.Local.Straight
