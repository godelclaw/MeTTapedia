import MettapediaFourColor.LocalPortPulseOrbit
import MettapediaFourColor.StraightTallyGain
import MettapediaFourColor.StraightPolePersistField

/-!
# A period test at every degree-five face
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


open Vertex.Binary.Restore Vertex.Tally.Pulse

variable {v : Fin 5 → Face D}
include state

theorem pulse_gain (five : (H).degree x = 5) (k : Vertex.Tally.Ring H x v)
    (ok : Vertex.Proper (holeAt H x) p) {q : Face D → Ink} {n : ℕ}
    (walk : Vertex.Tally.Pulse.Walk H x (arrows H x) v p n q) (back : Alike x p q)
    (off : ¬ 20 ∣ n) : ∃ t, Better G s t := by
  obtain ⟨_,_,u⟩ := early (geometry D sph (unique_edges D sph g six.1) g six)
    (Port.Height.Flood.connected D sph) (dual_size D sph g six) five k ok walk back off
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g u)

/-- In the absence of gain, every pentagon has an opening. From
every opening, a sequence through all twenty residues exists.
Every return up to colour names takes a multiple of twenty turns. -/
theorem pulse_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ t, Better G s t) ∨ ∀ x : Face D, (H).degree x = 5 →
      (∃ p, Vertex.Proper (holeAt H x) p) ∧
      ∃ v, Vertex.Tally.Ring H x v ∧
        ∀ p, Vertex.Proper (holeAt H x) p → Motion H x v p ∧
          ∀ n q, Vertex.Tally.Pulse.Walk H x (arrows H x) v p n q → Alike x p q → 20 ∣ n := by
  refine or_iff_not_imp_left.mpr fun no x five => ?_
  obtain ⟨p,hp,_⟩ := (field_or_gain D sph g state five all).resolve_left no
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨v,hv⟩ := Vertex.Tally.rim geo five
  refine ⟨⟨p,fun _ _ h => hp ⟨h.2.2,h.1,h.2.1⟩⟩,v,hv,fun q hq => ?_⟩
  apply (escape geo (Port.Height.Flood.connected D sph)
    (dual_size D sph g six) five hv hq).resolve_left
  rintro ⟨_,_,u⟩
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact no (gain_of_tait g state (inc.colour sph g u))


end
end Sphere
end FourColor.Augment.Local.Straight
