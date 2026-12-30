import MettapediaFourColor.StraightDuplexGain
import MettapediaFourColor.LocalPortBlinkOuter
import MettapediaFourColor.LocalPortAxesDisk

/-!
# A reversible schedule at a touching pair and its strict signed gain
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
open Port.Vertex.Tally.Blink

variable {h : Face D} {b6 : Fin 6 → Face D}

theorem blink_rows (a : Touch H x y) :
    (∃ z, Disk H x z) ∧ (∃ w, Disk H y w) :=
  supplied (geometry D sph (unique_edges D sph g six.1) g six)
    (fun {_ _} row => at_hub D sph (unique_edges D sph g six.1) g row (by decide)) a

theorem blink_repair (row : RimAt B h b6) (a : (H).degree (b6 0) = 5)
    (b : (H).degree (b6 1) = 5) (d : Defect H (b6 0) (b6 1) p)
    (e : p (b6 3) ≠ p (b6 0)) (f : p (b6 4) ≠ p (b6 0)) :
    ∃ q, Vertex.Route (away2 H (b6 0) (b6 1)) p q ∧ Vertex.Proper H q :=
  six_escape (geometry D sph (unique_edges D sph g six.1) g six)
    (fun {_ _} r => at_hub D sph (unique_edges D sph g six.1) g r (by decide)) row a b d e f

include state in
theorem blink_gain (row : RimAt B h b6) (a : (H).degree (b6 0) = 5)
    (b : (H).degree (b6 1) = 5) (d : Defect H (b6 0) (b6 1) p)
    (e : p (b6 3) ≠ p (b6 0)) (f : p (b6 4) ≠ p (b6 0)) :
    ∃ r, Better G s r := by
  obtain ⟨_,_,u⟩ := blink_repair D sph g six row a b d e f
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g u)

theorem pin_or_escape (a : Touch H x y) (d : Defect H x y p) :
    (∃ q, Vertex.Route (away2 H x y) p q ∧ Vertex.Proper H q) ∨ Pins H x y p := by
  obtain ⟨⟨_,l⟩,_,r⟩ := blink_rows D sph g six a
  exact Port.Vertex.Tally.Blink.locked a.1 l r d

include state in
theorem pin_gain (a : Touch H x y) (d : Defect H x y p) (e : ¬ Pins H x y p) :
    ∃ r, Better G s r := by
  obtain ⟨_,_,u⟩ := (pin_or_escape D sph g six a d).resolve_right e
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g u)

include state in
/-- Each lock acts simultaneously on the set of fields of its own opening.
The starting field of one opening need not fit any of the other four. -/
theorem blink_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (diamond : Toll.NoDiamond B) :
    (∃ r, Better G s r) ∨
    ∃ w : Fin 5 × Bool ↪ Face D, ∀ i,
      let a := w (i,false)
      let b := w (i,true)
      Touch H a b ∧ (∃ p, Defect H a b p) ∧ (∀ p, Defect H a b p → Pins H a b p) ∧
      ∀ p, Vertex.Proper (away2 H a b) p →
        (∃ n : ℕ, 2 ≤ n ∧ (sheets (away2 H a b) p).card = 216 * n) ∧
        DualTurn H a b (Vertex.Binary.reach (away2 H a b) p) := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  obtain ⟨w,d⟩ := (duplex_supply D sph g six state all diamond).resolve_left no
  refine ⟨w,fun i => ?_⟩
  obtain ⟨a,u,r⟩ := d i
  obtain ⟨⟨_,l⟩,_,k⟩ := blink_rows D sph g six a
  have pin (p) (m : Defect H (w (i,false)) (w (i,true)) p) :
      Pins H (w (i,false)) (w (i,true)) p :=
    Classical.byContradiction (fun f => no (pin_gain D sph g six state a m f))
  refine ⟨a,u,pin,fun p start => ⟨(r p start).1,?_⟩⟩
  refine Port.Vertex.Tally.Blink.dual a.1 l k
    ⟨fun _ h => Vertex.route_proper start (Vertex.Binary.member.mp h),
      fun _ h _ s => Vertex.Binary.member.mpr ((Vertex.Binary.member.mp h).tail s)⟩ ?_
  intro q _ ok
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact no (gain_of_tait g state (inc.colour sph g ok))

end
end Sphere
end FourColor.Augment.Local.Straight
