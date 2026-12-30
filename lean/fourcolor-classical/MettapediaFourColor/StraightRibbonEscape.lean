import MettapediaFourColor.LocalPortRibbonAll
import MettapediaFourColor.StraightTriadGain

/-!
# Locked pentagons force colour separation on every opening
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


open Vertex.Binary.Restore Vertex.Tally Vertex.Tally.Ribbon

variable {b : Fin 5 → Face D}
include state

/-- A path through arbitrarily many triangles forces a short Kempe repair. -/
theorem ribbon_gain (row : RimAt B x b) (ok : Vertex.Proper (holeAt H x) p)
    (one : ∀ i : Fin 5, p (b i) = p (b 0) → i = 0)
    (linked : Fused (holeAt H x) (fun u => p u = p (b 0)) b) :
    ∃ t, Better G s t := by
  obtain ⟨_,_,u⟩ := (Ribbon.finish (triad_disk D sph g six row) ok one linked).place ok
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g u)

/-- One available recolouring at any neighbour is enough, even when
that recolouring itself would still leave all four colours on the rim. -/
theorem free_gain (row : RimAt B x b) (ok : Vertex.Proper (holeAt H x) p)
    (e : (H).Adj x y) {k : Ink} (diff : k ≠ p y)
    (free : ∀ t, (holeAt H x).Adj y t → p t ≠ k) : ∃ t, Better G s t := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨_,_,u⟩ := (Ribbon.recolour geo (triad_disk D sph g six row) ok e diff free).place ok
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g u)

/-- The three colourings here depend on the chosen single fault.
They agree on the entire set carrying the faulty colour. -/
theorem ribbon_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ t, Better G s t) ∨ ∀ (x y : Face D), (H).degree x = 5 → (H).Adj x y →
      ∃ b, RimAt B x b ∧ b 0 = y ∧
        (∃ p, Defect H x y p) ∧
        ∀ p, Vertex.Proper (holeAt H x) p → CompleteRim H x p ∧
          ((∀ i : Fin 5, p (b i) = p (b 0) → i = 0) →
            (∃ q l r, Ribbon.Three H x b p q l r) ∧
            ¬ Fused (holeAt H x) (fun u => p u = p (b 0)) b) := by
  refine or_iff_not_imp_left.mpr fun no x y dx xy => ?_
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨b,row,z0⟩ := RimAt.around geo dx xy
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  obtain ⟨m,hm,tm⟩ := (inc _ _).mp xy
  obtain ⟨f,single⟩ := all m.fst m.snd m.adj
  obtain ⟨o,read⟩ := Port.Dual.integrate D sph g (entry single)
  have d := inc.defect (m := m) sph g single read
  rw [hm,tm] at d
  refine ⟨b,row,z0,⟨o,d⟩,fun p ok => ?_⟩
  have miss : ¬ Blink.Finish H x 2 p := by
    intro step
    obtain ⟨_,_,u⟩ := step.place ok
    exact no (gain_of_tait g state (inc.colour sph g u))
  have k := triad_disk D sph g six row
  refine ⟨required geo k ok miss,fun one => ?_⟩
  obtain ⟨_,_,_,w⟩ := Ribbon.supply k ok one miss
  exact ⟨⟨_,_,_,w⟩,w.split ok k.toRing⟩

end
end Sphere
end FourColor.Augment.Local.Straight
