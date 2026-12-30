import MettapediaFourColor.LocalPortRibbonPrepare
import MettapediaFourColor.StraightRibbonEscape

/-!
# A linear test and its simultaneous exchange on the spherical dual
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


open Vertex.Binary.Restore Vertex.Tally Vertex.Tally.Ribbon Vertex.Tally.Triad.Gram

variable {b : Fin 5 → Face D}

theorem unique_colour (row : RimAt B x b) (h : Defect H x (b 0) p) :
    ∀ i, p (b i) = p (b 0) → i = 0 := by
  intro i e
  rcases h.2 (row.spoke i) (h.1.trans e.symm) with a|a
  · exact row.dist a.2
  exact ((row.spoke 0).ne a.1).elim

include state

/-- A guided phase followed by at most two further switches and
reinsertion gives a strict improvement of the signed matching. -/
theorem signal_gain {A : Type*} [AddCommGroup A] {I : Type*} [Fintype I]
    (row : RimAt B x b) (fault : Defect H x (b 0) p)
    (h : I → Spot (holeAt H x)) (w : I → A)
    (signal : Signal b (deposit h w)) {d : Ink} (nz : d ≠ 0)
    (allow : ¬ Ribbon.Conflict (holeAt H x) p (p (b 0)) d (· ∈ Set.range b) (Support h)) :
    ∃ t, Better G s t := by
  obtain ⟨_,_,u⟩ := routes (triad_disk D sph g six row) (Blink.faulty fault).1
    (unique_colour D sph g six row fault) h w signal nz allow
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g u)

/-- At every directed edge out of a pentagon, a surviving defect
forces integral extension and conflicts in all three nonzero directions. -/
theorem signal_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ t, Better G s t) ∨ ∀ (x y : Face D), (H).degree x = 5 → (H).Adj x y →
      ∃ b, RimAt B x b ∧ b 0 = y ∧
        (∃ p, Defect H x y p) ∧ ∀ p, Defect H x y p →
        Ribbon.Independent (holeAt H x) (fun u => p u = p y) b ℤ ∧
        ∀ {A : Type} [AddCommGroup A] {I : Type} [Fintype I]
          (h : I → Spot (holeAt H x)) (w : I → A), Signal b (deposit h w) →
          ∀ d, d ≠ 0 → Ribbon.Conflict (holeAt H x) p (p y) d (· ∈ Set.range b) (Support h) := by
  refine or_iff_not_imp_left.mpr fun no x y five xy => ?_
  obtain ⟨b,row,rfl,good,r⟩ :=
    (ribbon_supply D sph g six state all).resolve_left no x y five xy
  refine ⟨b,row,rfl,good,fun p fault => ?_⟩
  have one := unique_colour D sph g six row fault
  have ok := (Blink.faulty fault).1
  obtain ⟨_,_,_,t⟩ := ((r p ok).2 one).1
  refine ⟨t.lift ok (triad_disk D sph g six row).toRing one,?_⟩
  intro A _ I _ h w signal d nz
  exact by_contra fun m => no (signal_gain D sph g six state row fault h w signal nz m)

end
end Sphere
end FourColor.Augment.Local.Straight
