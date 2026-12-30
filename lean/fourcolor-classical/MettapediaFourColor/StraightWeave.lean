import MettapediaFourColor.LocalPortWeaveTree
import MettapediaFourColor.LocalPortWeaveDirect
import MettapediaFourColor.StraightRibbonPair

/-!
# Path-guided restoration and a necessary barrier at every adjacent pair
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

open Port.Dual.Moment.Weave Port.Vertex.Tally.Ribbon

local notation "E" => (disk.chartGraph H z)
local notation "R" => (z ∘ disk.rim)

variable {q : Face D → Ink} {a b : Ink} {n : ℕ}

include state

/-- Only one exterior field is restored, even when its parts were
chosen from different openings and several other sites were fixed. -/
theorem weave_gain (h : disk.Chart B z) (ne : a ≠ b)
    (w : Within E p q (arcs R a b) n) : ∃ t, Better G s t := by
  obtain ⟨r,k,l,_⟩ := w
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨_,out,_⟩ := h.restore geo room k (possible (arcs_fill ne l))
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g out)

theorem recipe_gain (h : disk.Chart B z) (ne : a ≠ b)
    (u : Vertex.Proper E p) (v : Vertex.Proper E q)
    (recipe : Recipe p q E (arcs R a b) n) : ∃ t, Better G s t :=
  weave_gain D sph g six state h ne (recipe.within u v)

/-- Failure of gain forces a path with a second obstruction for
every admissible replacement on it. This holds for every pair
of exterior fields and every relative naming of their colours. -/
theorem weave_paths (h : disk.Chart B z) (no : ¬ ∃ t, Better G s t)
    (u : Vertex.Proper E p) (v : Vertex.Proper E q) (π : Ink ≃ Ink) (ne : a ≠ b) :
    Shut E p (π ∘ q) (arcs R a b) := by
  have w : Vertex.Proper E (π ∘ q) := fun _ _ e eq => v e (π.injective eq)
  exact (shut_iff u w).mpr (fun good => no (weave_gain D sph g six state h ne good))

theorem weave_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ t, Better G s t) ∨ ∀ (x y : Face D), (H).Adj x y → (H).degree x = 5 →
      (H).degree y = 5 → ∃ z, Screen B x y z ∧
        (∀ p, Vertex.Proper (disk.chartGraph H z) p →
          Joint.PairTest (disk.chartGraph H z) (z ∘ disk.rim) p) ∧
        ∀ p q, Vertex.Proper (disk.chartGraph H z) p →
          Vertex.Proper (disk.chartGraph H z) q →
          ∀ (π : Ink ≃ Ink) (a b : Ink), a ≠ b →
            Shut (disk.chartGraph H z) p (π ∘ q) (arcs (z ∘ disk.rim) a b) := by
  refine or_iff_not_imp_left.mpr fun no x y e l r => ?_
  obtain ⟨z,h,t⟩ := (six_supply D sph g six state all).resolve_left no x y e l r
  exact ⟨z,h,t,fun _ _ u v π _ _ => weave_paths D sph g six state h.chart no u v π⟩

end
end Sphere
end FourColor.Augment.Local.Straight
