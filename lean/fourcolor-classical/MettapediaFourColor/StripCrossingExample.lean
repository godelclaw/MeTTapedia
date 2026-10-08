import MettapediaFourColor.StripCrossingReconstruction
import MettapediaFourColor.StripSourceDecision

/-!
# A nonvacuous crossing-selector input on the triangulated sphere

The input colours the whole 31-vertex exterior but does not extend to the
source. The geometric selector supplies a repaired exterior and whole
ambient colouring. Its restriction is reachable from every compatible
initial colouring of the actual 36-vertex three-hole map.
No new graph fixture or per-exterior repair strategy is introduced.
-/

namespace FourColor.StripCrossingExample

open SimpleGraph Color TriangleStripAnchors StripHighPortExample
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
set_option maxRecDepth 10000

def initialColours : Fin 31 → Color :=
  ![c0,c1,c0,c1,c0,c2,c1,c0,c1,c3,c1,c2,c1,c1,c2,c2,
    c3,c0,c3,c3,c0,c0,c0,c0,c3,c0,c2,c1,c2,c3,c3]

theorem initial_valid : ∀ u v, exterior.Adj u v → initialColours u ≠ initialColours v := by
  decide +kernel

def initial : exterior.Coloring Color :=
  .mk initialColours (fun edge => initial_valid _ _ edge)

theorem initial_pattern : ∀ i,
    initial (port i) = StripCrossingRepair.before c0 c1 c2 c3 i := by decide +kernel

theorem initial_does_not_extend : ¬ ∃ f,
    StripResponseSummary.ValidCore (StripCrossingRepair.before c0 c1 c2 c3) f := by
  have empty : StripSourceDecision.accepts (StripCrossingRepair.before c0 c1 c2 c3) = false :=
    by decide +kernel
  intro witness
  have full := (StripSourceDecision.accepts_correct _).mpr
    ((StripResponseSummary.terminal_iff _).mpr witness)
  rw [empty] at full
  contradiction

theorem aligned : ∀ i,
    StripBoundaryOperations.realization.embed (StripBoundaryCollar.collar.port i) =
      sourceHom (StripResponseSummary.port i) :=
  fun i => (StripSixPhaseExample.boundary_aligned i).symm

/-- The smaller input and its compatible retained witness are supplied. -/
theorem supplied : ∃ old : StripBoundaryOperations.partialMap.Coloring Color,
    old.comp StripBoundaryOperations.realization.observe = initial :=
  StripSpineActual.initial StripBoundaryOperations.realization source_injective
    source_covers initial

theorem restored :
    ∃ D : exterior.Coloring Color, ∃ h : History initial D, h.length = 1 ∧
      ∃ whole : ambient.Coloring Color, (∀ w, whole (includeExterior w) = D w) ∧
        ∀ old : StripBoundaryOperations.partialMap.Coloring Color,
          old.comp StripBoundaryOperations.realization.observe = initial →
            Nonempty (History old
              (StripCrossingReconstruction.restrictWhole ambient sourceHom whole)) :=
  StripCrossingReconstruction.reconstruct ambient sourceHom source_injective
    StripBoundaryOperations.realization source_covers StripBoundaryCollar.collar aligned
    StripBoundaryCollar.cyclic StripBoundaryCollar.connected StripBoundaryCollar.planar
    initial c0 c1 c2 c3 (by decide +kernel) initial_pattern

theorem exactly_three_removed :
    Fintype.card (StripBoundaryOperations.active : Set (Fin 39)) + 3 = 39 :=
  StripCrossingReconstruction.smaller_card ambient sourceHom source_injective

end FourColor.StripCrossingExample
