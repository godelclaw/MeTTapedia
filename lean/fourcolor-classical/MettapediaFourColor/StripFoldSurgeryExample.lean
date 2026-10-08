import MettapediaFourColor.StripFoldColouring
import MettapediaFourColor.StripHighPortExample

/-!
# Two actual spherical consumers of the path-fold geometry

The base sphere and the sphere with a degree-seven boundary port use the
same two contractions and exact colouring interpretation. No new repair
data is added. These are supplied occurrences, not occurrence coverage.
-/

namespace FourColor.StripFoldSurgeryExample

open Color SimpleGraph TriangleStripAnchors Hypermap

noncomputable section

abbrev baseGraph := StripSixPhaseExample.ambient
abbrev baseRotation := StripSixPhaseExample.rotation
abbrev baseRead := StripSixPhaseExample.patch.sourceHom
abbrev baseInjective := StripSixPhaseExample.patch.injective
abbrev base := StripFoldSurgery.folded baseGraph baseRotation baseRead baseInjective
abbrev BaseD := StripFoldSurgery.FoldedD baseGraph baseRotation baseRead baseInjective

theorem base_covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, baseGraph.Adj (baseRead i) v →
    ∃ j, input0099.graph.Adj i j ∧ baseRead j = v := by
  intro i hi v edge
  have indices := (by decide +kernel : ∀ i : Fin 19, i ∈ StripSpinePreparation.core →
    ∃ j : Fin 8, i = j.natAdd 11) i hi
  obtain ⟨j,rfl⟩ := indices
  have vertex : baseRead (j.natAdd 11) = j.natAdd 31 :=
    (by decide +kernel : ∀ j : Fin 8, baseRead (j.natAdd 11) = j.natAdd 31) j
  rw [vertex] at edge
  exact (StripSixPhaseExample.core_stars j v).mp edge

theorem base_geometry : base.dual.PlanarBridgelessPlainPrecubic :=
  StripFoldSurgery.induction_geometry baseGraph baseRotation baseRead baseInjective
    base_covers StripSixPhaseExample.triangular StripSixPhaseExample.planar

theorem base_darts : Nat.card BaseD = 218 := by
  have drop := StripFoldSurgery.strict_darts baseGraph baseRotation baseRead baseInjective
  rw [StripSixPhaseExample.dart_count] at drop
  change 222 = Nat.card BaseD + 4 at drop
  omega

abbrev highGraph := StripHighPortExample.ambient
abbrev highRotation := StripHighPortExample.rotation
abbrev highRead := StripHighPortExample.sourceHom
abbrev highInjective := StripHighPortExample.source_injective
abbrev high := StripFoldSurgery.folded highGraph highRotation highRead highInjective
abbrev HighD := StripFoldSurgery.FoldedD highGraph highRotation highRead highInjective

theorem high_geometry : high.dual.PlanarBridgelessPlainPrecubic :=
  StripFoldSurgery.induction_geometry highGraph highRotation highRead highInjective
    StripHighPortExample.source_covers StripHighPortExample.triangular StripHighPortExample.planar

theorem high_darts : Nat.card HighD = 218 := by
  have drop := StripFoldSurgery.strict_darts highGraph highRotation highRead highInjective
  rw [StripHighPortExample.dart_count] at drop
  change 222 = Nat.card HighD + 4 at drop
  omega

/-- Every supplied smaller-map colouring becomes a genuine whole partial
map colouring. The same witness is used at both split ends. -/
def high_readback (k : HighD → Color) (hk : high.GraphColoring k) :
    (StripFoldAmbient.Partial highGraph highRead).Coloring Color :=
  StripFoldAmbient.readback highGraph highRead highInjective StripHighPortExample.source_covers
    (StripFoldSurgery.quotientOfDarts highGraph highRotation highRead highInjective
      StripHighPortExample.cyclic StripHighPortExample.triangular k hk)

theorem high_shared (k : HighD → Color) (hk : high.GraphColoring k) :
    StripFoldAmbient.Shared highGraph highRead highInjective (high_readback k hk) :=
  StripFoldAmbient.shared_colour highGraph highRead highInjective StripHighPortExample.source_covers
    (StripFoldSurgery.quotientOfDarts highGraph highRotation highRead highInjective
      StripHighPortExample.cyclic StripHighPortExample.triangular k hk)

theorem high_colour_roundtrip
    (C : (StripFoldAmbient.reduced highGraph highRead highInjective).Coloring Color) :
    StripFoldSurgery.quotientOfDarts highGraph highRotation highRead highInjective
      StripHighPortExample.cyclic StripHighPortExample.triangular
      (fun d => C (StripFoldSurgery.label highGraph highRotation highRead highInjective d))
      (StripFoldSurgery.graphColoring_of_quotient highGraph highRotation highRead highInjective
        StripHighPortExample.triangular StripHighPortExample.source_covers C) = C :=
  StripFoldSurgery.quotient_colour_roundtrip highGraph highRotation highRead highInjective
    StripHighPortExample.cyclic StripHighPortExample.triangular StripHighPortExample.source_covers
    StripHighPortExample.connected C

end
end FourColor.StripFoldSurgeryExample
