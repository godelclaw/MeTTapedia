import Mettapedia.GraphTheory.FourColor.CappedCorridorBaseFaces
import Mettapedia.GraphTheory.FourColor.CappedCorridorBaseColour
import Mettapedia.GraphTheory.FourColor.CappedCorridorOccurrence

/-!
# Geometry and repeated induction for capped corridors

The fixed base supplies the sphere calculation. The exact boundary return
and open Euler mass carry it to every height and phase, while structural
replacement carries connectedness and bridge-freedom. The literal cap
sewing independently supplies the complete occurrence at every stage.

This family theorem does not assert that arbitrary spherical maps contain
a corridor, or that these constructors generate all planar maps.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open SerialTangleSmallCutTransfer ZigzagRing GoertzelV24TwoEdgeCutMinimality
open OpenTanglePortReplacement OpenTangleReplacementEuler OpenTangleRewireFaces
open GoertzelV24CompositeSeamCubic OpenTangleVertexReflection
open TwoSidedBoundaryReindex

noncomputable section
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

/-- The induction class is proved, rather than supplied as a family hypothesis. -/
theorem map_class (phase : Fin 5) (n : ℕ) :
    BridgelessSphericalCubicMapData (map 5 (by omega) phase n) := by
  let O := caps 5 (by omega)
  let T := asOpen (phasedTube 5 phase n)
  have ht := by
    simpa only [T, phasedTube, TwoSidedBoundaryJoint.side_reindex] using
      tube_connected_bridgeless 5 (by omega) n
  have structural := OpenTangleInternalReplacement.replacement_structural O
    (asOpen (ring 5)) T (Equiv.refl _) (Equiv.refl _)
    (ring_connected_bridgeless 5) ht
  have geometric := structural.mp (base_connected_bridgeless 5 (by omega))
  have returns : returnCode (asOpen (ring 5)) = returnCode T := by
    rw [returnCode_asOpen, encode_ring]
    exact (phasedTube_returnCode 5 phase n).symm
  have mass : eulerMass (asOpen (ring 5)) = eulerMass T := by
    rw [show eulerMass (asOpen (ring 5)) = 4 from openRing_eulerMass 5]
    exact ((phasedTube_mass 5 phase n).trans (tube_eulerMass 5 n)).symm
  have euler := (OpenTanglePortReplacement.euler_eq_iff_mass _ _ returns O (Equiv.refl _)).mpr mass
  have original : compositeEuler O (asOpen (ring 5)) (Equiv.refl _) = 2 := by
    exact base_euler
  exact {
    spherical := {
      cubic := isCubic_composeRotationSystem O T (Equiv.refl _)
        (caps_isCubic 5 (by omega))
        (cubic_reindex _ _ (tube_isCubic 5 n))
      euler := by
        change compositeEuler O T (Equiv.refl _) = 2
        exact euler.symm.trans original }
    primalConnected := geometric.1
    vertexRotationCyclic := vertexRotationCyclic_composeRotationSystem O T (Equiv.refl _)
      (caps_rotationCyclic 5 (by omega))
      (rotationCyclic_reindex _ _ (tube_rotationCyclic 5 n))
    edgeBridgeFree := geometric.2 }

/-- Every nonbase two-row shortening strictly decreases actual vertices. -/
theorem step_strict (n : ℕ) :
    Fintype.card (CapVertex 5 ⊕ (tube 5 n).V) <
      Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) := by
  rw [vertex_card, vertex_card]
  omega

/-- Both subsequent class inputs are independently supplied by the same family. -/
theorem two_steps (phase : Fin 5) (n : ℕ) :
    BridgelessSphericalCubicMapData (map 5 (by omega) (phase + 1) (n + 2)) ∧
      BridgelessSphericalCubicMapData (map 5 (by omega) ((phase + 1) + 1) n) ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 n).V) <
        Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) <
        Fintype.card (CapVertex 5 ⊕ (tube 5 ((n + 2) + 2)).V) :=
  phaseClosed_reduce_twice 5 (caps 5 (by omega)) (Equiv.refl _) (by omega)
    phase n (map_class phase ((n + 2) + 2))

/-- The coloured twenty-vertex base supplies an unbounded geometric family. -/
theorem even_family (phase : Fin 5) (r : ℕ) :
    BridgelessSphericalCubicMapData (map 5 (by omega) phase (2 * r)) ∧
      RotationSystemTaitColorable (map 5 (by omega) phase (2 * r)) ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 (2 * r)).V) = 20 + 20 * r := by
  refine ⟨map_class phase (2 * r), even_height_colourable phase r, ?_⟩
  rw [vertex_card]
  ring

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
