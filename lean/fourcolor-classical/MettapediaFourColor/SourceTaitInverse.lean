import MettapediaFourColor.ReferenceFacePotential
import MettapediaFourColor.SourceTait
import MettapediaFourColor.PhysicalKempeBoundary
import Mettapedia.GraphTheory.FourColor.RotationConservedFacePotential

/-!
# Exact inverse transport from physical edges to reference face colours

A given Tait colouring of a spherical cubic map supplies a reference face
colouring with exactly the same edge differences. Composing with the existing
face-to-edge interpretation returns the supplied colouring on every edge.
This is a representation bridge, independent of a Four Colour existence
theorem or configuration certificates.
-/

namespace FourColor.SourceConstruction

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24BridgelessFaceTwoSided
open GoertzelV24OrbitFaceTwoSided
open RotationConservedFacePotential

noncomputable section

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {RS : RotationSystem.{u,u,u} V E}

/-- Reference mirroring changes the orientation convention while retaining
the same face-colouring witness. -/
theorem reference_mirror_colouring_iff (k : RS.D → Color) :
    (sourceMap RS).mirror.Coloring k ↔ (sourceMap RS).Coloring k := by
  constructor
  · exact fun h => h.of_mirror
  · intro h
    have h' : (sourceMap RS).mirror.mirror.Coloring k := by simpa using h
    exact h'.of_mirror

/-- In the mirrored reference convention, the node follows the physical
rotation. Its adjacent face colours recover the original physical edge. -/
theorem mirror_node_difference {k : RS.D → Color}
    (hk : (sourceMap RS).mirror.Coloring k) (d : RS.D) :
    k d + k ((sourceMap RS).mirror.node d) = k d + k (RS.alpha d) := by
  change k d + k ((RS.rho⁻¹)⁻¹ d) = _
  rw [inv_inv, faceColor_rho hk.of_mirror]

/-- The transport commutes with the existing face-to-edge interpretation:
every edge colour, and hence every joint boundary observation, is fixed. -/
theorem tait_round_trip
    (hclass : BridgelessSphericalCubicMapData RS)
    (c : RS.EdgeColoring Mettapedia.GraphTheory.FourColor.Color)
    (hc : RS.IsTaitEdgeColoring c) :
    ∃ k : RS.D → Color, ∃ hk : (sourceMap RS).Coloring k,
      ∀ e, taitColoring hclass.spherical.cubic hclass.vertexRotationCyclic hk e = c e := by
  obtain ⟨k, hk, he⟩ := reference_colouring_of_tait hclass c hc
  refine ⟨k, hk, ?_⟩
  intro e
  obtain ⟨d, hd⟩ := RS.dartsOn_nonempty e
  have hd' := RS.mem_dartsOn.mp hd
  rw [← hd', taitColoring_dart]
  exact he d

end
end FourColor.SourceConstruction
