import Mettapedia.GraphTheory.FourColor.DualTruncateCoupledExample
import Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalTriangleFree

/-!
# Native tetrahedral and cubical terminal colourings

The four-vertex base uses the existing endpoint-xor argument. On the
literal eight-vertex cube, vertical edges have one colour and both square
rails alternate the other two. No complete Four Colour endpoint is used.
Transport from a supplied terminal rotation remains an explicit obligation.
-/

namespace Mettapedia.GraphTheory.FourColor.NormalizationNativeBases

open CubicRotationByteCertificate

abbrev cube := DualTruncateCoupledExample.source

/-- Colour a cube edge from its actual endpoints and the two cyclic rails. -/
def cubeColour (e : Fin 12) : Color :=
  let d := DualTruncateCoupledExample.code.representative e
  let u := d.1.val
  let v := (DualTruncateCoupledExample.code.mate d).1.val
  if u / 4 ≠ v / 4 then red + blue
  else if (u % 4 + 1) % 4 = v % 4 then
    if u % 2 = 0 then red else blue
  else if v % 2 = 0 then red else blue

def cubeWitness : cube.EdgeColoring Color := SimpleGraph.Coloring.mk cubeColour (by
  have finite : ∀ e f : Fin 12, cube.edgeAdjacencyGraph.Adj e f →
      cubeColour e ≠ cubeColour f := by
    simp only [RotationSystem.edgeAdjacencyGraph_adj_iff]
    decide +kernel
  exact finite)

theorem cubeWitness_nonzero : cube.IsTaitEdgeColoring cubeWitness := by
  change ∀ e : Fin 12, cubeColour e ≠ 0
  decide +kernel

theorem cube_colorable : GoertzelV24TwoEdgeCutMinimality.RotationSystemTaitColorable cube :=
  ⟨cubeWitness, cubeWitness_nonzero⟩

/-- The endpoint-xor proof applies to every simple graph on four vertices. -/
theorem tetrahedron_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 4) :
    ∃ c : G.EdgeColoring Color, IsTaitEdgeColoring G c :=
  GoertzelV24MinimalTriangleFree.exists_taitEdgeColoring_of_card_eq_four G hcard

end Mettapedia.GraphTheory.FourColor.NormalizationNativeBases
