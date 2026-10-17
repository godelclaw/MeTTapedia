import Mettapedia.GraphTheory.FourColor.L0FarPairPath
import Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport

/-! # The literal source field on the far-path exterior -/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairSourceField
open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open VertexShoreKempeTransport L0FarPairTrace L0FarPairPath
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def slotKeep (v : Vertex) : Prop := v ≠ 6 ∧ v ≠ 8 ∧ v ≠ 9 ∧ v ≠ 10
  deriving Decidable
private theorem range_keep : ∀ v, slotKeep v ↔ v ∉ Set.range pathVertex := by
  simp only [Set.mem_range]
  decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (triangles : Realization.TriangleFree (G := G))
  (squares : Realization.FourCycleFree (G := G))
local instance farSourceEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

include injective in
theorem kept (v : Vertex) : keep data root (vertex data root v) ↔ slotKeep v :=
  (keep_iff data root injective v).trans (range_keep v).symm

def initial (C : data.toRotationSystem.EdgeColoring Color) :
    Coloring (native data root cubic closing injective triangles squares) :=
  sourceView data (keep data root) (outer data root cubic closing injective triangles squares) C

end
end Mettapedia.GraphTheory.FourColor.L0FarPairSourceField
