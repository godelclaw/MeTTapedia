import Mettapedia.GraphTheory.FourColor.ExactSizedCyclicEdgeCut

/-! # The cut condition for internal six-connectivity in the dual -/

namespace Mettapedia.GraphTheory.FourColor
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cubic-graph formulation corresponding to internal six-connectivity
of the planar dual.  We keep the name explicitly dual-facing until a formal
planar-duality bridge identifies it with the standard triangulation notion. -/
def CubicDualInternallySixConnected (G : SimpleGraph V) : Prop :=
  CyclicallyFiveEdgeConnected G ∧
    ∀ cut : ExactSizedCyclicEdgeCut G 5,
      (exactCutVertexSide cut).card ≤ 5 ∨
        (exactCutVertexSide cut.compl).card ≤ 5

end Mettapedia.GraphTheory.FourColor
