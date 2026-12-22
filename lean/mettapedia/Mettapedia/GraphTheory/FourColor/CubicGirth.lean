import Mettapedia.GraphTheory.FourColor.PartialCubicDartSeparation
import Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalFaceSize

/-! # Short cycles in cyclically five-edge-connected cubic graphs -/

namespace Mettapedia.GraphTheory.FourColor.PentagonalCoronaGeometry

open _root_.SimpleGraph SimpleGraphDartRotation
open PartialCubicDartSeparation GoertzelV24MinimalTriangleFree
open GoertzelV24TwoEdgeCutMinimality GoertzelV24CubicSmallBoundaryCycle

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

variable (rotation : Data G)

include rotation in
/-- The only cubic cyclically five-edge-connected simple graph that can
contain a triangle has four vertices. -/
theorem triangleFree_of_cyclicallyFive_of_four_lt_card
    (hcubic : G.IsRegularOfDegree 3)
    (hcyclic : CyclicallyFiveEdgeConnected G)
    (hsize : 4 < Fintype.card V) : Realization.TriangleFree (G := G) := by
  intro a b c hab hbc hca
  have hcomplement := natCard_complement_triangle_eq_one_of_cyclicallyFive
    rotation (fun v => (degree_instance_independent v _ _).trans (hcubic v))
    hcyclic hab hca.symm hbc
  have hfour := fintype_card_eq_four_of_triangle_complement_natCard_eq_one
    hab.ne hca.symm.ne hbc.ne hcomplement
  omega

end
end Mettapedia.GraphTheory.FourColor.PentagonalCoronaGeometry

namespace Mettapedia.GraphTheory.FourColor.PartialCubicDartSeparation.Realization

open _root_.SimpleGraph SimpleGraphDartRotation GoertzelV24MinimalFaceSize
open GoertzelV24CubicSmallBoundaryCycle

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

local instance normalFormEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

theorem girth_of_cyclicallyFive (rotation : Data G)
    (hcubic : G.IsRegularOfDegree 3) (hcyclic : CyclicallyFiveEdgeConnected G)
    (hsize : 6 < Fintype.card V) : TriangleFree (G := G) ∧ FourCycleFree (G := G) := by
  refine ⟨PentagonalCoronaGeometry.triangleFree_of_cyclicallyFive_of_four_lt_card
    rotation hcubic hcyclic (by omega), ?_⟩
  intro a b c d hab hbc hcd hda hac hbd
  have hcomp := natCard_complement_fourCycle_le_two_of_cyclicallyFive rotation
    (fun v => (degree_instance_independent v _ _).trans (hcubic v))
    hcyclic hab hbc hcd hda hac hbd
  have hcard := fintype_card_eq_four_add_complement_fourCycle
    hab.ne hac hda.symm.ne hbc.ne hbd hcd.ne
  omega

end
end Mettapedia.GraphTheory.FourColor.PartialCubicDartSeparation.Realization
