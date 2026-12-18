import MettapediaFourColor.LocalSixConnectivity
import MettapediaFourColor.LocalReversal

/-! # Width-six completion is equivalent to existence of a Tait colouring -/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem six_iff (g : Geometry G) (p : Actual G) :
    (∃ q : Actual G, Walk (Width 6) p q ∧ ∀ x, ¬Free q.val.1 x) ↔ TaitColorable G := by
  refine ⟨fun ⟨q,_,h⟩ => terminal
    g.triples q.property h,fun h => ?_⟩
  obtain ⟨q,k⟩ := state_of_tait g h
  exact ⟨q,six_connected g p q,k⟩

end
end FourColor.Augment.Local
