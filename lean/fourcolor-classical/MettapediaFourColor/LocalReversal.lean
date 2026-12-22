import MettapediaFourColor.LocalPrice
import MettapediaFourColor.AugmentReference
import MettapediaFourColor.LocalTerminal
import MettapediaFourColor.LocalReference

/-! # Existence of a terminal state and the sign selection principle -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem selection_iff (g : Geometry G) : Selection G ↔ TaitColorable G := by
  classical
  refine ⟨from_cut g,fun h M q f _ => ?_⟩
  obtain ⟨x,a⟩ := f.openEnd
  obtain ⟨b,t⟩ := state_of_tait g h
  have pos : 0 < rank M := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
  exact (supply_iff (fun i => (degree_instance_independent i _ _).trans (g.incidentDegree i))
    f.toState pos).mpr ⟨_,_,b.property,
    (exact_repair f.toState ⟨b.property.sub,b.property.unique⟩).mpr ⟨_,b.property⟩,
      by simpa [rank,t] using pos⟩

end
end FourColor.Augment.Local
