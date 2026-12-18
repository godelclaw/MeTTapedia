import MettapediaFourColor.AugmentBudget
import MettapediaFourColor.AugmentPaired

/-! # Realizing a smaller neighbourhood budget as a compatible repair -/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {q : V → F2}

theorem signs_improve (s : State G M q) (r : V → F2) :
    (∃ d, d < rank M ∧ Budget G r d) ↔
    ∃ N, State G N r ∧ Compatible G M N q ∧ rank N < rank M := by
  constructor
  · rintro ⟨d,h,b⟩
    obtain ⟨N,t,k⟩ := sufficient b
    exact ⟨N,t,(exact_repair s ⟨t.sub,t.unique⟩).mpr ⟨r,t⟩,k.trans_lt h⟩
  rintro ⟨N,t,_,h⟩
  exact ⟨_,h,necessary t⟩

end
end FourColor.Augment
