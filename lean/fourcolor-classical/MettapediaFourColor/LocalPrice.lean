import MettapediaFourColor.LocalAccounting
import MettapediaFourColor.AugmentHall

/-! # Realizing strict matching gain by a compatible phase change -/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p q : V → F2}

theorem apply_gain (s : State G M p) (t : Good G q)
    (gain : released G p q + loss G p q < released G q p + loss G q p) :
    ∃ N, State G N q ∧ Compatible G M N p ∧ rank N < rank M := by
  have n := best_legal t
  exact ⟨_,n,(exact_repair s ⟨n.sub,n.unique⟩).mpr ⟨_,n⟩,
    ((improves (good s) t).mpr gain).trans_le (minimum s)⟩

end
end FourColor.Augment.Local
