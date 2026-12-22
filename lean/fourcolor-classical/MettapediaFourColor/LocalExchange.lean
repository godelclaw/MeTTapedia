import MettapediaFourColor.LocalExchangeCore
import MettapediaFourColor.AugmentPhase

/-! # The common matching choice satisfies the full phase route -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p q : V → F2}
  {X D : Finset V}

theorem Supported.exchange (h : Good G q) (e : Together G p X)
    (l : Supported G p q X) :
    ∃ M N, State G M p ∧ State G N q ∧ Compatible G M N p ∧
      rank M = deficit G p ∧ rank N ≤ rank M := by
  obtain ⟨M,N,s,t,a,b⟩ := l.states h e
  exact ⟨M,N,s,t,(exact_repair s ⟨t.sub,t.unique⟩).mpr ⟨q,t⟩,a,b⟩

end
end FourColor.Augment.Local
