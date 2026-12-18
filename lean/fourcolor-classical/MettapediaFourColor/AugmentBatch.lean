import MettapediaFourColor.AugmentMatching
import MettapediaFourColor.AugmentPhase

/-! # A batch update realizes all of the shared phase constraints at once -/
namespace FourColor.Augment.Batch
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section

variable {V : Type} {G M : SimpleGraph V} {q : V → F2} {I : Type} (b : Batch G M I) [Fintype V]

theorem joint (s : State G M q) {r : V → F2} (t : State G b.result r) :
    Compatible G M b.result q ∧ rank b.result < rank M :=
  ⟨(exact_repair s (b.move s).toPairingChange).mpr ⟨r,t⟩,b.strict s⟩

end
end FourColor.Augment.Batch
