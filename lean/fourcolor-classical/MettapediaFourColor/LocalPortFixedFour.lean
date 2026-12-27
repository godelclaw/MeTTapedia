import MettapediaFourColor.LocalPortFixedPrescript

/-!
# Four pentagonal petals and one arbitrary exposed petal
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

def four : Layout 0 6 := ⟨![1,1,1,1,0],![1,2,3,4,5]⟩

theorem four_span : Arc.Span four := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem four_repair : ∀ w, Proper w → Reaches (Arc.Ready four) w :=
  route (layer_sound false (layer_sound false (layer_sound false
    (layer_sound true (exposed_sound four))))) 0 (by decide +kernel)

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
