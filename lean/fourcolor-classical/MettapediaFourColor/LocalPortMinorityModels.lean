import MettapediaFourColor.LocalPortMinorityPanel

/-!
# The ten indicator functions solve the same equations
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

theorem signed_boards : ∀ t k, signed 9 (board t k) = true := by decide +kernel

theorem alternating_model (t k) : Alternates (model t k) :=
  alternating_of_signed (shows t k) (model_name t k) (signed_boards t k)

theorem sample_read : ∀ (k j : Id),
    model false k (seed false j) = (if k = j then 1 else 0) ∧
    model true k (seed false j) = 0 ∧
    model false k (seed true j) = (if k = j ∨ k = j+1 then 1 else 0) ∧
    model true k (seed true j) = (if k = j then 1 else 0) := by
  decide +kernel

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
