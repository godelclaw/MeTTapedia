import MettapediaFourColor.JunctionFiveData
import MettapediaFourColor.PackedColourChecker

namespace FourColor.JunctionFiveChecked
open JunctionFiveData PackedColourChecker

def valid (r : ℕ) : Bool :=
  proper (witnessCode r) 249 edgeWord && agrees 97 (witnessCode r) (requiredCode r)

set_option maxRecDepth 4096 in
theorem checked : ∀ r : Fin 234, valid r.val = true := by decide +kernel

end FourColor.JunctionFiveChecked
