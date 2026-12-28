import MettapediaFourColor.LocalPortTernaryMove
import MettapediaFourColor.LocalPortSeamRestore

/-!
# Testing two exchange stages joined at a moved seam
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open EvenWheelBoundaryReading
variable {n : ℕ}

def transfer (L : Layout n (k+1)) (i : Index n) (inside outside : List ℕ) :=
  sweep k (moved (L.start i) (sweep k (fitting L) inside)) outside

theorem via (L : Layout n (k+1)) (i : Index n) (inside outside : List ℕ)
    (lo : L.start i ≠ 0) (hi : L.start i ≠ Fin.last k)
    (test : check k (transfer L i inside outside) = 0) : L.Via i :=
  route (sweep_sound outside (moved_sound lo hi (sweep_sound inside (fitting_sound L)))) test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
