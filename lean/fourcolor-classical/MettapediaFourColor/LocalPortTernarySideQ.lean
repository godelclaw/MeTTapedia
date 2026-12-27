import MettapediaFourColor.LocalPortTernaryRepair

/-!
# Three pentagonal neighbours of a pentagon beside a heptagon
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

def sideQ : Layout 0 8 := ⟨![3,1,1,1,2],![0,3,4,5,6]⟩

theorem sideQ_order : Row.Numbered sideQ := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
theorem sideQ_test : check 7 (sweep 7 (fitting sideQ) (rounds 7 3)) = 0 := by
  decide +kernel

theorem sideQ_repair : Row.Repair sideQ :=
  repair sideQ _ sideQ_test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
