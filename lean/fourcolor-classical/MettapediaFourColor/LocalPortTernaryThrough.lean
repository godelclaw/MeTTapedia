import MettapediaFourColor.LocalPortTernaryMove
import MettapediaFourColor.LocalPortTernaryMulti

/-!
# One movable corner between consecutive hidden petals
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

def Through (keep : Index n → Bool) (O : Layout n (k+1)) (i : Index n) :=
  ∀ w, Proper w → Reaches (RimStep.Lift (O.start i) (Reaches (MultiArc.Ready keep O))) w

theorem through (keep : Index n → Bool) (O : Layout n (k+1)) (i : Index n)
    (inside outside : List ℕ)
    (lo : O.start i ≠ 0) (hi : O.start i ≠ Fin.last k)
    (test : check k (sweep k (moved (O.start i) (sweep k (touching keep O) inside))
      outside) = 0) : Through keep O i :=
  route (sweep_sound outside (moved_sound lo hi (sweep_sound inside (touching_sound keep O)))) test

def wings : Layout 2 10 := ⟨![1,3,1,1,2,1,1],![0,1,4,5,6,8,9]⟩
def ends : Index 2 → Bool := ![false,false,false,false,true,true,true]

theorem wings_numbered : Row.Numbered wings := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem wings_plan : MultiArc.Plan ends wings := by
  refine ⟨?_,?_⟩
  · exact wings_numbered.eq ▸ Row.ordered wings_numbered.1
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem wings_via : Through ends wings 1 :=
  through ends wings 1 [] (rounds 9 5) (by decide) (by decide) (by decide +kernel)

def otherWings : Layout 2 10 := ⟨![1,3,1,2,1,1,1],![0,1,4,5,7,8,9]⟩
def otherEnds : Index 2 → Bool := ![false,false,false,true,true,true,false]

theorem otherWings_numbered : Row.Numbered otherWings := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem otherWings_plan : MultiArc.Plan otherEnds otherWings := by
  refine ⟨?_,?_⟩
  · exact otherWings_numbered.eq ▸ Row.ordered otherWings_numbered.1
  intro i
  fin_cases i <;> decide +kernel

theorem otherWings_via : Through otherEnds otherWings 2 :=
  through otherEnds otherWings 2 [] (rounds 9 5) (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
