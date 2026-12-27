import MettapediaFourColor.StraightPoleHotFit
import MettapediaFourColor.LocalPortTernaryNine

/-!
# Align the positive profiles with their repairs
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Wheel Parallel Ternary

include geo in
theorem fit_hot (profile : HotRim R v) : FitsRim R v := by
  obtain ⟨d,n,rfl,deg,low,i,shape⟩ := profile
  rcases shape with ⟨rfl,a⟩ | ⟨rfl,a|a|a⟩ | ⟨rfl,a|a⟩
  · apply fit_rim geo splitSeven_order splitSeven_repair d deg low (i+3)
    rw [a]
    exact (by decide +kernel : ∀ i j : Index 2, splitSeven.width j = 1 →
      i+3-j ∈ ({i,i+3} : Finset _)) i
  · apply fit_rim geo mirrorEight_order mirrorEight_repair d deg low (i+1)
    rw [a]
    exact (by decide +kernel : ∀ i j : Index 3, mirrorEight.width j = 1 →
      i+1-j ∈ ({i,i+1,i+4} : Finset _)) i
  · apply fit_rim geo splitEight_order splitEight_repair d deg low (i+1)
    rw [a]
    exact (by decide +kernel : ∀ i j : Index 3, splitEight.width j = 1 →
      i+1-j ∈ ({i,i+1,i+5} : Finset _)) i
  · apply fit_rim geo splitEight_order splitEight_repair d deg low (i+1)
    rw [a]
    exact (by decide +kernel : ∀ i j : Index 3, splitEight.width j = 1 →
      i+1-j ∈ ({i,i+1,i+4,i+5} : Finset _)) i
  · apply fit_rim geo splitNine_order splitNine_repair d deg low (i+5)
    rw [a]
    exact (by decide +kernel : ∀ i j : Index 4, splitNine.width j = 1 →
      i+5-j ∈ ({i,i+1,i+4,i+5} : Finset _)) i
  apply fit_rim geo splitNine_order splitNine_repair d deg low (i+1)
  rw [a]
  exact (by decide +kernel : ∀ i j : Index 4, splitNine.width j = 1 →
    i+1-j ∈ ({i,i+1,i+5,i+6} : Finset _)) i

end
end FourColor.Augment.Local.Straight.Surround
