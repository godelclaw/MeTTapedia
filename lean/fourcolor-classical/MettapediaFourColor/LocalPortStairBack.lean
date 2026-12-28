import MettapediaFourColor.LocalPortPlateBack
import MettapediaFourColor.LocalPortStairFrame

/-!
# Reflection of the stair boundary
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Stair
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Plate
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem mirrors : frame.mirrors := by
  unfold Plate.mirrors
  decide +kernel

theorem backRoom : frame.back.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem backConnected (i j : frame.back.Cell) :
    Relation.ReflTransGen (fun c d => frame.back.AtCell c (frame.back.base d)) i j := by
  let R := fun (c d : Fin 6) => frame.back.AtCell c (frame.back.base d)
  have f : ∀ i : Fin 6, Relation.ReflTransGen R i 2 := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 3) (.single (by decide +kernel)) (by decide +kernel)
  have b : ∀ i : Fin 6, Relation.ReflTransGen R 2 i := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 3) (.single (by decide +kernel)) (by decide +kernel)
  exact (f i).trans (b j)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Stair
