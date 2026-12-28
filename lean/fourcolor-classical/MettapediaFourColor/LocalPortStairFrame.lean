import MettapediaFourColor.LocalPortPlateRestore
import MettapediaFourColor.LocalPortStairReach

/-!
# The two triangles at each end share a central edge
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
set_option maxHeartbeats 1600000

def frame : Plate where
  n := 6
  k := 10
  long := by decide
  row := ![[8,7,6,1,2],
           [6,15,14,3,2,0],
           [3,4,9,8,0,1],
           [14,13,5,4,2,1],
           [5,11,10,9,2,3],
           [13,12,11,4,3]]
  positive := by decide +kernel

theorem room : frame.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem connected (i j : frame.Cell) :
    Relation.ReflTransGen (fun c d => frame.AtCell c (frame.base d)) i j := by
  let R := fun (c d : Fin 6) => frame.AtCell c (frame.base d)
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
