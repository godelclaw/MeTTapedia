import MettapediaFourColor.LocalPortPlateRestore
import MettapediaFourColor.LocalPortStripTurnReach

/-!
# A sixth triangle turning around the same neighbour
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Turn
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
  n := 8
  k := 12
  long := by decide
  row := ![[10,9,8,1,2],
           [8,19,18,3,2,0],
           [3,4,11,10,0,1],
           [18,17,5,4,2,1],
           [5,6,7,11,2,3],
           [17,16,15,6,4,3],
           [15,14,13,7,4,5],
           [13,12,11,4,6]]
  positive := by decide +kernel

theorem room : frame.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem connected (i j : frame.Cell) :
    Relation.ReflTransGen (fun c d => frame.AtCell c (frame.base d)) i j := by
  let R := fun (c d : Fin 8) => frame.AtCell c (frame.base d)
  have f : ∀ i : Fin 8, Relation.ReflTransGen R i 2 := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
  have b : ∀ i : Fin 8, Relation.ReflTransGen R 2 i := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 3) (.single (by decide +kernel)) (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
  exact (f i).trans (b j)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Turn
