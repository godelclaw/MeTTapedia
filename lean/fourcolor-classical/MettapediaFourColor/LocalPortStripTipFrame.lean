import MettapediaFourColor.LocalPortPlateRestore
import MettapediaFourColor.LocalPortStripTipReach

/-!
# A fifth triangle across the next edge
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Tip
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
  n := 7
  k := 11
  long := by decide
  row := ![[9,8,7,1,2],
           [7,17,16,3,2,0],
           [3,4,10,9,0,1],
           [16,15,5,4,2,1],
           [5,6,11,10,2,3],
           [15,14,13,6,4,3],
           [13,12,11,4,5]]
  positive := by decide +kernel

theorem room : frame.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem connected (i j : frame.Cell) :
    Relation.ReflTransGen (fun c d => frame.AtCell c (frame.base d)) i j := by
  let R := fun (c d : Fin 7) => frame.AtCell c (frame.base d)
  have f : ∀ i : Fin 7, Relation.ReflTransGen R i 2 := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
  have b : ∀ i : Fin 7, Relation.ReflTransGen R 2 i := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 3) (.single (by decide +kernel)) (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
  exact (f i).trans (b j)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Tip
