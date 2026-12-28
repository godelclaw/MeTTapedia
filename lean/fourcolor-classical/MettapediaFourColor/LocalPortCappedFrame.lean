import MettapediaFourColor.LocalPortPlateRestore
import MettapediaFourColor.LocalPortCappedReach

/-!
# Five spokes and a common tip on one side of a five-wheel
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Capped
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
  k := 10
  long := by decide
  row := ![[6,5,4,3,2],
           [10,9,8,2,3],
           [8,7,6,0,3,1],
           [4,11,10,1,2,0],
           [5,13,12,11,3,0],
           [6,15,14,13,4,0],
           [2,7,16,15,5,0]]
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
  have f : ∀ i : Fin 7, Relation.ReflTransGen R i 0 := by
    intro i
    fin_cases i
    · exact .refl
    · exact .tail (b := 2) (.single (by decide +kernel)) (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
  have b : ∀ i : Fin 7, Relation.ReflTransGen R 0 i := by
    intro i
    fin_cases i
    · exact .refl
    · exact .tail (b := 2) (.single (by decide +kernel)) (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
  exact (f i).trans (b j)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Capped
