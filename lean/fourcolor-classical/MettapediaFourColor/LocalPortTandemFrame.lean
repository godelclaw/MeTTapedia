import MettapediaFourColor.LocalPortPlateRestore
import MettapediaFourColor.LocalPortTandemReach

/-!
# Seven interior stars and their ten exterior positions
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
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
  row := ![[4,5,2,1,7],
           [9,8,7,0,2,3],
           [0,5,12,11,3,1],
           [1,2,11,10,9],
           [0,7,16,15,6,5],
           [0,4,6,13,12,2],
           [4,15,14,13,5]]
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
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 1) (.single (by decide +kernel)) (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
  have b : ∀ i : Fin 7, Relation.ReflTransGen R 0 i := by
    intro i
    fin_cases i
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 1) (.single (by decide +kernel)) (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 4) (.single (by decide +kernel)) (by decide +kernel)
  exact (f i).trans (b j)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
