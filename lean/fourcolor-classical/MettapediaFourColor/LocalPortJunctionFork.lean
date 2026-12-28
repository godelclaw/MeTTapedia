import MettapediaFourColor.LocalPortPlateRestore
import MettapediaFourColor.LocalPortTernaryRepair

/-!
# The two pentagon pairs beside a third pair
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction.Fork
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Plate
set_option maxRecDepth 8192

def frame : Plate where
  n := 9
  k := 11
  long := by decide
  row := ![[1, 19, 18, 4, 3, 5, 2],
           [0, 2, 10, 9, 19],
           [0, 5, 11, 10, 1],
           [0, 4, 16, 15, 5],
           [0, 18, 17, 16, 3],
           [0, 3, 15, 7, 6, 11, 2],
           [5, 7, 8, 12, 11],
           [5, 15, 14, 8, 6],
           [6, 7, 14, 13, 12]]
  positive := by decide +kernel

set_option maxHeartbeats 1600000 in
-- Test the paths distinguishing centres from all eleven boundary sites.
theorem room : frame.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem connected (i j : frame.Cell) :
    Relation.ReflTransGen (fun c d => frame.AtCell c (frame.base d)) i j := by
  let R := fun (c d : Fin 9) => frame.AtCell c (frame.base d)
  have f : ∀ i : Fin 9, Relation.ReflTransGen R i 5 := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .tail (b := 0) (.single (by decide +kernel)) (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 0) (.single (by decide +kernel)) (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 7) (.single (by decide +kernel)) (by decide +kernel)
  have b : ∀ i : Fin 9, Relation.ReflTransGen R 5 i := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .tail (b := 0) (.single (by decide +kernel)) (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 0) (.single (by decide +kernel)) (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 7) (.single (by decide +kernel)) (by decide +kernel)
  exact (f i).trans (b j)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction.Fork
