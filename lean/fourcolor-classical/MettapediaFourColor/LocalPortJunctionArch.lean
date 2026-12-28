import MettapediaFourColor.LocalPortPlateRestore
import MettapediaFourColor.LocalPortTernaryRepair

/-!
# Three singleton pentagons separated by two shared sevens
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction.Arch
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
  n := 10
  k := 11
  long := by decide
  row := ![[1, 20, 19, 4, 3, 6, 2],
           [0, 2, 11, 10, 20],
           [0, 6, 12, 11, 1],
           [0, 4, 5, 8, 6],
           [0, 19, 18, 5, 3],
           [3, 4, 18, 17, 8],
           [0, 3, 8, 7, 13, 12, 2],
           [6, 8, 9, 14, 13],
           [3, 5, 17, 16, 9, 7, 6],
           [7, 8, 16, 15, 14]]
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
  let R := fun (c d : Fin 10) => frame.AtCell c (frame.base d)
  have f : ∀ i : Fin 10, Relation.ReflTransGen R i 6 := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .tail (b := 0) (.single (by decide +kernel)) (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 0) (.single (by decide +kernel)) (by decide +kernel)
    · exact .tail (b := 3) (.single (by decide +kernel)) (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 8) (.single (by decide +kernel)) (by decide +kernel)
  have b : ∀ i : Fin 10, Relation.ReflTransGen R 6 i := by
    intro i
    fin_cases i
    · exact .single (by decide +kernel)
    · exact .tail (b := 0) (.single (by decide +kernel)) (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 0) (.single (by decide +kernel)) (by decide +kernel)
    · exact .tail (b := 3) (.single (by decide +kernel)) (by decide +kernel)
    · exact .refl
    · exact .single (by decide +kernel)
    · exact .single (by decide +kernel)
    · exact .tail (b := 8) (.single (by decide +kernel)) (by decide +kernel)
  exact (f i).trans (b j)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction.Arch
