import Mettapedia.Combinatorics.WitnessRigidity.ProfileTilingData

/-!
# The aggregate coefficient on each orbit is exact
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
open Finset FractionalSearch
open scoped Classical

noncomputable section

def radix : ℕ := 2^36

theorem small_left : left 845 352 16 tag amount 1 = 9909043200 := by
  decide +kernel

theorem small_right : right 352 604800 target 1 = 9909043200 := by
  decide +kernel

theorem packed : left 845 352 16 tag amount radix = right 352 604800 target radix := by
  decide +kernel

theorem balance :
    incidence 845 352 16 tag amount = fun i : Fin 352 => 604800 * target i.val := by
  apply sound (b := radix)
  · rw [encoding,small_left]
    decide
  · rw [demand,small_right]
    decide
  · rw [encoding,demand,packed]

end

end Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
