import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceLocal

/-!
# Closing the global inequalities directly from a rectangle partition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

variable {K : Type*} (P : Split six K)

theorem basic (i : D) (b : Bool) :
    (∑ j, total P.chart unit j) + 2 * side P.chart unit i b ≤
      1024 + total P.chart unit i := by
  refine le_trans (MirrorPrice.bound P.chart unit i b (fun _ _ _ => rfl)) ?_
  exact Nat.add_le_add_right (flat.focused i b) _

theorem weighted (i : D) (b : Bool) :
    (∑ j, raw P j) + 2 * side (P.extended faithful) wt i b ≤ 4288 + raw P i := by
  refine le_trans (MirrorPrice.bound (P.extended faithful) wt i b (fun j x _ => invariant j x)) ?_
  exact Nat.add_le_add_right (rates.focused i b) _

theorem book [Fintype K] (H : Local P) (few : Fintype.card K ≤ 39) : Budget (data P H) where
  size := rfl
  labels := P.count.trans few
  area := by
    simp_rw [total_area]
    exact (packing board P.core unit P.chart.sub P.apart).trans flat.global_bound
  focus i := by
    simp_rw [total_area]
    change _ + 2 * max (block P i true).area (block P i false).area ≤ _
    rw [amount,amount]
    have := basic P i true
    have := basic P i false
    omega
  price := (packing board P.reserve wt (P.extended faithful).sub
    (P.exclusion faithful)).trans rates.global_bound
  tilt i := by
    change (∑ j, raw P j) + higher P i ≤ 4288 + raw P i
    unfold higher
    have := weighted P i true
    have := weighted P i false
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
