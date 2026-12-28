import MettapediaFourColor.StraightPoleWingRim

/-!
# Combining incoming requests and pentagon votes
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace EndCount
open scoped Classical

include geo in
theorem net_seven (quiet : QuietWings G) (da : G.degree a = 7) :
    3 * received G a + inward G a ≤ 11 + outward G a := by
  obtain ⟨x,ax⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),ax⟩
  have num : G.degree d.fst = 2 + 5 := da
  let w := fun i : Index 2 => decide (G.degree (places R d i) = 5)
  have read : received G a = ∑ i, credited w i := by
    unfold received
    rw [around_sum d num geo.cyclic (fun y => vote G y a)]
    exact Finset.sum_congr rfl fun i _ => vote_on_rim geo d num i
  have enter : inward G a ≤ ∑ i, entering w i := by
    unfold inward
    rw [around_sum d num geo.cyclic (fun y => transfer G y a)]
    exact Finset.sum_le_sum fun i _ => arrivals_le geo d num quiet i
  have leave : ∑ i, leaving w i ≤ outward G a := by
    unfold outward
    rw [around_sum d num geo.cyclic (transfer G a)]
    exact Finset.sum_le_sum fun i _ => departures_ge geo d num i
  have h := seven_allowance w
  unfold allowance at h
  omega

omit [Fintype W] in
theorem no_duplicate (a : W) :
    received G a + inward G a ≤ G.degree a := by
  unfold received inward
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _p ∈ G.neighborFinset a, 1 := by
      apply Finset.sum_le_sum
      intro p _
      unfold transfer
      split
      next h =>
        have far : G.degree p ≠ 5 := by rw [h.1]; decide
        simp [vote,far]
      unfold vote
      split <;> decide
    _ = _ := by simp

/-- Above seven there is enough slack to pay for every incoming request,
with extra slack growing by nine per further unit of degree. -/
def bonus (d : ℕ) := if d ≤ 7 then 0 else 1 + 9 * (d - 8)

include geo in
theorem net_large (quiet : QuietWings G) (large : 7 ≤ G.degree a) :
    2 + bonus (G.degree a) + 2 * inward G a ≤ 3 * toll G a + 2 * outward G a := by
  have t := toll_value geo large
  have c := (capacity geo large).1
  unfold bonus
  split
  next h =>
    have := net_seven geo quiet (show G.degree a = 7 by omega)
    omega
  have v := receive_bound geo a
  have w := no_duplicate (G := G) a
  omega

end EndCount

end
end FourColor.Augment.Local.Straight.Surround
