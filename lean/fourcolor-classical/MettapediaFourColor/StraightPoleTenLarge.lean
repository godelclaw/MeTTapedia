import MettapediaFourColor.StraightPoleLowExposure

/-!
# At least ten large vertices in any remaining obstruction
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

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open EndCount

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h noTurn quiet

theorem upper (high : 7 ≤ G.degree a) :
    bill G a ≤ 88 * (G.degree a : ℤ) - 412 := by
  have large := coarse_bill geo h high
  by_cases seven : G.degree a = 7
  · have := seven_net geo h noTurn quiet seven
    omega
  by_cases eight : G.degree a = 8
  · by_cases two : 2 ≤ largeDegree G a
    · omega
    have := eight_net_marked geo h high eight (mt joint_iff.mpr two)
    omega
  by_cases nine : G.degree a = 9
  · by_cases one : 0 < largeDegree G a
    · omega
    have := nine_net_alone geo h high nine (mt large_iff.mpr one)
    omega
  omega

theorem vertex (v : W) :
    net G v + (if G.degree v = 5 then 88 else 0) ≤
      if 7 ≤ G.degree v then 88 * (G.degree v : ℤ) - 412 -
        6 * (inward G v : ℤ) + 6 * (outward G v : ℤ) else 0 := by
  by_cases high : 7 ≤ G.degree v
  · have b := upper geo h noTurn quiet high
    unfold bill at b
    split_ifs <;> omega
  have := low_net geo h (v := v) (by omega)
  have := geo.minimum_degree v
  split_ifs <;> omega

/-- After directed transfers the ceiling is 116. Euler requires
1056 units, twelve more than nine large vertices could accept. -/
theorem ten_large : 10 ≤ (LargeFaces G).card := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun v _ => vertex geo h noTurn quiet v
  rw [Finset.sum_add_distrib,net_zero,zero_add,← Finset.sum_filter,← Finset.sum_filter] at t
  change (∑ _v ∈ Fives G, (88 : ℤ)) ≤ ∑ v ∈ LargeFaces G, _ at t
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum,conserved quiet,← dirs] at t
  have := h.balance
  omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
