import MettapediaFourColor.StraightPolePaidAt

/-!
# A joint deficit of at least seventy-two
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

include geo in
theorem paid_total (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
    (cov : Covered G) (thin : Sparse G) (free : NoTriangle G)
    (noGap : ∀ {v p y q}, 7 ≤ G.degree v →
      G.Adj v p → G.Adj v y → G.Adj v q → G.Adj y p → G.Adj y q →
      p ≠ q → G.degree p = 5 → G.degree y = 6 → G.degree q = 5 → False)
    (lone : ∀ v, 7 ≤ G.degree v → G.degree v < (rim_fives G v).card + 6 → ¬Touch G v)
    (bad : ∀ x, ¬FitsRim R x) (noHot : ∀ v, ¬HotRim R v) : 72 ≤ deficit G := by
  have a : 6 * (holes G).card ≤ ∑ v ∈ LargeFaces G, outlay G v := six_payments geo cov free
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v m =>
    paid_at geo cov thin free (Finset.mem_filter.mp m).2
      (noGap (Finset.mem_filter.mp m).2) (lone _ (Finset.mem_filter.mp m).2) bad (noHot v)
  have r := rim_or_hole (G := G)
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← places] at b
  unfold deficit
  omega


def middleDegrees (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter fun v => 8 ≤ G.degree v ∧ G.degree v ≤ 14 ∧ ¬Touch G v

theorem deficit_bound : deficit G ≤ 8 * (middleDegrees G).card := by
  unfold deficit middleDegrees
  rw [Nat.mul_comm,← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  unfold charge rate
  split_ifs <;> first | omega | (simp_all; omega)

theorem eight_middle (small : (middleDegrees G).card ≤ 8) : deficit G < 72 := by
  have := deficit_bound (G := G)
  omega

end
end FourColor.Augment.Local.Straight.Surround
