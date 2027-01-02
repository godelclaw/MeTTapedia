import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionMix

/-!
# A design criterion proving optimality among all additive representations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

variable (m : (V → A) → ℕ)

/-- For a fixed column the triangle inequality for mixing anchors is exact. -/
theorem mix_cost (a : V → A) :
    variation (mix m (atom a)) = total m + slope (Fintype.card V) * loadAt m a := by
  apply le_antisymm
  · have hh : variation (mix m (atom a)) ≤
        ∑ d, (m d : ℤ) * variation (anchored d (boundary univ) (atom a)) := by
      unfold variation
      simp only [mix_apply,Finset.sum_apply,Pi.smul_apply]
      simp only [nsmul_eq_mul]
      apply le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      rw [sum_comm]
      apply sum_le_sum
      intro d _
      simp only [mul_sum,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (m d))]
      exact le_rfl
    apply hh.trans
    unfold total loadAt
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro d _
    rw [anchored_cost,mul_add,mul_one,mul_left_comm (m d : ℤ) (slope _)]
  · simpa only [mix_deficit,slope] using (mix_scaled m).column a

theorem certificate [Nonempty V] (d : V → A) {k : ℤ}
    (cap : ∀ a, loadAt m a ≤ k)
    (strict : (k - 1) * (Fintype.card A : ℤ) ^ Fintype.card V <
      total m * (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ)) :
    Best V A (total m) (total m + slope (Fintype.card V) * k) := by
  refine ⟨⟨mix m,mix_scaled m,budget_iff.mpr ?_⟩,fun _ => lower d strict⟩
  intro a
  rw [mix_cost]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (cap a) (slope_nonneg Fintype.card_pos)) _

theorem unit [Nonempty V] [Nontrivial A] (d : V → A) :
    Best V A 1 (2 ^ Fintype.card V - 1) := by
  constructor
  · refine ⟨anchored d _,scaled_anchored (lower_boundary _) d,?_⟩
    intro w
    change variation (project d _ _) ≤ _
    simpa only [boundary_price,card_univ] using upper d (boundary univ) w
  · intro C hC
    have hh : 0 < (Fintype.card A - 1) ^ Fintype.card V :=
      pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) _
    have hl := lower d (k := 1) (by rw [sub_self,zero_mul,one_mul]; exact Nat.cast_pos.mpr hh) hC
    rw [mul_one,slope] at hl
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
