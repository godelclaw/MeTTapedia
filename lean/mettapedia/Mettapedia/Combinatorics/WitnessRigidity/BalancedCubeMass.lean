import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeList

/-!
# Preservation of total mass changes the sharp lower bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {u v w : Table I} {s : Finset (Site I)} {a : ℝ}

theorem mass_test (ht : total v = total w) (s : Finset (Site I)) :
    2 * |∑ z ∈ s, (v z.1 z.2 - w z.1 z.2)| ≤ distance v w := by
  let f (z : Site I) := v z.1 z.2 - w z.1 z.2
  have he : ∑ z, f z = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [f,sum_sub_distrib]
    exact sub_eq_zero.mpr ht
  have h₀ : ∑ z ∈ univ \ s, f z = -(∑ z ∈ s, f z) := by
    rw [← sum_sdiff (subset_univ s)] at he
    exact eq_neg_of_add_eq_zero_left he
  have hh : distance v w = ∑ z, |f z| := (Fintype.sum_prod_type (fun z => |f z|)).symm
  rw [hh,← sum_sdiff (subset_univ s),two_mul]
  have h₁ := abs_sum_le_sum_abs f (univ \ s)
  rw [h₀,abs_neg] at h₁
  exact add_le_add h₁ (abs_sum_le_sum_abs _ _)

theorem weighted (n m d a b : ℝ) (hm : 0 ≤ m) (hn : m ≤ n)
    (h₁ : 2 * (m * (d + a)) ≤ b) (h₂ : -(2 * ((n - m) * d)) ≤ b) :
    2 * m * (n - m) * a ≤ n * b := by
  have hx := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hn)
  have hy := mul_le_mul_of_nonneg_left h₂ hm
  linarith only [hx,hy]

theorem normalized {z : Site I} (hs : s ⊆ cell color z)
    (hu : Fair u) (hw : Fair w) (ht : total (u + a • mark s) = total w) :
    2 * s.card * (size I - s.card) * a ≤ size I * distance (u + a • mark s) w := by
  let S := cell color z
  let d := u z.1 z.2 - w z.1 z.2
  let f (x : Site I) := (u + a • mark s) x.1 x.2 - w x.1 x.2
  have hh : s.card ≤ Fintype.card (Vec I) := (card_le_card hs).trans_eq (cell_size z)
  have h₁ : ∑ x ∈ s, f x = s.card * (d + a) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    simp [f,d,mark,hx,fair_at hu (hs hx),fair_at hw (hs hx)]
    ring
  have h₂ : ∑ x ∈ S \ s, f x = (size I - s.card) * d := by
    have hc : ((S \ s).card : ℝ) = size I - s.card := by
      rw [card_sdiff_of_subset hs,cell_size,Nat.cast_sub hh]
      rfl
    rw [← hc,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
    simp [f,d,mark,hn,fair_at hu hl,fair_at hw hl]
  refine weighted _ _ d _ _ (by positivity) (by unfold size; exact_mod_cast hh) ?_ ?_
  · rw [← h₁]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans (mass_test ht _)
  · rw [← h₂,← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) zero_le_two).trans (mass_test ht _)

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
