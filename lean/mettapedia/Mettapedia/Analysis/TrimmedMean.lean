import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coordinate trimming with a common set of inliers

Delete the same number of low and high readings in each coordinate.
The retained subsets can differ. The Euclidean error is bounded by the
sum of all inlier distances divided by the number of retained readings.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.Analysis.TrimmedMean

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

private lemma upper (f : ι → ℝ) (M U S : Finset ι)
    (hu : Disjoint M U) (hc : Fintype.card ι ≤ S.card + U.card)
    (hle : ∀ i ∈ M, ∀ j ∈ U, f i ≤ f j) :
    ∑ i ∈ M, f i ≤ ∑ i ∈ S, |f i| := by
  let L := M \ S
  let H := U ∩ S
  have hh : L.card ≤ H.card := by
    have hg : Disjoint L (U \ S) := hu.mono sdiff_subset sdiff_subset
    have he : L ∪ (U \ S) ⊆ univ \ S :=
      union_subset (sdiff_subset_sdiff (subset_univ M) (Subset.refl _))
        (sdiff_subset_sdiff (subset_univ U) (Subset.refl _))
    have hx := card_le_card he
    rw [card_union_of_disjoint hg, card_sdiff_of_subset (subset_univ S),card_univ] at hx
    have hy : (U \ S).card + H.card = U.card := card_sdiff_add_card_inter _ _
    omega
  have hL : ∑ i ∈ L, f i ≤ ∑ i ∈ H, |f i| := by
    rcases L.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      exact sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨i,hi,hm⟩ := exists_max_image L f h
    calc
      _ ≤ ∑ _ ∈ L, max (f i) 0 :=
        sum_le_sum fun j hj => (hm j hj).trans (le_max_left _ _)
      _ ≤ ∑ _ ∈ H, max (f i) 0 := by
        rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (le_max_right _ _)
      _ ≤ _ := sum_le_sum fun j hj => max_le ((hle i (mem_sdiff.mp hi).1
        j (mem_inter.mp hj).1).trans (le_abs_self _)) (abs_nonneg _)
  have he : (M ∩ S) ∪ H ⊆ S := union_subset inter_subset_right inter_subset_right
  have hg : Disjoint (M ∩ S) H := hu.mono inter_subset_left inter_subset_left
  rw [← sum_inter_add_sum_sdiff M S f]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i => |f i|) he
    (fun _ _ _ => abs_nonneg _))
  rw [sum_union hg]
  exact add_le_add (sum_le_sum fun _ _ => le_abs_self _) hL

/-- Only the orders at the two cuts are needed. Ties can be assigned either way. -/
theorem scalar (f : ι → ℝ) (M L U S : Finset ι) (x : ℝ)
    (hl : Disjoint M L) (hu : Disjoint M U)
    (hcl : Fintype.card ι ≤ S.card + L.card) (hcu : Fintype.card ι ≤ S.card + U.card)
    (hlo : ∀ i ∈ M, ∀ j ∈ L, f j ≤ f i) (hhi : ∀ i ∈ M, ∀ j ∈ U, f i ≤ f j) :
    |(∑ i ∈ M, f i) - M.card*x| ≤ ∑ i ∈ S, |f i - x| := by
  have h := upper (fun i => f i - x) M U S hu hcu
    (fun i hi j hj => (sub_le_sub_iff_right x).mpr (hhi i hi j hj))
  have h' := upper (fun i => x - f i) M L S hl hcl
    (fun i hi j hj => sub_le_sub_left (hlo i hi j hj) x)
  simp_rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h h'
  simp_rw [abs_sub_comm x] at h'
  exact abs_le.mpr ⟨by linarith,h⟩


variable [Fintype J]

def mean (f : ι → EuclideanSpace ℝ J) (M : J → Finset ι) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j => (∑ i ∈ M j, f i j) / (M j).card

theorem error (f : ι → EuclideanSpace ℝ J) (M L U : J → Finset ι)
    (S : Finset ι) (x : EuclideanSpace ℝ J) {m : ℕ} (hm : 0 < m)
    (hM : ∀ j, (M j).card = m)
    (hl : ∀ j, Disjoint (M j) (L j)) (hu : ∀ j, Disjoint (M j) (U j))
    (hcl : ∀ j, Fintype.card ι ≤ S.card + (L j).card)
    (hcu : ∀ j, Fintype.card ι ≤ S.card + (U j).card)
    (hlo : ∀ j, ∀ i ∈ M j, ∀ k ∈ L j, f k j ≤ f i j)
    (hhi : ∀ j, ∀ i ∈ M j, ∀ k ∈ U j, f i j ≤ f k j) :
    ‖mean f M - x‖ ≤ (∑ i ∈ S, ‖f i - x‖) / m := by
  let g (i : ι) : EuclideanSpace ℝ J := WithLp.toLp 2 fun j => |f i j - x j|
  have hg (i) : ‖g i‖ = ‖f i - x‖ := by
    simp [PiLp.norm_eq_of_L2, g]
  have hsum (A : Finset ι) (j : J) : (∑ i ∈ A, g i) j = ∑ i ∈ A, |f i j - x j| := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
        rw [sum_insert ha, sum_insert ha, PiLp.add_apply,ih]
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hp, mul_comm]
  have hbound : ‖(m:ℝ) • (mean f M - x)‖ ≤ ‖∑ i ∈ S, g i‖ := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [hsum, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    change |(m:ℝ)*((∑ i ∈ M j, f i j) / (M j).card - x j)| ≤ _
    rw [hM j,mul_sub,mul_div_cancel₀ _ hp.ne']
    have h := scalar (fun i => f i j) (M j) (L j) (U j) S (x j)
      (hl j) (hu j) (hcl j) (hcu j) (hlo j) (hhi j)
    rw [hM j] at h
    exact h.trans (le_abs_self _)
  rw [norm_smul,Real.norm_of_nonneg hp.le] at hbound
  exact hbound.trans ((norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => hg i))

end Mettapedia.Analysis.TrimmedMean
