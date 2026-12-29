import Mettapedia.Combinatorics.WitnessRigidity.ServiceMatrix
import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapOptimum

/-!
# Realizing the gap with a pair of three-label filters on 36 singleton rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


def counts (i j : Symbol) := ![![1,1,1],![2,3,10],![3,5,10]] i j

theorem counts_pos : ∀ i j, 0 < counts i j := by decide

theorem count_items : Fintype.card (ServiceMatrix.Item counts) = 36 := by
  simp [ServiceMatrix.Item,Fintype.card_sigma,Fintype.sum_prod_type,Fin.sum_univ_succ,counts]

theorem margins (c : Bool) (x : Symbol) : ServiceMatrix.margin counts c x = 3 * price (c,x) := by
  cases c <;> fin_cases x <;> norm_num [ServiceMatrix.margin,Fin.sum_univ_succ,counts,price]

def physical (M : Rule 3) := picked M (fun _ => ServiceMatrix.margin counts)

theorem physical_mass {M : Rule 3} (h : Separated M) : ∑ x, physical M x = 46656 := by
  have he (c : Bool) : ∑ x, ServiceMatrix.margin counts c x = 36 := by
    cases c <;> norm_num [Fin.sum_univ_succ,margins,price]
  have ht := h.resolves.common (w := fun _ => ServiceMatrix.margin counts) (t := fun _ => 36)
    (fun _ => he)
  rw [Fin.prod_univ_three] at ht
  unfold physical
  convert ht.trans (show (36 : ℚ)*36*36 = 46656 by norm_num) using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

theorem clipped_column (M : Rule 3) (x : Word) :
    min (physical M x) 2268 = 27 * service (M x) x := by
  simp only [physical,picked,Fin.prod_univ_three,margins,service,scoreAt,onTile,gain,
    tile,Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 27)]
  congr 1 <;> ring

theorem deficiency {M : Rule 3} (h : Separated M) :
    excess (physical M) 2268 = 46656 - 27 * ∑ x, service (M x) x := by
  have he (x : Word) : max (physical M x - 2268) 0 =
      physical M x - 27 * service (M x) x := by
    rw [← clipped_column]
    rcases le_total (physical M x) 2268 with e|e
    · rw [max_eq_right (sub_nonpos.mpr e),min_eq_left e,sub_self]
    rw [max_eq_left (sub_nonneg.mpr e),min_eq_right e]
  simp only [excess,he,sum_sub_distrib,physical_mass h,← mul_sum]

theorem row_optimum :
    (ServiceMatrix.valid counts policy ∧ ServiceMatrix.deficit counts policy 2268 11745) ∧
    ∀ M : Rule 3, ServiceMatrix.valid counts M → ¬ServiceMatrix.deficit counts M 2268 11744 := by
  have hp := (policy_sequential (fun _ => 0)).separated
  refine ⟨⟨(ServiceMatrix.valid_iff counts_pos policy).mpr hp,?_⟩,?_⟩
  · rw [ServiceMatrix.deficit_iff hp]
    change excess (physical policy) 2268 ≤ 11745
    rw [deficiency hp,policy_cost]
    norm_num
  intro M hm
  have h := (ServiceMatrix.valid_iff counts_pos M).mp hm
  rw [ServiceMatrix.deficit_iff h]
  change ¬excess (physical M) 2268 ≤ 11744
  rw [deficiency h]
  linarith only [integral_bound h]

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
