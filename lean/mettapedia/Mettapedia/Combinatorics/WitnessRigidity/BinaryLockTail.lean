import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockGraph

/-!
# The contribution from words with more than three eighths of the vertices in marked edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n k : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x : Bits I}

theorem log_cost : -log 2 ≤ 5 * log (7/8) := by
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ ≤ (7/8)^5)
  rw [Real.log_inv,Real.log_pow] at he
  norm_num at he
  exact he

theorem single (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hx : ¬ Allowed G x) :
    (2:ℝ)⁻¹ ^ (RereadGap.conflicts G x).card ≤
      exp (-(27/40)*Fintype.card I*log 2) * weight G side x := by
  let e := (RereadGap.conflicts G x).card
  have he : 3 * Fintype.card I ≤ 4 * e := (lt_of_not_ge hx).le
  have hw : (3:ℝ) * Fintype.card I ≤ 4 * e := by exact_mod_cast he
  have hh : score G side x = (e:ℝ)/2 := by linarith only [score_eq hs ha x]
  have hp := mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hl := mul_le_mul_of_nonneg_left log_cost (Nat.cast_nonneg (α := ℝ) e)
  rw [weight,hh,← exp_add,← exp_log (by positivity : 0 < (2:ℝ)⁻¹),← exp_nat_mul,
    log_inv,exp_le_exp]
  change e * -log 2 ≤ _
  linarith only [hp,hl]

theorem tail (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (ht : T ⊆ right side) (hf : ∀ j ∈ T, (nb G j).card = 100) :
    (∑ x ∈ univ.filter (fun x => ¬ Allowed G x), (2:ℝ)⁻¹ ^ (RereadGap.conflicts G x).card)
      ≤ exp (((13:ℝ)/40*Fintype.card I - 91/100*T.card)*log 2) := by
  have he := sum_le_sum (s := univ.filter (fun x => ¬ Allowed G x))
    (fun x hx => single hs ha (mem_filter.mp hx).2)
  rw [← mul_sum] at he
  have hu := sum_le_sum_of_subset_of_nonneg (filter_subset _ univ)
    (fun x _ _ => (exp_pos _).le : ∀ x ∈ univ, x ∉ univ.filter (fun x => ¬ Allowed G x) →
      0 ≤ weight G side x)
  refine he.trans ((mul_le_mul_of_nonneg_left
    (hu.trans (bound hs hd ha ht hf)) (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  exact congrArg exp (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
