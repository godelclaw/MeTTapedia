import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockEnvelope

/-!
# Exponential moments at a vertex of degree one hundred
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n k : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x : Bits I}

def ones (S : Finset I) := count (fun u : Bool => u = true) S

theorem bit_mean (f : Bool → ℝ) : (𝔼 b, f b) = (f false + f true)/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  simp [add_comm]

theorem moment (S : Finset I) (t : ℝ) :
    (𝔼 x : Bits I, t^ones S x) = ((1+t)/2)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [ones,FiniteCoupling.count]
  | @insert i S hi ih =>
    rw [← ReadProduct.refresh (fun x : Bits I => t^ones (insert i S) x) i]
    have he (x : Bits I) : (𝔼 b, t^ones (insert i S) (Function.update x i b)) =
        ((1+t)/2)*t^ones S x := by
      rw [bit_mean]
      simp only [ones,count_step hi]
      norm_num
      rw [pow_add,pow_one]
      ring
    simp_rw [he]
    rw [← mul_expect,ih,card_insert_of_notMem hi,pow_succ']

def star (S : Finset I) (x : Bits I) := (1+(7/8:ℝ)^ones S x)/2

omit [Fintype I] in
theorem star_pos (S : Finset I) (x : Bits I) : 0 < star S x := by
  unfold star
  positivity

theorem star_cost (h : S.card = 100) :
    (𝔼 x : Bits I, (star S x)^100) ≤ (2:ℝ)^9/2^100 := by
  simp only [star,div_pow _ (2:ℝ) 100,← expect_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := expect_le_expect (s := univ) (fun x : Bits I => fun _ => envelope (ones S x))
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,moment,h] at he
  exact he.trans (by norm_num)

def fee (S : Finset I) (x : Bits I) := 100 * log (star S x)

theorem fee_le (h : S.card = 100) : free (fee S) ≤ -91 * log 2 := by
  apply exp_le_exp.mp
  rw [exp_free,show (-91:ℝ)*log 2 = 9*log 2 - 100*log 2 by ring,exp_sub]
  have he (z : ℝ) (hz : 0 < z) : exp (100 * log z) = z^100 := by
    rw [show (100:ℝ) = (↑(100:ℕ)) by norm_num,Real.exp_nat_mul,Real.exp_log hz]
  have hu : exp (9 * log 2) = 2^9 := by
    rw [show (9:ℝ) = (↑(9:ℕ)) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  simp_rw [fee,he _ (star_pos _ _),hu,he 2 (by norm_num)]
  exact star_cost h

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
