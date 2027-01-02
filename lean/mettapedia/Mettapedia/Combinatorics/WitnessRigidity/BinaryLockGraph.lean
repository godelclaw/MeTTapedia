import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockProduct

/-!
# A partition function estimate using only full degree centers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad Concentration
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n k : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x : Bits I}

def weight (G : I → I → Prop) (side : I → Bool) (x : Bits I) :=
  exp (score G side x * log (7/8))

theorem eval (G : I → I → Prop) (side : I → Bool) (x : Bits I) :
    weight G side x = ∏ i ∈ right side, term G i x := by
  rw [weight,score,sum_mul,exp_sum]
  apply prod_congr rfl
  intro i _
  rw [← count_real (fun u : Bool => u = true)]
  cases hx : x i
  · simp [hx,term]
  simp only [hx,term,ite_true,ones]
  simp [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 7/8)]

theorem drop (ht : T ⊆ right side) (G : I → I → Prop) (x : Bits I) :
    weight G side x ≤ ∏ i ∈ T, term G i x := by
  rw [eval,← prod_sdiff ht]
  apply mul_le_of_le_one_left
  · apply prod_nonneg
    intro i _
    unfold term
    split <;> positivity
  apply prod_le_one₀
  · intro i _
    unfold term
    split <;> positivity
  intro i _
  unfold term
  split
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  exact le_rfl

theorem bound (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (ht : T ⊆ right side) (hf : ∀ j ∈ T, (nb G j).card = 100) :
    (∑ x, weight G side x) ≤
      exp ((Fintype.card I - (91:ℝ)/100*T.card)*log 2) := by
  have he := expect_le_expect (s := univ) (fun x _ => drop ht G x)
  have hh := average ha ht (fun _ => 1) (by simp)
  simp only [mul_one] at hh
  have hu := (he.trans_eq hh).trans (full_mean hs hd hf)
  have hp : 0 < Fintype.card (Bits I) := Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by exact_mod_cast hp)] at hu
  apply hu.trans
  rw [show (Fintype.card (Bits I) : ℝ) = exp (Fintype.card I * log 2) by
    rw [exp_nat_mul,exp_log (by norm_num)];simp [Bits]]
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
