import Mettapedia.Combinatorics.WitnessRigidity.ColourBiasMass

/-!
# The price of avoiding one colour and contraction along two consecutive edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourBias
open Finset DynamicCover Profile
open scoped Classical

variable {V Ω : Type*}

variable [Fintype V] {P Q : Family V} {v u : V} {e : ℝ}

theorem pin_pos (P : Family V) (v : V) (i : Colour) : 0 ≤ pin P v i := pos _
theorem avoid_pos (P : Family V) (v : V) (i : Colour) : 0 ≤ avoid P v i := pos _

theorem avoid_le (P : Family V) (v : V) (i : Colour) : avoid P v i ≤ mass P :=
  (le_add_of_nonneg_left (pin_pos P v i)).trans_eq (split P v i)

theorem avoid_sum (P : Family V) (v : V) : ∑ i, avoid P v i = 2 * mass P := by
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => split P v i)
  rw [sum_add_distrib,partition,sum_const,card_univ,nsmul_eq_mul] at eq
  norm_num at eq
  linarith

theorem same {a : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) : Near e a a :=
  (Near.refl a).weaken ha ha he

theorem Bias.avoidance (h : Bias e (pin P v)) (he : 0 ≤ e) :
    Bias e (ColourBias.avoid P v) := by
  intro i j
  by_cases eq : i = j
  · subst j; exact same (avoid_pos _ _ _) he
  have z := pair P v eq
  have hi := split P v i
  have hj := split P v j
  have d := h j i
  unfold Near at *
  linarith only [hi,hj,d,mul_le_mul_of_nonneg_left
    (show pin P v j + pin P v i ≤ ColourBias.avoid P v i + ColourBias.avoid P v j by
      linarith) he]

theorem Bias.two (h : Bias e (pin Q u)) (he : 0 ≤ e)
    (link : ∀ i, 3 * pin P v i = avoid Q u i) :
    Bias (e/3) (avoid P v) := by
  have eq : 3 * mass P = 2 * mass Q := by
    rw [← partition P v,mul_sum,← avoid_sum Q u]
    exact sum_congr rfl fun i _ => link i
  have at_i (i) : 3 * avoid P v i = mass Q + pin Q u i := by
    linarith only [split P v i,split Q u i,link i,eq]
  intro i j
  by_cases ne : i = j
  · subst j; exact same (avoid_pos _ _ _) (by positivity)
  apply Near.cancel (c := 3) _ (by norm_num)
  rw [at_i,at_i]
  exact (h i j).third he (pair Q u ne)

theorem bound (h : Bias e (avoid P v)) (he : 0 ≤ e) (i : Colour) :
    avoid P v i ≤ (2/3*(1+2*e)) * mass P := by
  have side (j : Colour) : avoid P v i - avoid P v j ≤ e * (mass P + mass P) :=
    (h i j).trans (mul_le_mul_of_nonneg_left
      (add_le_add (avoid_le P v i) (avoid_le P v j)) he)
  have both := sum_le_sum (s := univ.erase i) (fun j _ => side j)
  rw [sum_sub_distrib,sum_const,sum_const,card_erase_of_mem (mem_univ i)] at both
  norm_num at both
  rw [avoid_sum] at both
  linarith only [both]

end Mettapedia.Combinatorics.WitnessRigidity.ColourBias
