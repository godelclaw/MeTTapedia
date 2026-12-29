import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingScore

/-!
# Charge each edge to either endpoint in the conflict score
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad ConflictHybrid
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x z : Bits I} {w : Word I} {owner : I → J}

theorem adjacent (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ right side, ∑ j ∈ nb G i, f j) ≤
      ∑ j ∈ (right side)ᶜ, 100*f j := by
  let R := right side
  have he (j : I) : (∑ i ∈ R, if G i j then f j else 0) ≤
      if j ∉ R then 100*f j else 0 := by
    by_cases hj : j ∈ R
    · rw [ite_eq_right (not_not.mpr hj)]
      refine le_of_eq (sum_eq_zero (fun i hi => ite_eq_right ?_))
      intro hg
      exact ha _ _ hg ((mem_right.mp hi).trans (mem_right.mp hj).symm)
    rw [ite_eq_left hj,← sum_filter,sum_const,nsmul_eq_mul]
    have hh : (R.filter (fun i => G i j)).card ≤ 100 :=
      (card_le_card (fun i hi => mem_nb.mpr (hs _ _ (mem_filter.mp hi).2))).trans (hd j)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hf j)
  have hl := sum_le_sum (s := univ) (fun j _ => he j)
  have ht : (univ.filter fun j => j ∉ R) = Rᶜ := by ext;simp
  rw [← sum_filter,ht,sum_comm] at hl
  simp only [nb,sum_filter]
  exact hl

theorem toll (a b u v : Bool) :
    hit (a = true)*hit (b = true) - hit (u = true)*hit (v = true) ≤
      hit (a ≠ u) + hit (b ≠ v) := by
  cases a <;> cases b <;> cases u <;> cases v <;> norm_num

theorem score_lip (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (x z : Bits I) :
    score G side x - score G side z ≤ 100 * ∑ i, hit (x i ≠ z i) := by
  let f (i : I) := hit (x i ≠ z i)
  have he (i) (_ : i ∈ right side) :
      hit (x i = true) * (∑ j ∈ nb G i, hit (x j = true)) -
      hit (z i = true) * (∑ j ∈ nb G i, hit (z j = true)) ≤
      100*f i + ∑ j ∈ nb G i, f j := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine (sum_le_sum (fun j _ => toll (x i) (x j) (z i) (z j))).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hd i)
      (hit_nonneg _)) _
  rw [score,score,← sum_sub_distrib]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,mul_sum]
  exact (add_le_add_right (adjacent hs hd ha f (fun _ => hit_nonneg _)) _).trans_eq
    (sum_add_sum_compl _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
