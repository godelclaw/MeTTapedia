import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportVariation

/-!
# How shared atoms and total private cost reduce the saving
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {X Z : Type*} [Fintype X] {p q : X → ℝ} {π : X × X → ℝ}

theorem diagonal_le (f : X → Z) (hp : Law p) (hπ : Joint p q π) :
    cost π (miss f f) + ∑ x, π (x,x) ≤ 1 := by
  rw [← (hπ.law hp).total,cost,mean,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_erase_add _ _ (mem_univ x),← sum_erase_add _ (fun y => π (x,y)) (mem_univ x)]
  simp only [Function.uncurry,miss,ite_true,mul_zero,add_zero]
  apply add_le_add_left
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (hπ.nn _) ((unit_miss f f) x y).2

theorem overlap (hp : Law p) (hq : Law q) :
    ∑ x, |p x - q x| = 2 - 2 * ∑ x, min (p x) (q x) := by
  have he (x) : |p x - q x| = p x + q x - 2 * min (p x) (q x) := by
    rcases le_total (p x) (q x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp_rw [he,sum_sub_distrib,sum_add_distrib,← mul_sum,hp.total,hq.total]
  norm_num

variable {A : Fin 3 → Type*} (f : ∀ i, X → A i)

theorem saving_distance (hp : Law p) (hq : Law q) :
    saving (errors f f) p q ≤ ∑ x, |p x - q x| := by
  obtain ⟨ρ,hρ,hh,hd⟩ := saturate hp hq (miss_triangle (f 0))
  have ht := value_le hp hq hρ (price (errors f f))
  have h₁ := diagonal_le (f 1) hp hρ
  have h₂ := diagonal_le (f 2) hp hρ
  simp only [hd] at h₁ h₂
  rw [saving_formula,Fin.sum_univ_three,overlap hp hq]
  rw [price,cost_total,Fin.sum_univ_three] at ht
  simp only [one_mul,errors] at ht ⊢
  linarith [value_nn hp hq (fun x y => ((unit_miss (f 1) (f 1)) x y).1),
    value_nn hp hq (fun x y => ((unit_miss (f 2) (f 2)) x y).1)]

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
