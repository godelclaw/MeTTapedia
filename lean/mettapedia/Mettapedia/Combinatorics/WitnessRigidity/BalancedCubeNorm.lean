import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeAtom

/-!
# Two simultaneous stability estimates for one expansion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {k : ℕ} {d : Vertex I → I}
    {T : Vertex I → Finset (Vec I)}

def energy (d : Vertex I → I) (f : Vec I → ℝ) := ∑ z, |delta d f z|

theorem Expansion.linear (h : Expansion k d T) (f : Vec I → ℝ) (x : Vec I) :
    f x - f blank = ∑ z, spike (T z) (delta d f z) x := by
  rw [h.expand]
  apply sum_congr rfl
  intro z _
  by_cases hx : x ∈ T z <;> simp [hx,spike]

theorem Expansion.pinned (h : Expansion k d T) (f : Vec I → ℝ) :
    (∑ x, |f x - f blank|) ≤ k * energy d f := by
  let g (z : Vertex I) := spike (T z) (delta d f z)
  have he (x : Vec I) : |f x - f blank| ≤ ∑ z, |g z x| := by
    rw [h.linear]
    exact abs_sum_le_sum_abs (fun z => g z x) _
  refine (sum_le_sum (s := univ) (fun x _ => he x)).trans ?_
  rw [sum_comm,energy,mul_sum]
  apply sum_le_sum
  intro z _
  rw [show (∑ x, |g z x|) = _ from spike_cost _ _]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.bound z) (abs_nonneg _)

theorem Expansion.center (h : Expansion k d T) (f : Vec I → ℝ) (x : Vec I) :
    f x - avg f = ∑ z, centered (T z) (delta d f z) x := by
  let g (z : Vertex I) := spike (T z) (delta d f z)
  have he (y : Vec I) : f y - f blank = ∑ z, g z y := h.linear f y
  have hh : avg f - f blank = (∑ y, (f y - f blank)) / size I := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_div,avg]
    exact congrArg (_ - ·) (mul_div_cancel_left₀ (f blank) (size_pos I).ne').symm
  rw [show f x - avg f = f x - f blank - (avg f - f blank) by ring,he x,hh]
  simp_rw [he]
  rw [sum_comm (f := fun y z => g z y),div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  simp only [centered,div_eq_mul_inv,g,size]

theorem Expansion.mean (h : Expansion k d T) (hk : 2 * k ≤ Fintype.card (Vec I))
    (f : Vec I → ℝ) :
    size I * (∑ x, |f x - avg f|) ≤ 2 * k * (size I - k) * energy d f := by
  let g (z : Vertex I) := centered (T z) (delta d f z)
  have he (x : Vec I) : |f x - avg f| ≤ ∑ z, |g z x| := by
    rw [h.center]
    exact abs_sum_le_sum_abs _ _
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun x _ => he x))
    (size_pos I).le).trans ?_
  rw [sum_comm,mul_sum,energy,mul_sum]
  apply sum_le_sum
  intro z _
  unfold g size
  rw [centered_cost]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hb : ((T z).card : ℝ) ≤ k := by exact_mod_cast h.bound z
  have hn : (2 : ℝ) * k ≤ Fintype.card (Vec I) := by exact_mod_cast hk
  nlinarith [mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ (Fintype.card (Vec I) : ℝ) - k - (T z).card by linarith)]

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
