import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthPadding

/-!
# A high accepting completion with controlled total width price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} [Fintype I] [Fintype W] [Fintype K]
variable {s : Pins I} {T : W → Pins I} {C : K → Finset W}
variable {α η ε a b c r m k : ℝ}

variable [DecidableEq I]

theorem mean_zeros (hp : Tariff α 0 a 1) :
    mean (random I (pins α 0)) (fun s => (zeros s:ℝ)) = Fintype.card I * α := by
  have hh (i : I) : mean (random I (pins α 0)) (fun s => hit (s i = some false)) = α := by
    rw [random,site_mean (ν := fun _ => pins α 0) (fun _ =>
      pins_law hp.left hp.right hp.sum) i (fun b => hit (b = some false))]
    simp [mean,pins,Fintype.sum_option]
  simp only [zeros,level_count,mean_sum,hh,sum_const,card_univ,nsmul_eq_mul]

theorem freeze_zero [Nonempty I] [Nonempty W] (hp : Tariff α 0 a 1)
    (hc : 0 < c) (he : 0 < η) (ht : η+c*α ≤ c*η) (T : W → Pins I) :
    ∃ s, (∀ i, s i ≠ some true) ∧ (zeros s:ℝ) ≤ η*Fintype.card I ∧
      bill a 1 T s ≤ c*Fintype.card W := by
  let n := (Fintype.card I:ℝ)
  let m := (Fintype.card W:ℝ)
  let f (s : Pins I) := η*n*bill a 1 T s + c*m*zeros s
  have hn : 0 < n := by unfold n;exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by unfold m;exact_mod_cast Fintype.card_pos
  obtain ⟨s,hz,hs⟩ := mean_exists hp.law f
  have hu : f s ≤ η*n*(c*m) := by
    apply hs.trans
    unfold f
    rw [mean_add,mean_smul,mean_smul,mean_zeros hp]
    have hb : mean (random I (pins α 0)) (bill a 1 T) ≤ m := hp.total T
    change η*n*_ + c*m*(n*α) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hb (mul_pos he hn).le,
      mul_le_mul_of_nonneg_right ht (mul_pos hn hm).le]
  refine ⟨s,?_,?_,?_⟩
  · intro i hi
    apply hz
    unfold random product
    exact prod_eq_zero (mem_univ i) (by simp [hi,pins])
  · apply le_of_mul_le_mul_left _ (mul_pos hc hm)
    change c*m*_ ≤ c*m*(η*n)
    unfold f at hu
    linarith only [hu,mul_nonneg (mul_pos he hn).le (bill_nonneg hp.pos hp.cost T s)]
  apply le_of_mul_le_mul_left _ (mul_pos he hn)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ c*m*zeros s)).trans hu

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
