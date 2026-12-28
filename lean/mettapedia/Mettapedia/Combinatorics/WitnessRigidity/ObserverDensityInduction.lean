import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityLayer

/-!
# Summing the capacity inequalities over layers of a price vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}

omit [Fintype I] in
theorem cut_rest {j : I} (s : Finset I) (p : I → ℝ) :
    cut (s.erase j) (rest s p (p j)) = rest s p (p j) := by
  funext i
  by_cases h : i = j
  · simp [cut,rest,h]
  by_cases hi : i ∈ s <;> simp [cut,rest,h,hi]

omit [Fintype I] in
theorem cost_layer {j : I} (hj : j ∈ s) (p ε : I → ℝ) :
    cost s p ε = cost (s.erase j) (rest s p (p j)) ε + p j * ∑ i ∈ s, ε i := by
  rw [cost,cost,sum_erase_eq_sub hj,mul_sum]
  simp only [rest,hj,ite_true,sub_self,zero_mul,sub_zero]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => by simp only [hi,ite_true]; ring

omit [Fintype I] in
theorem sum_layers (h : ∀ t ⊆ s, inside r w t ≤ ∑ i ∈ t, ε i)
    (hp : ∀ i, 0 ≤ p i) : damage r w (cut s p) ≤ cost s p ε := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hne
    · subst s
      simp [damage,low,cut,cost]
    obtain ⟨j,hj,hmin⟩ := exists_min_image s p hne
    have hh := ih (s.erase j) (erase_ssubset hj)
      (fun t ht => h t (ht.trans (erase_subset _ _))) (rest_nonneg hmin)
    rw [cut_rest] at hh
    rw [cost_layer hj,damage_layer r w hp hmin]
    exact add_le_add hh (mul_le_mul_of_nonneg_left (h s (Subset.refl _)) (hp j))

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
