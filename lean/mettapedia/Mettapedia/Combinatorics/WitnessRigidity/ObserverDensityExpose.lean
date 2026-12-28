import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityShare

/-!
# A strictly positive budget with one tight nonempty set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

def budget (r : E → A → I) (w : E → ℝ) (s : Finset I) (i : I) :=
  if i ∈ s then ∑ e, share r w s e i else (∑ e, w e) + 1

structure Exposes (r : E → A → I) (w : E → ℝ) (s : Finset I) (ε : I → ℝ) : Prop where
  pos : ∀ i, 0 < ε i
  tight : inside r w s = ∑ i ∈ s, ε i
  strict : ∀ t : Finset I, t.Nonempty → t ≠ s → inside r w t < ∑ i ∈ t, ε i

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}
variable {t : Finset I}

omit [Fintype I] [Nonempty A] in
theorem budget_in (r : E → A → I) (w : E → ℝ) (h : t ⊆ s) :
    ∑ i ∈ t, budget r w s i = ∑ e, ∑ i ∈ t, share r w s e i := by
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i hi
  simp [budget,h hi]

omit [Fintype I] [Nonempty A] in
theorem budget_pos (hw : ∀ e, 0 ≤ w e) (h : Linked r w s) (i : I) :
    0 < budget r w s i := by
  unfold budget
  split
  next hi =>
    obtain ⟨e,he,hb,a,ha⟩ := h.vertex hi
    rw [← ha]
    exact lt_of_lt_of_le (share_pos he hb a)
      (single_le_sum (fun f _ => share_nn r hw s f (r e a)) (mem_univ e))
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => hw _) one_pos

omit [Fintype I] in
theorem exposed (hw : ∀ e, 0 ≤ w e) (h : Linked r w s) : Exposes r w s (budget r w s) := by
  refine ⟨budget_pos hw h,?_,?_⟩
  · rw [budget_in r w (Subset.refl s)]
    exact sum_congr rfl fun e _ => (share_total _ _ _ e).symm
  intro t ht hn
  by_cases hs : t ⊆ s
  · rw [budget_in r w hs,inside]
    apply sum_lt_sum (fun e _ => share_bound r hw hs e)
    obtain ⟨e,he,hb,⟨a,ha⟩,⟨b,hb'⟩⟩ := h.2 t ⟨hs,fun hh => hn (Subset.antisymm hs hh)⟩ ht
    refine ⟨e,mem_univ _,?_⟩
    have hg : ¬∀ a, r e a ∈ t := fun ht' => hb' (ht' b)
    rw [ite_eq_right hg]
    exact lt_of_lt_of_le (share_pos he hb a)
      (single_le_sum (fun i _ => share_nn r hw s e i) ha)
  obtain ⟨i,hi,his⟩ := not_subset.mp hs
  have hh : inside r w t ≤ ∑ e, w e := by
    apply sum_le_sum
    intro e _
    split <;> simp [hw]
  apply lt_of_lt_of_le _ (single_le_sum (fun j _ => (budget_pos hw h j).le) hi)
  simp [budget,his]
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
