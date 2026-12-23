import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairBound

/-!
# Each feasible solution has a dominating point on the segment and the largest is unique
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
theorem large (hn : 0 < n) : (6:ℝ) < denom n := by
  have hh : 6 < denom 1 := by decide
  exact_mod_cast hh.trans_le (denom_strict.monotone hn)

theorem increasing (hn : 0 < n) : StrictMono (amount n) := by
  intro t u he
  unfold amount
  linarith [mul_pos (sub_pos.mpr (large hn)) (sub_pos.mpr he)]

theorem dominates (hn : 0 < n) (h : Valid r s a) :
    ∃ t, 0 ≤ t ∧ t ≤ step n ∧ a ≤ amount n t ∧ r ≤ keep n false t ∧ s ≤ keep n true t := by
  obtain ⟨t,he⟩ := kernel.mp h.agree
  obtain ⟨hl,hu⟩ := limits hn h he
  have hr : r ≤ keep n false t := fun z => (covers h he z).1
  refine ⟨t,hl,hu,?_,hr,fun z => (covers h he z).2⟩
  rw [← h.total₁,← keep_sum n false]
  exact sum_le_sum fun z _ => hr z

theorem equal_of_sum {X : Type*} [Fintype X] {p q : X → ℝ} (h : p ≤ q)
    (he : ∑ x, p x = ∑ x, q x) : p = q := by
  funext x
  have hh : ∑ z, (q z - p z) = 0 := by rw [sum_sub_distrib,he,sub_self]
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun z _ => sub_nonneg.mpr (h z))).mp hh x (mem_univ _))).symm

theorem optimum (hn : 0 < n) (h : Valid r s a) : a ≤ amount n (step n) ∧
    (a = amount n (step n) ↔ r = keep n false (step n) ∧ s = keep n true (step n)) := by
  obtain ⟨t,_,ht,ha,hr,hs⟩ := dominates hn h
  refine ⟨ha.trans ((increasing hn).monotone ht),?_⟩
  constructor
  · intro he
    have hh := ht.eq_or_lt.resolve_right (fun hl => (increasing hn hl).not_ge (he ▸ ha))
    subst t
    exact ⟨equal_of_sum hr (by rw [h.total₁,he,keep_sum]),
      equal_of_sum hs (by rw [h.total₂,he,keep_sum])⟩
  rintro ⟨hr',_⟩
  rw [← h.total₁,hr',keep_sum]

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
