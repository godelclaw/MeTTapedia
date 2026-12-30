import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthCertificate

/-!
# Tradeoff between shared term count and top fan-in
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} [Fintype I] [Fintype W] [Fintype K]
variable {s : Pins I} {T : W → Pins I} {C : K → Finset W}
variable {α η ε a b c r m k : ℝ}

/-- Every distinct bottom term is charged at most once.
The parameter k can be any upper bound on the number of middle gates. -/
theorem fan_in [Nonempty I] (hg : Computes T C ε η)
    (he : 0 ≤ ε) (hh : 0 < η) (hα : 0 < α) (hα' : α < η)
    (hη : η < 1) (hk : (Fintype.card K:ℝ) ≤ k) :
    ε*Fintype.card I*log (1/(1-α)) <
      k*log (1+(η/(η-α))*Fintype.card W/k) := by
  obtain ⟨hK,hW⟩ := nonempty hg he hh.le
  have hk' : 0 < k := lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos) hk
  have ha := (one_lt_div (by linarith : 0 < 1-α)).mpr (by linarith : 1-α < 1)
  have hc : 0 < η/(η-α) := div_pos hh (sub_pos.mpr hα')
  have hp : Tariff α 0 (1/(1-α)) 1 := by
    refine ⟨hα.le,le_rfl,by linarith,ha.le,le_rfl,?_,by linarith⟩
    rw [add_zero,sub_zero,mul_one,mul_one_div,div_self (by linarith)]
  have he' : η+η/(η-α)*α ≤ η/(η-α)*η := by
    have := sub_pos.mpr hα'
    field_simp
    ring_nf
    exact le_rfl
  obtain ⟨s,hs,hz,hb⟩ := freeze_zero hp hc hh he' T
  obtain ⟨S,hd,hl,hw⟩ := certificate hg hs hz
  have hs' : ∑ y ∈ S, (1/(1-α))^(width s (T y)) ≤ η/(η-α)*Fintype.card W := by
    refine le_trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun y _ _ => price_nonneg hp.pos hp.cost s (T y)))) hb
    exact sum_le_sum fun y hy => by rw [price_live (hl y hy),one_pow,mul_one]
  exact (mul_lt_mul_of_pos_right hw (log_pos ha)).trans_le
    (padded_sum S _ ha (by positivity) hk' (le_trans (by exact_mod_cast hd) hk) hs')

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
