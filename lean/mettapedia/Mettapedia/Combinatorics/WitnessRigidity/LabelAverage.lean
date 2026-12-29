import Mettapedia.Combinatorics.WitnessRigidity.LabelVariance

/-!
# Joint loss bounds with the ternary boundary included
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L : Type*} [Fintype L] {g : Ω → Y → L} {t : ℕ}

variable [Fintype Ω]

theorem Collisions.large (h : Collisions g) (ht : 2 ≤ t)
    (hq : Fintype.card L = t+1) (S : Finset Y) (hs : 2*(t+1) ≤ S.card) :
    (∑ w, failures g S w) ≤ t^2 * Fintype.card Ω := by
  have hh := sum_le_sum (s := univ) (fun w _ => failures_bound g S w ht hq hs)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,← mul_sum,← mul_sum] at hh
  have hu := hh.trans (Nat.mul_le_mul_left _ (h.bound hq S))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card by omega)
  nlinarith only [hu]

/-- At three labels and five points the integral bucket sizes give a
better estimate than the general quadratic singleton bound. -/
theorem Collisions.five (h : Collisions g) (hq : Fintype.card L = 3)
    (S : Finset Y) (hs : S.card = 5) :
    3 * (∑ w, failures g S w) ≤ 11 * Fintype.card Ω := by
  have hh := sum_le_sum (s := univ) (fun w _ => failures_five g S w hq hs)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
  have hu := h.bound (t := 2) hq S
  rw [hs] at hu
  omega

theorem Collisions.average (h : Collisions g) (ht : 2 ≤ t)
    (hq : Fintype.card L = t+1) (S : Finset Y) :
    (∑ w, failures g S w) ≤ t^2 * Fintype.card Ω := by
  by_cases hs : S.card ≤ t^2
  · have hh := sum_le_sum (s := univ) fun w _ => (failures_le g S w).trans hs
    simpa only [sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card Ω)] using hh
  by_cases hl : 2*(t+1) ≤ S.card
  · exact h.large ht hq S hl
  have he : t = 2 := by
    by_contra hn
    have hh : 3 ≤ t := by omega
    nlinarith
  subst t
  have hh := h.five hq S (by omega)
  omega

variable {K : Type*} [Fintype K]

omit [Fintype Ω] [Fintype L] [Fintype K] in
theorem incomplete {w : Ω} {F : K → Finset Y} {d : Y} :
    ¬ Complete (g w) F d ↔
      ∃ k, d ∈ F k ∧ ∃ a, hits g ((F k).erase d) a w = 0 := by
  rw [complete_iff,fails_iff (g := g)]
  constructor
  · exact fun ⟨⟨k,a⟩,hd,ha⟩ => ⟨k,hd,a,ha⟩
  · exact fun ⟨k,hd,a,ha⟩ => ⟨(k,a),hd,ha⟩

omit [Fintype Ω] [Fintype L] in
theorem incomplete_le (g : Ω → Y → L) (U : Finset Y) (F : K → Finset Y) (w : Ω) :
    (∑ d ∈ U, tick (¬ Complete (g w) F d)) ≤ ∑ k, failures g (F k) w := by
  simp_rw [incomplete (g := g)]
  refine le_trans (sum_le_sum (fun d hd => tick_exists)) ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  have he (d : Y) : tick (d ∈ F k ∧ ∃ a, hits g ((F k).erase d) a w = 0) =
      if d ∈ F k then tick (∃ a, hits g ((F k).erase d) a w = 0) else 0 := by
    by_cases h : d ∈ F k <;> simp [h]
  simp_rw [he]
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hd => (mem_filter.mp hd).2)
    (fun _ _ _ => Nat.zero_le _)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
