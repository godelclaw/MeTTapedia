import Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceQuadrant

/-!
# A cancelling sum in four half-open quadrants meets two opposite sectors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
open Finset Complex
open scoped Classical

variable {n m : ℕ} {a : Fin n → ℂ} {q : Fin n → Fin n → ℂ} {i j k : Fin n}
  {α β γ z : ℂ}

theorem normalized {s : Finset (Fin n)} {g : Fin n → ℂ}
    (good : ∀ i ∈ s, First (a i)) (hi : i ∈ s) (one : g i = 1)
    (pow : ∀ j ∈ s, g j ^ 4 = 1)
    (zero : ∑ j ∈ s, a j * g j = 0) :
    ∃ j ∈ s, ∃ k ∈ s, g j = -g k := by
  by_contra! h
  have avoid (j) (hj : j ∈ s) : g j ≠ -1 := by rw [← one]; exact h j hj i hi
  by_cases b : ∃ j ∈ s, g j = I
  · obtain ⟨j,hj,e⟩ := b
    have nonneg (k) (hk : k ∈ s) : 0 ≤ (a k * g k).im := by
      have neg : g k ≠ -I := by rw [← e]; exact h k hk j hj
      rcases fourth_cases (pow k hk) with l | l | l | l
      · simpa [l] using (good k hk).2
      · exact (avoid k hk l).elim
      · simpa [l] using (good k hk).1.le
      exact (neg l).elim
    have pos := sum_pos' nonneg ⟨j,hj,by simpa [e] using (good j hj).1⟩
    rw [← im_sum,zero,zero_im] at pos
    exact (lt_irrefl _ pos)
  have nonneg (k) (hk : k ∈ s) : 0 ≤ (a k * g k).re := by
    rcases fourth_cases (pow k hk) with l | l | l | l
    · simpa [l] using (good k hk).1.le
    · exact (avoid k hk l).elim
    · exact (b ⟨k,hk,l⟩).elim
    simpa [l] using (good k hk).2
  have pos := sum_pos' nonneg ⟨i,hi,by simpa [one] using (good i hi).1⟩
  rw [← re_sum,zero,zero_re] at pos
  exact lt_irrefl _ pos

theorem opposite {s : Finset (Fin n)} {f : Fin n → ℂ}
    (good : ∀ i ∈ s, First (a i)) (ne : s.Nonempty)
    (pow : ∀ j ∈ s, f j ^ 4 = 1)
    (zero : ∑ j ∈ s, a j * f j = 0) :
    ∃ j ∈ s, ∃ k ∈ s, j < k ∧ f j = -f k := by
  obtain ⟨i,hi⟩ := ne
  have unit := fourth_nonzero (pow i hi)
  let g (j) := f j / f i
  have gp (j) (hj : j ∈ s) : g j ^ 4 = 1 := by simp [g,div_pow,pow j hj,pow i hi]
  have gz : ∑ j ∈ s, a j * g j = 0 := by
    simp only [g,div_eq_mul_inv,← mul_assoc,← sum_mul,zero,zero_mul]
  obtain ⟨j,hj,k,hk,e⟩ := normalized good hi (div_self unit) gp gz
  have opp : f j = -f k := by
    unfold g at e
    rw [← neg_div] at e
    exact (div_left_inj' unit).mp e
  rcases lt_trichotomy j k with l | rfl | l
  · exact ⟨j,hj,k,hk,l,opp⟩
  · exact (fourth_nonzero (pow j hj) (by linear_combination opp / 2)).elim
  exact ⟨k,hk,j,hj,l,neg_eq_iff_eq_neg.mp opp.symm⟩

end Mettapedia.Combinatorics.WitnessRigidity.PhaseChoice
