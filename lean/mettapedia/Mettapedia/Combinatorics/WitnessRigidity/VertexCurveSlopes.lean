import Mettapedia.Combinatorics.WitnessRigidity.VertexCurvePascal

/-!
# The slopes of consecutive binomial segments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {n k i j : ℕ} {a b x y u v t : ℝ}


def tilt (n k : ℕ) : ℝ := (k : ℝ) / ((n+1-k : ℕ) : ℝ)

theorem tilt_pos (n k : ℕ) : 0 ≤ tilt n k := by unfold tilt; positivity

theorem tilt_mono (hi : i ≤ j) (hj : j ≤ n) : tilt n i ≤ tilt n j := by
  have hn : n+1-j ≤ n+1-i := by omega
  have hp : (0 : ℝ) < ((n+1-j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n+1-j by omega)
  exact div_le_div₀ (by positivity) (by exact_mod_cast hi) hp (by exact_mod_cast hn)

theorem tilt_step (hk : k < n) :
    tilt n (k+1) * (n.choose (k+1) : ℝ) = n.choose k := by
  have hp : (0 : ℝ) < ((n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k by omega)
  rw [tilt,Nat.add_sub_add_right,div_mul_eq_mul_div,div_eq_iff hp.ne',mul_comm]
  exact_mod_cast Nat.choose_succ_right_eq n k

theorem linear_piece (hk : k ≤ n) (t u : ℝ) :
    core n k t - core n k u = tilt n k * (mass n k t - mass n k u) := by
  cases k with
  | zero => simp [tilt]
  | succ k =>
    rw [core_succ,core_succ]
    unfold mass
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,← mul_assoc,
      tilt_step hk]

theorem mass_mono (n k : ℕ) (h : t ≤ u) : mass n k t ≤ mass n k u :=
  add_le_add_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _

theorem mass_nonneg (n k : ℕ) (ht : 0 ≤ t) : 0 ≤ mass n k t := by
  unfold mass
  positivity

theorem core_nonneg (n k : ℕ) (ht : 0 ≤ t) : 0 ≤ core n k t := by
  cases k
  · exact le_rfl
  exact mass_nonneg _ _ ht

theorem ordered (hi : i < j) (ht : t ≤ 1) (hu : 0 ≤ u) (n : ℕ) :
    mass n i t ≤ mass n j u := by
  refine le_trans (mass_mono _ _ ht) (le_trans ?_ (mass_mono _ _ hu))
  rw [mass_next]
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [← mass_next n j]
    exact ih.trans (mass_mono _ _ zero_le_one)

theorem core_le (ht : 0 ≤ t) (hu : t ≤ 1) (n k : ℕ) : core n k t ≤ mass n k t := by
  cases k
  · simpa using ht
  exact ordered (Nat.lt_succ_self _) hu ht n

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
