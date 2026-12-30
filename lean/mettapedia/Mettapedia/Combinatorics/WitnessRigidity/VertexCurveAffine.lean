import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveSlopes

/-!
# Each binomial segment gives a global affine lower bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {n k i j : ℕ} {a b x y u v t : ℝ}


def intercept (n k j : ℕ) (u : ℝ) :=
  core n j u - tilt n k * mass n j u

theorem advance (hj : j ≤ n) (k : ℕ) (u v : ℝ) :
    intercept n k j u - intercept n k j v =
      (tilt n j - tilt n k) * (mass n j u - mass n j v) := by
  unfold intercept
  linarith only [linear_piece hj u v]

theorem intercept_next (n k j : ℕ) : intercept n k j 1 = intercept n k (j+1) 0 := by
  rw [intercept,mass_next,core_next]
  rfl

theorem descending (hj : j ≤ k) (hk : k ≤ n) (hu : u ≤ v) :
    intercept n k j v ≤ intercept n k j u := by
  rw [← sub_nonpos,advance (hj.trans hk)]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (tilt_mono hj hk))
    (sub_nonneg.mpr (mass_mono _ _ hu))

theorem ascending (hk : k ≤ j) (hj : j ≤ n) (hu : u ≤ v) :
    intercept n k j u ≤ intercept n k j v := by
  rw [← sub_nonneg,advance hj]
  exact mul_nonneg (sub_nonneg.mpr (tilt_mono hk hj)) (sub_nonneg.mpr (mass_mono _ _ hu))

theorem before (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ n) :
    intercept n k j 0 ≤ intercept n k i 0 := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hh := Nat.le_of_succ_le hj
    rw [← intercept_next]
    exact (descending hh hk zero_le_one).trans (ih hh)

theorem after (hi : k ≤ j) (hj : j ≤ n) :
    intercept n k k 0 ≤ intercept n k j 0 := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have hh := Nat.le_of_succ_le hj
    rw [← intercept_next]
    exact (ih hh).trans (ascending h hh zero_le_one)

theorem support (hk : k ≤ n) (hx : On n x y) (t : ℝ) :
    core n k t + tilt n k * (x - mass n k t) ≤ y := by
  obtain ⟨j,hj,u,hu,hv,rfl,rfl⟩ := hx
  have he : intercept n k k t = intercept n k k 0 :=
    sub_eq_zero.mp (by rw [advance hk,sub_self,zero_mul])
  have hl : intercept n k k t ≤ intercept n k j u := by
    rw [he]
    rcases lt_or_ge j k with ha|ha
    · exact (before ha le_rfl hk).trans ((intercept_next _ _ _).ge.trans
        (descending ha.le hk hv))
    exact (after ha hj).trans (ascending ha hj hu)
  unfold intercept at hl
  linarith only [hl]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
