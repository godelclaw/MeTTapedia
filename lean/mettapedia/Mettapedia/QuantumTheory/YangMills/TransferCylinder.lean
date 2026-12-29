import Mettapedia.Analysis.ThermalTilt
import Mettapedia.QuantumTheory.YangMills.TransferRotation

/-!
# Momentum fluctuations in the two cuts of a thermal cylinder

For the long direction a direct half-period bound controls the square of
the momentum in units of inverse period. After exchanging time with a
short direction the second rapidity derivative is the same. The cost of
transferring the bound is linear in a log heat sum and the difference
of the vacuum energies in the two units. This allows different aspect
ratios without a squared loss on the shorter cut.
-/

set_option autoImplicit false
noncomputable section
open Real Mettapedia.Analysis

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum.Section

variable {ι κ : Type*} (X : Section ι)

/-- Thermal weights, normalized to cancel a constant energy shift. -/
def population (t : ℝ) (i : ι) := exp (-t*X.energy i) / X.total t

theorem population_pos {t : ℝ} (ht : 0 < t) (i : ι) : 0 < X.population t i :=
  div_pos (exp_pos _) (X.total_pos ht)

theorem population_sum {t : ℝ} (ht : 0 < t) : HasSum (X.population t) 1 := by
  have h := (X.finite t ht).hasSum.div_const (X.total t)
  change HasSum (X.population t) (X.total t / X.total t) at h
  rwa [div_self (X.total_pos ht).ne'] at h

theorem population_half {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => X.population t i * exp (t * X.energy i / 2))
      (X.total (t/2) / X.total t) := by
  have h := (X.finite (t/2) (by positivity)).hasSum.div_const (X.total t)
  refine h.congr_fun fun i => ?_
  rw [population, div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

theorem population_weight (t : ℝ) (i : ι) :
    X.population t i = X.weight t i / X.logTime t 0 := by
  have h (j : ι) : X.weight t j = exp (-t*X.energy j) * exp (-t*X.offset) := by
    rw [weight,scaledEnergy, neg_mul,neg_mul, ← exp_add]
    congr 1
    ring
  simp only [population,logTime_value,h,tsum_mul_right]
  exact (mul_div_mul_right _ _ (exp_pos _).ne').symm

/-- Momentum square in the units of the time period. -/
def fluctuation (P : ι → ℝ) (t : ℝ) := ∑' i, X.population t i * (t * P i)^2

/-- The direct estimate uses only the relative energies on the first cut. -/
theorem long_fluctuation {t B : ℝ} (P : ι → ℝ) (ht : 0 < t)
    (hp : ∀ i, |P i| ≤ X.energy i) (hb : X.total (t/2) ≤ exp B) :
    Summable (fun i => X.population t i * (t * P i)^2) ∧
    X.fluctuation P t ≤ 8*B^2 + 32 := by
  have h (i : ι) : X.population t i * exp (|t*P i|/2) ≤
      X.population t i * exp (t * X.energy i / 2) := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp i) ht.le) (by norm_num)))
      (X.population_pos ht i).le
  have hu := X.population_half ht
  have hs := hu.summable.of_nonneg_of_le
    (fun i => mul_nonneg (X.population_pos ht i).le (exp_pos _).le) h
  refine ThermalTilt.half_period (fun i => (X.population_pos ht i).le)
    (X.population_sum ht) hs ((hs.tsum_le_tsum h hu.summable).trans ?_)
  rw [hu.tsum_eq]
  exact (div_le_self (X.total_pos (by positivity)).le (X.total_one ht)).trans hb

/-- The expected energy in period units, including the ground term. -/
def meanCost (t : ℝ) := ∑' i, X.population t i * X.scaledEnergy t i

theorem cost_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => X.population t i * X.scaledEnergy t i) (X.meanCost t) := by
  apply Summable.hasSum
  have h := (X.logTime_derivatives ht).1.neg.div_const (X.logTime t 0)
  refine h.summable.congr fun i => ?_
  rw [X.population_weight]
  ring

theorem cost_lower {t : ℝ} (ht : 0 < t) : t*X.offset ≤ X.meanCost t := by
  have h := (X.population_sum ht).mul_right (t*X.offset)
  rw [one_mul] at h
  refine hasSum_le (fun i => ?_) h (X.cost_sum ht)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (X.nonneg i)) ht.le) (X.population_pos ht i).le

theorem cost_upper {t B : ℝ} (ht : 0 < t) (hb : X.total (t/2) ≤ exp B) :
    X.meanCost t ≤ 2*B + t*X.offset := by
  have h := (X.population_sum ht).mul_right (2*B + t*X.offset - 2)
  have he := (X.population_half ht).mul_right (2 / exp B)
  have hu := hasSum_le (by
    intro i
    have hu := add_one_le_exp (t*X.energy i / 2 - B)
    rw [exp_sub] at hu
    dsimp only [scaledEnergy]
    have hl := mul_le_mul_of_nonneg_left hu (X.population_pos ht i).le
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [hl]) (X.cost_sum ht) (h.add he)
  have hle := (div_le_self (X.total_pos (by positivity : 0 < t/2)).le
    (X.total_one ht)).trans hb
  have hr := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2/exp B)
  rw [mul_div_cancel₀ _ (exp_pos B).ne'] at hr
  linarith

private theorem boost_ratio (Z : Section ι) (p : ι → ℝ) (s : ℝ) (hs : 0 < s)
      (hz : ∀ i, |p i| ≤ Z.energy i) :
      Z.fluctuation p s - Z.meanCost s =
        deriv (deriv (fun ξ => ∑' i, Z.boosted p s ξ i)) 0 / (∑' i, Z.boosted p s 0 i) := by
    have h := ((Z.boost_second p hs hz).div_const (Z.logTime s 0)).add (Z.cost_sum hs)
    have hu : HasSum (fun i => Z.population s i * (s * p i)^2) _ :=
      h.congr_fun (by intro i; rw [population_weight]; ring)
    rw [fluctuation, hu.tsum_eq, add_sub_cancel_right]
    simp [logTime_value,boosted,weight,scaledEnergy]

/-- Equality of the boosted thermal traces determines the difference in
momentum fluctuations in terms of just two first moments. -/
theorem fluctuation_exchange (Y : Section κ) (P : ι → ℝ) (Q : κ → ℝ)
    {t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    (hp : ∀ i, |P i| ≤ X.energy i) (hq : ∀ j, |Q j| ≤ Y.energy j)
    (hc : ∀ ξ, (∑' i, X.boosted P t ξ i) = ∑' j, Y.boosted Q y ξ j) :
    X.fluctuation P t - X.meanCost t = Y.fluctuation Q y - Y.meanCost y := by
  rw [boost_ratio X P t ht hp, boost_ratio Y Q y hy hq, funext hc, hc 0]

/-- The diagonal part of the shift response, multiplied by its period.
The imaginary part selects a time-odd insertion. -/
def shiftResponse (t : ℝ) (P c : ι → ℝ) (A : ι → ι → ℂ) :=
  ∑' i, X.population t i * (t * P i) * c i * (A i i).im

/-- Both cuts have the same four-volume V. The first is charged a
quadratic price in its half-period budget B. The second pays only
a linear price in its own budget C. -/
theorem cylinder (Y : Section κ) (P c : ι → ℝ) (Q d : κ → ℝ)
    (A : ι → ι → ℂ) (A' : κ → κ → ℂ)
    {t y B C K V : ℝ} (ht : 0 < t) (hy : 0 < y)
    (hp : ∀ i, |P i| ≤ X.energy i) (hq : ∀ j, |Q j| ≤ Y.energy j)
    (hc : ∀ ξ, (∑' i, X.boosted P t ξ i) = ∑' j, Y.boosted Q y ξ j)
    (hb : X.total (t/2) ≤ exp B) (hb' : Y.total (y/2) ≤ exp C)
    (hk : 0 ≤ K) (hv : 0 < V)
    (hl : ∀ I : Finset ι, (∑ i ∈ I, X.population t i * c i ^ 2 * ‖A i i‖ ^ 2) ≤ K/V)
    (hs : ∀ I : Finset κ, (∑ j ∈ I, Y.population y j * d j ^ 2 * ‖A' j j‖ ^ 2) ≤ K/V) :
    (X.shiftResponse t P c A + Y.shiftResponse y Q d A')^2 ≤
      (2*K/V) * (16*B^2 + 64 + 2*C + y*Y.offset - t*X.offset) := by
  obtain ⟨hl₁,hl₂⟩ := X.long_fluctuation P ht hp hb
  have hs₁ := (Y.long_fluctuation Q hy hq hb').1
  have h := (ThermalTilt.of_diagonal A _ c _ (fun i => (X.population_pos ht i).le) hl hl₁).2
  have h' := (ThermalTilt.of_diagonal A' _ d _ (fun j => (Y.population_pos hy j).le) hs hs₁).2
  change X.shiftResponse t P c A ^ 2 ≤ X.fluctuation P t * (K/V) at h
  change Y.shiftResponse y Q d A' ^ 2 ≤ Y.fluctuation Q y * (K/V) at h'
  have hu : X.fluctuation P t + Y.fluctuation Q y ≤
      16*B^2 + 64 + 2*C + y*Y.offset - t*X.offset := by
    linarith only [X.fluctuation_exchange Y P Q ht hy hp hq hc, hl₂, X.cost_lower ht,
      Y.cost_upper hy hb']
  have hh := mul_le_mul_of_nonneg_right hu (div_nonneg hk hv.le)
  rw [mul_div_assoc]
  linarith only [h, h', hh,
    sq_nonneg (X.shiftResponse t P c A - Y.shiftResponse y Q d A')]

/-- With t at least y and the smaller side y at least one, a quadratic
thermal bound gives a contribution proportional to y/t + 1/y². -/
theorem aspect_bound {K H B C t y e f R : ℝ} (hy : 1 ≤ y) (ht : y ≤ t)
    (hk : 0 ≤ K) (hh : 1 ≤ H) (hb : |B| ≤ H*y^2) (hc : 2*C + y*f - t*e ≤ H*(t*y))
    (h : R^2 ≤ (2*K/(t*y^3)) * (16*B^2 + 64 + 2*C + y*f - t*e)) :
    R^2 ≤ 160*K*H^2*(y/t) + 2*K*H/y^2 := by
  have hy₀ : 0 < y := by linarith
  have ht₀ := hy₀.trans_le ht
  have h₀ : 1 ≤ H*y^2 := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hy)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h₁
  refine h.trans ((mul_le_mul_of_nonneg_left (show 16*B^2 + 64 + 2*C + y*f - t*e ≤
      80*(H*y^2)^2 + H*(t*y) by linarith only [hc,h₁,one_le_pow₀ (n := 2) h₀])
    (by positivity : 0 ≤ 2*K/(t*y^3))).trans_eq ?_)
  field_simp
  ring

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum.Section
