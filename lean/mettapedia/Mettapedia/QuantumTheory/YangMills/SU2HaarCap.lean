import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPeak
import Mettapedia.QuantumTheory.YangMills.SU2TemporalMoment

/-!
# An explicit cubic Haar volume bound in quaternion chord distance

A thermal packet at precision four over the squared radius has
at least a quarter of its mass in the cap. The sharp one-link
coefficient bounds its peak. No choice of a logarithm is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2HaarCap

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonBlockIntegration (potential integral_traceScore_zero)
open SU2WilsonBlockIntegration.Thermal (potential_eq scalar continuous_scalar)
open SU2WilsonAveragedKernel (rho rho_pos integral_rho Z Z_pos weight)
open SU2WilsonAveragedHessian (radialMean radialMoment radialZ)
open SU2WilsonAveragedClassical (kernelCorrection)
open SU2WilsonCouplingOrder (coefficient_le_three_halves)
open SU2CenteredBlock.Exterior (peak_bound)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open CenteredTileBound (gap left)

theorem at_one : kernelCorrection 1 ≤ 1 := by
  have hh (v : SU2) : scalar v + 1 ≤ weight 1 1 v := by
    simp only [weight,ContinuousMap.coe_mk,SU2WilsonAveragedKernel.pairing_eq_re,star_one,mul_one,
      ← scalar_eq_quaternion_re,one_mul]
    exact Real.add_one_le_exp _
  have he := integral_mono (integrable_continuous_fun volume
    (continuous_scalar.add continuous_const)) (integrable_continuous_fun _ (weight 1 1).continuous) hh
  have ht : (∫ v : SU2, scalar v) = 0 := by
    simp only [scalar,integral_neg,integral_traceScore_zero,neg_zero]
  simp only [Pi.add_apply] at he
  rw [integral_add (integrable_continuous_fun _ continuous_scalar) (integrable_const _),
    ht,zero_add,integral_const,probReal_univ,one_smul] at he
  exact sub_le_self _ (Real.log_nonneg (show 1 ≤ Z 1 1 from he))

theorem radial (s : ℝ) (v : SU2) :
    rho s 1 v = Real.exp (s * scalar v) / radialZ s 1 := by
  simp only [rho,weight,ContinuousMap.coe_mk,SU2WilsonAveragedKernel.pairing_eq_re,star_one,mul_one,
    ← scalar_eq_quaternion_re,radialZ,one_smul]

theorem chord_average {s : ℝ} (hs : 0 ≤ s) :
    s * (∫ v : SU2, gap v 1 ^ 2 * rho s 1 v) ≤ 3 := by
  have he (v : SU2) : gap v 1 ^ 2 * rho s 1 v =
      2 * (rho s 1 v - scalar v * rho s 1 v) := by
    rw [gap,quaternion_one,norm_quaternion_sub_one_sq,potential_eq]
    ring
  have hc : Continuous (rho s 1) := by simp_rw [funext (radial s)]; fun_prop
  have ht : (∫ v : SU2, scalar v * rho s 1 v) = radialMean s 1 := by
    simp_rw [radial,← mul_div_assoc]
    simp only [integral_div,radialMean,radialMoment,mul_one]
  simp_rw [he]
  rw [integral_const_mul,integral_sub (integrable_continuous_fun _ hc)
    (show Integrable (fun v => scalar v * rho s 1 v) volume from
      integrable_continuous_fun _ (continuous_scalar.mul hc)),integral_rho,ht]
  have hh : s * (1-radialMean s 1) ≤ 3/2 := coefficient_le_three_halves hs
  linarith


variable {z : ℝ}

theorem cap_peak (hz : 0 < z) (hu : z ≤ 1) (v : SU2) :
    rho ((2/z)^2) 1 v ≤ 24/z^3 := by
  let t := 2/z
  have ht : 1 ≤ t := (le_div_iff₀ hz).mpr (by linarith)
  have hp : 0 < t := by linarith
  have he := SU2RectangularTrace.kernelCorrection_scaled (sq_nonneg t)
    (inv_pos.mpr (sq_pos_of_pos hp)) (inv_le_one_of_one_le₀ (one_le_pow₀ ht))
  rw [inv_mul_cancel₀ (by positivity),Real.log_inv,Real.log_pow] at he
  push_cast at he
  refine (peak_bound (sq_nonneg t) (norm_one (α := ℍ)).le v).trans ?_
  calc
    _ ≤ Real.exp (1+3*Real.log t) := Real.exp_le_exp.mpr (by linarith [at_one])
    _ = Real.exp 1 * t^3 := by
      rw [Real.exp_add,show (3:ℝ) = (3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
    _ ≤ 3 * t^3 := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
    _ = _ := by unfold t; ring

def cap (z : ℝ) (x v : SU2) : ℝ := if gap v x ≤ z then 1 else 0

theorem cap_measurable (z : ℝ) (x : SU2) : Measurable (cap z x) := by
  have hc : Continuous (fun v => gap v x) := by unfold gap; fun_prop
  exact Measurable.ite (measurableSet_le hc.measurable measurable_const)
    measurable_const measurable_const

theorem cap_integrable (z : ℝ) (x : SU2) : Integrable (cap z x) volume := by
  apply (integrable_const (1:ℝ)).mono (cap_measurable z x).aestronglyMeasurable
  refine ae_of_all _ fun v => ?_
  unfold cap
  split <;> simp


theorem cap_lower (hz : 0 < z) (hu : z ≤ 1) (x : SU2) :
    z^3/96 ≤ ∫ v, cap z x v := by
  rw [← integral_mul_left_eq_self (μ := (volume : Measure SU2)) (cap z x) x]
  have he (v : SU2) : cap z x (x*v) = cap z 1 v := by
    have hh : gap (x*v) x = gap v 1 := by simpa only [mul_one] using left x v 1
    simp only [cap,hh]
  simp_rw [he]
  let s := (2/z)^2
  have hs : 0 ≤ s := sq_nonneg _
  have hc : Continuous (rho s 1) := by simp_rw [funext (radial s)]; fun_prop
  have hi : Integrable (fun v => s/4 * (gap v 1 ^ 2 * rho s 1 v)) volume :=
    integrable_continuous_fun _ (by unfold gap; fun_prop)
  have hk : Integrable (fun v => (24/z^3) * cap z 1 v) volume :=
    (cap_integrable _ _).const_mul _
  have hh (v : SU2) : rho s 1 v ≤ 24/z^3 * cap z 1 v + s/4 * (gap v 1 ^ 2 * rho s 1 v) := by
    have hp := rho_pos s 1 v
    unfold cap
    split
    · rw [mul_one]
      exact (cap_peak hz hu v).trans (le_add_of_nonneg_right (by positivity))
    next ht =>
      rw [mul_zero,zero_add,← mul_assoc]
      apply le_mul_of_one_le_left hp.le
      have hh := pow_le_pow_left₀ hz.le (le_of_not_ge ht) 2
      unfold s
      field_simp
      linarith
  have ht := integral_mono (integrable_continuous_fun _ hc) (hk.add hi) hh
  simp only [Pi.add_apply] at ht
  rw [integral_rho,integral_add hk hi,integral_const_mul,integral_const_mul] at ht
  have ha := chord_average hs
  have hh' : 1/4 ≤ (24/z^3) * ∫ v, cap z 1 v := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh'
  linarith


variable {ι : Type} [Fintype ι]

theorem cap_product (hz : 0 < z) (hu : z ≤ 1) (x : ι → SU2) :
    (z^3/96)^Fintype.card ι ≤ ∫ v : ι → SU2, ∏ i, cap z (x i) (v i) := by
  rw [volume_pi,integral_fintype_prod_eq_prod (fun i => cap z (x i)),
    ← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => cap_lower hz hu _)

/-- Lower bound a product Haar integral by comparison throughout
one neighborhood. The center may depend on the value being bounded. -/
theorem integral_lower (hz : 0 < z) (hu : z ≤ 1) (x : ι → SU2)
    {F : (ι → SU2) → ℝ} (hi : Integrable F volume) (hF : ∀ v, 0 ≤ F v)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ v, (∀ i, gap (v i) (x i) ≤ z) → a ≤ F v) :
    a * (z^3/96)^Fintype.card ι ≤ ∫ v, F v := by
  refine (mul_le_mul_of_nonneg_left (cap_product hz hu x) ha).trans ?_
  rw [← integral_const_mul]
  have hn (i : ι) (v : SU2) : 0 ≤ cap z (x i) v := by unfold cap; split <;> norm_num
  refine integral_mono_of_nonneg (ae_of_all _ fun v =>
    mul_nonneg ha (prod_nonneg fun _ _ => hn _ _)) hi (ae_of_all _ fun v => ?_)
  by_cases hv : ∀ i, gap (v i) (x i) ≤ z
  · simpa only [cap,hv,ite_true,prod_const_one,mul_one] using hc v hv
  · push Not at hv
    obtain ⟨i,hi⟩ := hv
    have hh : cap z (x i) (v i) = 0 := ite_eq_right (not_le.mpr hi)
    dsimp only
    rw [prod_eq_zero (mem_univ i) hh,mul_zero]
    exact hF v

end Mettapedia.QuantumTheory.YangMills.SU2HaarCap
