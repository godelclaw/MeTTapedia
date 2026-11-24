/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCollarSpatial

/-!
# Signed response of selected roots in a Wilson history

The retained field and the selected logarithms may be curved. A fixed
choice of free centers permits a two-sided Haar translation along the
selected ray. Every translated cost gives the same exact partition.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Finset MeasureTheory
open scoped Classical ContDiff Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonSelectedHistoryResponse

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart expChart_zero expChart_half_square continuous_expChart
  quaternion quaternion_mul logHaar measurePreserving_pi_expChart haarPotential contDiffAt_haarPotential
  productJacobian productJacobian_pos log_productJacobian logDomain)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight fixedChart)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedLaplace (relativeDensity relativeDensity_pos)
open SU2WilsonAveragedRelativeEntropy (pi_logHaar_ae_closedBall joinSelectedLinear)
open SU2WilsonAveragedSmallFieldHessian (contDiff_quaternion_expChart deriv2_ray_at fixedChartCost)
open WilsonCurrentScoreNormalForm (Complement)
open WilsonHaarCompensation (contDiff_fixedReferenceCost_all law)
open WilsonBlockElimination (partition_pos)
open WilsonPinnedIntegral (fill)
open WilsonHistoryCollarConcentration (pinnedLaw integral_pinnedLaw)
open Mettapedia.ProbabilityTheory.ConditionalMoments (integral_tilted_eq_ratio)
open Mettapedia.ProbabilityTheory.LogConcave (covariance_score_eq_hessian_sub_marginal)
open _root_.ProbabilityTheory (covariance variance covariance_self)
open WilsonCollarSpatial (HistoryBounds)
open SU2HaarLaplace (coordinateMass)

variable {n j : ℕ} (S : Finset (NoiseIndex n j))

/-- The fixed coordinates of a selected logarithmic field. -/
def selectedPins (a : S → Vector) : NoiseConfig n j :=
  fun i => if h : i ∈ S then expChart (a ⟨i,h⟩) else 1

private theorem continuous_fill (a : S → Vector) :
    Continuous (fill S (selectedPins S a)) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S <;> simp only [fill, hi, dite_true, dite_false] <;> fun_prop

def selectedWeight (β α : ℝ) (V : Field n) (a : S → Vector) : C(Complement n j S → SU2, ℝ) :=
  (fixedWeight n j β α V).comp ⟨fill S (selectedPins S a), continuous_fill S a⟩

def selectedPartition (β α : ℝ) (V : Field n) (a : S → Vector) : ℝ :=
  ∫ u, selectedWeight S β α V a u

theorem selectedPartition_pos (β α : ℝ) (V : Field n) (a : S → Vector) :
    0 < selectedPartition S β α V a :=
  partition_pos volume (selectedWeight S β α V a) (fun _ => fixedWeight_pos n j β α V _)

/-- The negative logarithm of the selected density up to the constant
normalizer. The selected Haar Jacobian stays in this cost. -/
def selectedLogCost (β α : ℝ) (V : Field n) (a : S → Vector) : ℝ :=
  -Real.log (selectedPartition S β α V a) + ∑ i, haarPotential (a i)

theorem selectedLogCost_eq_neg_log_density (β α : ℝ) (V : Field n) (a : S → Vector)
    (ha : ∀ i, ‖a i‖ < Real.pi) :
    selectedLogCost S β α V a + Real.log (relativeDensity n j β α V) =
      -Real.log (selectedPartition S β α V a * productJacobian a / relativeDensity n j β α V) := by
  have hdom : a ∈ logDomain S := by
    intro i _
    simpa only [Metric.mem_ball, dist_zero_right] using ha i
  have hZ := selectedPartition_pos S β α V a
  have hJ := productJacobian_pos hdom
  rw [Real.log_div (mul_pos hZ hJ).ne' (relativeDensity_pos n j β α V).ne',
    Real.log_mul hZ.ne' hJ.ne', log_productJacobian hdom]
  simp only [selectedLogCost, haarPotential, sum_neg_distrib]
  ring

variable {S}

/-- A two-sided translation relative to a fixed free group field. -/
def translate (c : Complement n j S → SU2) (m : Complement n j S → Vector) (t : ℝ)
    (u : Complement n j S → SU2) : Complement n j S → SU2 :=
  fun i => expChart ((t/2) • m i) * u i * ((c i)⁻¹ * expChart ((t/2) • m i) * c i)

theorem measurePreserving_translate (c : Complement n j S → SU2)
    (m : Complement n j S → Vector) (t : ℝ) :
    MeasurePreserving (translate c m t) volume volume := by
  let v : Complement n j S → SU2 := fun i => expChart ((t/2) • m i)
  let w : Complement n j S → SU2 := c⁻¹ * v * c
  exact (measurePreserving_mul_right volume w).comp (measurePreserving_mul_left volume v)

@[simp] theorem translate_zero (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (u : Complement n j S → SU2) : translate c m 0 u = u := by
  funext i
  simp [translate]

theorem translate_center (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (t : ℝ) : translate c m t c = fun i => expChart (t • m i) * c i := by
  funext i
  unfold translate
  have h := expChart_half_square (t • m i)
  rw [smul_smul, show (1/2:ℝ)*t = t/2 by ring, pow_two] at h
  rw [← h]
  group

def centeredFreeField (c : Complement n j S → SU2) (B : Complement n j S → Vector) :
    Complement n j S → SU2 := fun i => expChart (B i) * c i

theorem measurePreserving_centeredFreeField (c : Complement n j S → SU2) :
    MeasurePreserving (centeredFreeField c) (Measure.pi (fun _ => logHaar)) volume :=
  (measurePreserving_mul_right volume c).comp (measurePreserving_pi_expChart _)

/-- The exact ray cost in a centered free logarithmic chart, relative to
Haar in the free variables. -/
def rayCost (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (p : ℝ × (Complement n j S → Vector)) : ℝ :=
  fixedCost n j β α V (fill S (selectedPins S (a+p.1 • A))
    (translate c m p.1 (centeredFreeField c p.2)))

theorem rayCost_aligned (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (t : ℝ) :
    rayCost β α V a A 1 m (t,0) =
      fixedChartCost n j β α V (joinSelectedLinear S (a,0)+t • joinSelectedLinear S (A,m)) := by
  have hc : centeredFreeField (1 : Complement n j S → SU2) 0 = 1 := by
    funext i
    simp [centeredFreeField]
  unfold rayCost
  rw [hc, translate_center]
  change fixedCost n j β α V _ = fixedCost n j β α V
    (fun i => expChart ((joinSelectedLinear S (a,0)+t • joinSelectedLinear S (A,m)) i))
  congr 1
  funext i
  by_cases hi : i ∈ S
  · have ha : joinSelectedLinear S (a,0) i = a ⟨i,hi⟩ := dite_eq_left hi
    have hA : joinSelectedLinear S (A,m) i = A ⟨i,hi⟩ := dite_eq_left hi
    simp only [fill, selectedPins, dite_eq_left hi, Pi.add_apply, Pi.smul_apply, ha, hA]
  · have ha : joinSelectedLinear S (a,0) i = 0 := dite_eq_right hi
    have hA : joinSelectedLinear S (A,m) i = m ⟨i,hi⟩ := dite_eq_right hi
    simp only [fill, dite_eq_right hi, Pi.add_apply, Pi.smul_apply, ha, hA, Pi.one_apply,
      mul_one, zero_add]

/-- The aligned contact of the exact translated ray retains the raw
history's lower curvature bound. -/
theorem aligned_contact_lower {β α : ℝ} {V : Field n}
    (R : HistoryBounds n j α β V) (a A : S → Vector)
    (ha : ∀ i, ‖a i‖ ≤ R.radius) (m : Complement n j S → Vector) :
    (β*R.lowerRate-64*Real.exp 2)*coordinateMass (joinSelectedLinear S (A,m)) ≤
      deriv (deriv (fun t : ℝ => rayCost β α V a A 1 m (t,0))) 0 := by
  rw [funext (rayCost_aligned β α V a A m)]
  apply R.raw_second_lower
  intro i
  by_cases hi : i ∈ S
  · change ‖(if h : i ∈ S then a ⟨i,h⟩ else (0 : Complement n j S → Vector) ⟨i,h⟩)‖ ≤ R.radius
    simpa only [dite_eq_left hi] using ha ⟨i,hi⟩
  · change ‖(if h : i ∈ S then a ⟨i,h⟩ else (0 : Complement n j S → Vector) ⟨i,h⟩)‖ ≤ R.radius
    rw [dite_eq_right hi, Pi.zero_apply, norm_zero]
    exact R.radius_pos.le

theorem contDiff_rayCost (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector) :
    ContDiff ℝ ω (rayCost β α V a A c m) := by
  unfold rayCost
  apply contDiff_fixedReferenceCost_all n β α V j (fun _ => V) _ (fun _ => contDiff_const)
  intro i
  by_cases hi : i ∈ S
  · simp only [fill, dite_eq_left hi, selectedPins, Pi.add_apply, Pi.smul_apply]
    exact contDiff_quaternion_expChart.comp (by fun_prop)
  · simp only [fill, selectedPins, dite_eq_right hi, translate, centeredFreeField, quaternion_mul]
    have hm : ContDiff ℝ ω (fun p : ℝ × (Complement n j S → Vector) =>
        quaternion (expChart ((p.1/2) • m ⟨i,hi⟩))) :=
      contDiff_quaternion_expChart.comp (by fun_prop)
    have hB : ContDiff ℝ ω (fun p : ℝ × (Complement n j S → Vector) =>
        quaternion (expChart (p.2 ⟨i,hi⟩))) :=
      contDiff_quaternion_expChart.comp (by fun_prop)
    exact (hm.mul (hB.mul contDiff_const)).mul ((contDiff_const.mul hm).mul contDiff_const)

theorem integral_exp_neg_rayCost (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (t : ℝ) :
    (∫ B, Real.exp (-rayCost β α V a A c m (t,B)) ∂Measure.pi (fun _ => logHaar)) =
      selectedPartition S β α V (a+t • A) := by
  let W := selectedWeight S β α V (a+t • A)
  have hm := (measurePreserving_translate c m t).comp (measurePreserving_centeredFreeField c)
  change (∫ B, W ((translate c m t ∘ centeredFreeField c) B) ∂Measure.pi (fun _ => logHaar)) =
    ∫ u, W u
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable W.continuous.aestronglyMeasurable]

/-- Under the exact tilted log-Haar law, centered coordinates recover
the full pinned history expectations. -/
theorem integral_law_rayCost_zero (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (F : NoiseConfig n j → ℝ) (hF : Measurable F) :
    (∫ B, F (fill S (selectedPins S a) (centeredFreeField c B))
      ∂law (fun B => rayCost β α V a A c m (0,B))) =
    ∫ u, F u ∂pinnedLaw n j β α V S (selectedPins S a) := by
  let ν := Measure.pi (fun _ : Complement n j S => logHaar)
  let H (B : Complement n j S → Vector) := rayCost β α V a A c m (0,B)
  let u := fill S (selectedPins S a)
  let W := fixedWeight n j β α V
  have hm := measurePreserving_centeredFreeField c
  have hi (G : (Complement n j S → SU2) → ℝ) (hG : Measurable G) :
      (∫ B, G (centeredFreeField c B) ∂ν) = ∫ v, G v := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hG.aestronglyMeasurable]
  rw [integral_pinnedLaw n j β α V S (selectedPins S a) F hF]
  change (∫ B, F (u (centeredFreeField c B)) ∂ν.tilted (fun B => -H B)) = _
  rw [integral_tilted_eq_ratio]
  have he (B : Complement n j S → Vector) : Real.exp (-H B) = W (u (centeredFreeField c B)) := by
    simp only [H, rayCost, zero_smul, add_zero, translate_zero, W, u, fixedWeight, ContinuousMap.coe_mk]
  simp_rw [he]
  have hu : Measurable u := (continuous_fill S a).measurable
  exact congrArg₂ (· / ·)
    (hi (fun v => W (u v)*F (u v)) ((W.continuous.measurable.comp hu).mul (hF.comp hu)))
    (hi (fun v => W (u v)) (W.continuous.measurable.comp hu))

/-- Signed second derivative of the actual selected log density. It
keeps the full translated score variance and the selected Haar contact. -/
theorem selectedLogCost_signed_second (β α : ℝ) (V : Field n) (a A : S → Vector)
    (ha : ∀ i, ‖a i‖ < Real.pi)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector) :
    let H := rayCost β α V a A c m
    let μ := law (fun B => H (0,B))
    deriv (deriv (fun t : ℝ => selectedLogCost S β α V (a+t • A))) 0 =
      (∫ B, fderiv ℝ (fderiv ℝ H) (0,B) (1,0) (1,0) ∂μ) -
        variance (fun B => fderiv ℝ H (0,B) (1,0)) μ +
        deriv (deriv (fun t : ℝ => ∑ i, haarPotential (a i+t • A i))) 0 := by
  intro H μ
  let ν := Measure.pi (fun _ : Complement n j S => logHaar)
  let K := Metric.closedBall (0 : Complement n j S → Vector) Real.pi
  let : MeasureSpace (Complement n j S → Vector) :=
    { toMeasurableSpace := inferInstance, volume := ν }
  let : IsFiniteMeasure (volume : Measure (Complement n j S → Vector)) := by
    change IsFiniteMeasure ν
    infer_instance
  have hHω : ContDiff ℝ ω H := contDiff_rayCost β α V a A c m
  have hH : ContDiff ℝ 2 H := hHω.of_le (by simp)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hν : ν.restrict K = ν := Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  have he (t : ℝ) : (∫ B in K, Real.exp (-H (t,B))) =
      selectedPartition S β α V (a+t • A) := by
    change (∫ B, Real.exp (-H (t,B)) ∂ν.restrict K) = _
    rw [hν]
    exact integral_exp_neg_rayCost β α V a A c m t
  have hp (t : ℝ) : 0 < ∫ B in K, Real.exp (-H (t,B)) :=
    (he t).symm ▸ selectedPartition_pos S β α V (a+t • A)
  let Z := fun t : ℝ => -Real.log (∫ B in K, Real.exp (-H (t,B)))
  let J := fun t : ℝ => ∑ i, haarPotential (a i+t • A i)
  have hZ : ContDiff ℝ 2 Z := by
    unfold Z
    exact ((Mettapedia.ProbabilityTheory.LogConcave.contDiff_two_integral_compact _
      (hH.neg.exp) hK).log (fun t => (hp t).ne')).neg
  have hJ : ContDiffAt ℝ 2 J 0 := by
    unfold J
    apply ContDiffAt.sum
    intro i _
    have h := (contDiffAt_haarPotential (ha i)).of_le (by simp : (2 : ℕ∞ω) ≤ ω)
    exact ContDiffAt.comp (g := haarPotential) 0 (f := fun t : ℝ => a i + t • A i)
      (by simpa only [zero_smul, add_zero] using h) (by fun_prop)
  have hμ : ((volume.restrict K).tilted (fun B => -H (0,B))) = μ := by
    change (ν.restrict K).tilted _ = ν.tilted _
    rw [hν]
  have hh := covariance_score_eq_hessian_sub_marginal H hH hK hp 0 1 1
  rw [hμ] at hh
  change covariance _ _ μ = _ - fderiv ℝ (fderiv ℝ Z) 0 1 1 at hh
  have hF : Continuous (fun B => fderiv ℝ H (0,B) (1,0)) :=
    ((hH.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  rw [covariance_self hF.aemeasurable] at hh
  change deriv (deriv (fun t => selectedLogCost S β α V (a+t • A))) 0 = _ - _ + deriv (deriv J) 0
  have hsum := Mettapedia.Analysis.deriv_deriv_linearCombination hZ.contDiffAt hJ 1 1
  simp only [one_mul] at hsum
  have hcost : (fun t => selectedLogCost S β α V (a+t • A)) = fun t => Z t+J t := by
    funext t
    simp only [selectedLogCost, Z, J, he, Pi.add_apply, Pi.smul_apply]
  rw [hcost, hsum]
  have hZ2 : deriv (deriv Z) 0 = fderiv ℝ (fderiv ℝ Z) 0 1 1 := by
    simpa only [smul_eq_mul, mul_one, zero_add] using deriv2_ray_at (B := (0:ℝ)) hZ.contDiffAt (1:ℝ)
  rw [hZ2]
  have hswap (x y z : ℝ) (h : x = y-z) : z = y-x := by linarith
  exact congrArg (· + deriv (deriv J) 0) (hswap _ _ _ hh)

end Mettapedia.QuantumTheory.YangMills.WilsonSelectedHistoryResponse
