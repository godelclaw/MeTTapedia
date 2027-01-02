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

open Finset MeasureTheory Filter
open scoped Classical ContDiff Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonSelectedHistoryResponse

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart expChart_zero expChart_half_square continuous_expChart
  quaternion quaternion_expChart quaternion_mul imaginaryL imaginaryL_apply logHaar measurePreserving_pi_expChart haarPotential contDiffAt_haarPotential
  productJacobian productJacobian_pos log_productJacobian logDomain imaginary_re imaginary_vectorL
  norm_quaternion matrix matrix_mem matrix_injective matrix_quaternion realCLM vectorCLM
  scalar_expChart scalar_eq_quaternion_re)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight fixedChart)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedLaplace (relativeDensity relativeDensity_pos)
open SU2WilsonAveragedRelativeEntropy (pi_logHaar_ae_closedBall joinSelectedLinear)
open SU2WilsonAveragedSmallFieldHessian (contDiff_quaternion_expChart deriv_ray deriv2_ray deriv2_ray_at fixedChartCost)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open WilsonCurrentScoreNormalForm (Complement)
open WilsonHaarCompensation (contDiff_fixedReferenceCost_all contDiff_fixedChartCost
  contDiff_relativeKernelCost_all law)
open SU2WilsonAveragedRegional (FactorIndex factorSupport factorValue
  factorValue_depends fixedCost_eq_sum_factorValue)
open WilsonBlockElimination (partition_pos)
open WilsonPinnedIntegral (fill)
open WilsonHistoryCollarConcentration (pinnedLaw integral_pinnedLaw)
open Mettapedia.ProbabilityTheory.ConditionalMoments (integral_tilted_eq_ratio)
open Mettapedia.ProbabilityTheory.LogConcave (covariance_score_eq_hessian_sub_marginal)
open _root_.ProbabilityTheory (covariance variance covariance_self)
open WilsonCollarSpatial (HistoryBounds)
open SU2HaarLaplace (coordinateMass)
open Mettapedia.ProbabilityTheory.LocalConvexity (exists_bilinear_solve)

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

/-- The selected ray with a two-sided translation of the free Haar coordinates. -/
def pinnedRay (a A : S → Vector) (c : Complement n j S → SU2)
    (m : Complement n j S → Vector) (t : ℝ) (u : Complement n j S → SU2) : NoiseConfig n j :=
  fill S (selectedPins S (a+t • A)) (translate c m t u)

/-- The exact ray cost in a centered free logarithmic chart, relative to Haar. -/
def rayCost (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (p : ℝ × (Complement n j S → Vector)) : ℝ :=
  fixedCost n j β α V (pinnedRay a A c m p.1 (centeredFreeField c p.2))

/-- The exact two-sided translated ray for a group cost. -/
def rayCostOfCost (F : C(NoiseConfig n j, ℝ)) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (p : ℝ × (Complement n j S → Vector)) : ℝ :=
  F (pinnedRay a A c m p.1 (centeredFreeField c p.2))

theorem rayCostOfCost_aligned (F : C(NoiseConfig n j, ℝ)) (a A : S → Vector)
    (m : Complement n j S → Vector) (t : ℝ) :
    rayCostOfCost F a A 1 m (t,0) =
      F (fun i => expChart ((joinSelectedLinear S (a,0)+t • joinSelectedLinear S (A,m)) i)) := by
  have hc : centeredFreeField (1 : Complement n j S → SU2) 0 = 1 := by
    funext i
    simp [centeredFreeField]
  unfold rayCostOfCost pinnedRay
  rw [hc, translate_center]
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

theorem rayCost_aligned (β α : ℝ) (V : Field n) (a A : S → Vector)
    (m : Complement n j S → Vector) (t : ℝ) :
    rayCost β α V a A 1 m (t,0) =
      fixedChartCost n j β α V (joinSelectedLinear S (a,0)+t • joinSelectedLinear S (A,m)) :=
  rayCostOfCost_aligned (fixedCost n j β α V) a A m t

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

section MixedJet

open NormedSpace

private theorem quaternionChart_deriv_smul (v : Vector) (t : ℝ) :
    HasDerivAt (fun s : ℝ => quaternion (expChart (s • v)))
      (quaternion (expChart (t • v)) * imaginaryL v) t := by
  simpa only [quaternion_expChart, ← imaginaryL_apply, map_smul] using
    (hasDerivAt_exp_smul_const (imaginaryL v) t)

private theorem quaternionChart_deriv_zero (v : Vector) :
    HasDerivAt (fun t : ℝ => quaternion (expChart (t • v))) (imaginaryL v) 0 := by
  simpa only [zero_smul, quaternion_expChart, ← imaginaryL_apply,
    map_zero, NormedSpace.exp_zero, one_mul] using quaternionChart_deriv_smul v 0

private theorem quaternionChart_ray_second_zero (v : Vector) :
    deriv (deriv (fun t : ℝ => quaternion (expChart (t • v)))) 0 = imaginaryL v * imaginaryL v := by
  rw [show deriv (fun t : ℝ => quaternion (expChart (t • v))) =
    (fun t : ℝ => quaternion (expChart (t • v)) * imaginaryL v) from
      funext (fun t => (quaternionChart_deriv_smul v t).deriv)]
  exact ((quaternionChart_deriv_zero v).mul_const (imaginaryL v)).deriv

private theorem quaternionChart_hasFDerivAt_zero :
    HasFDerivAt (fun x : Vector => quaternion (expChart x)) imaginaryL 0 := by
  have h := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := ℍ)
  have hh : HasFDerivAt NormedSpace.exp (1 : ℍ →L[ℝ] ℍ) (imaginaryL 0) := by
    simpa only [map_zero] using h
  have he : (1 : ℍ →L[ℝ] ℍ).comp imaginaryL = imaginaryL := by ext <;> rfl
  have hf := hh.comp (0 : Vector) imaginaryL.hasFDerivAt
  rw [he] at hf
  change HasFDerivAt (fun x => NormedSpace.exp (imaginaryL x)) imaginaryL 0 at hf
  simpa only [quaternion_expChart, ← imaginaryL_apply] using hf

private theorem quaternionChart_hessian_zero (v w : Vector) :
    fderiv ℝ (fderiv ℝ (fun x : Vector => quaternion (expChart x))) 0 v w =
      (1/2:ℝ) • (imaginaryL v * imaginaryL w + imaginaryL w * imaginaryL v) := by
  let q := fun x : Vector => quaternion (expChart x)
  let H := fderiv ℝ (fderiv ℝ q) 0
  have hd : ContDiff ℝ 2 q := contDiff_quaternion_expChart.of_le (by simp)
  have hdiag (x : Vector) : H x x = imaginaryL x * imaginaryL x := by
    have h := deriv2_ray hd (0 : Vector) x 0
    simp only [zero_smul, add_zero, zero_add] at h
    exact h.symm.trans (quaternionChart_ray_second_zero x)
  have hsymm : H w v = H v w := (hd.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
  have h' : H v w + H v w = imaginaryL v * imaginaryL w + imaginaryL w * imaginaryL v := by
    apply add_right_cancel (b := imaginaryL v * imaginaryL v + imaginaryL w * imaginaryL w)
    calc
      _ = H (v+w) (v+w) := by
        simp only [map_add, add_apply, hdiag, hsymm]
        abel
      _ = _ := by rw [hdiag, map_add]; noncomm_ring
  change H v w = _
  rw [← h', ← two_smul ℝ, smul_smul]
  norm_num

/-- The symmetric group translation has the mixed free and translated
second derivative of the straight logarithmic ray at the identity. -/
theorem symmetricTranslation_mixedAtZero (m b : Vector) :
    fderiv ℝ (fun B : Vector => deriv (fun t : ℝ => quaternion
      (expChart ((t/2) • m) * expChart B * expChart ((t/2) • m))) 0) 0 b =
    fderiv ℝ (fderiv ℝ (fun x : Vector => quaternion (expChart x))) 0 b m := by
  let q := fun x : Vector => quaternion (expChart x)
  let h := (1/2:ℝ) • m
  have ht (t : ℝ) : (t/2) • m = t • h := by
    rw [smul_smul]
    congr 1
    ring
  have hl : HasDerivAt (fun t : ℝ => q ((t/2) • m)) (imaginaryL h) 0 := by
    simpa only [ht] using quaternionChart_deriv_zero h
  have h0 : q (((0:ℝ)/2) • m) = 1 := by
    simp only [q, zero_div, zero_smul, quaternion_expChart, ← imaginaryL_apply,
      map_zero, NormedSpace.exp_zero]
  have hs (B : Vector) : deriv (fun t : ℝ => quaternion
      (expChart ((t/2) • m) * expChart B * expChart ((t/2) • m))) 0 =
      imaginaryL h*q B+q B*imaginaryL h := by
    simp only [quaternion_mul]
    have hm := ((hl.mul_const (q B)).mul hl).deriv
    change deriv (fun t : ℝ => q ((t/2) • m)*q B*q ((t/2) • m)) 0 = _
    change deriv (fun t : ℝ => q ((t/2) • m)*q B*q ((t/2) • m)) 0 =
      _ * q ((0/2:ℝ) • m) + q ((0/2:ℝ) • m)*q B*imaginaryL h at hm
    simpa only [h0,mul_one,one_mul] using hm
  rw [funext hs, quaternionChart_hessian_zero]
  have hd := (quaternionChart_hasFDerivAt_zero.const_mul (imaginaryL h)).add
    (quaternionChart_hasFDerivAt_zero.mul_const' (imaginaryL h))
  change HasFDerivAt (fun x => imaginaryL h*q x+q x*imaginaryL h) _ 0 at hd
  rw [hd.fderiv]
  simp only [add_apply]
  change imaginaryL h*imaginaryL b+imaginaryL b*imaginaryL h = _
  simp only [h, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm]

end MixedJet

section CurvedSchur

variable {β α : ℝ} {V : Field n}

/-- The squared mass splits between selected and free coordinates. -/
theorem coordinateMass_joinSelected (S : Finset (NoiseIndex n j))
    (A : S → Vector) (m : Complement n j S → Vector) :
    coordinateMass (joinSelectedLinear S (A,m)) = coordinateMass A + coordinateMass m := by
  let f (i : NoiseIndex n j) := ‖joinSelectedLinear S (A,m) i‖^2
  change (∑ i,f i) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) f]
  have hs (i : S) : joinSelectedLinear S (A,m) i.val = A i := dite_eq_left i.property
  have hm (i : Complement n j S) : joinSelectedLinear S (A,m) i.val = m i := dite_eq_right i.property
  simp only [f,hs,hm,coordinateMass]
  congr 1
  apply sum_congr
  · ext i
    simp
  · intro i _
    rfl

private theorem coordinateMass_pos {ι : Type*} [Fintype ι] {x : ι → Vector} (hx : x ≠ 0) : 0 < coordinateMass x := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := h
  exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le (single_le_sum (fun i _ => sq_nonneg ‖x i‖) (mem_univ i))

/-- The stationary free lift of a symmetric positive form obeys the
mass bound from the diagonal gap and the selected zero extension. -/
theorem exists_stationary_shift_of_bounds (S : Finset (NoiseIndex n j))
    (H : HistoryTangent n j →L[ℝ] HistoryTangent n j →L[ℝ] ℝ)
    (hsym : ∀ X Y, H X Y = H Y X) {κ K : ℝ} (hκ : 0 < κ)
    (hLower : ∀ W, κ * coordinateMass W ≤ H W W) (A : S → Vector)
    (hUpper : H (joinSelectedLinear S (A,0)) (joinSelectedLinear S (A,0)) ≤
      K * coordinateMass A) :
    ∃ m : Complement n j S → Vector,
      (∀ Z : Complement n j S → Vector, H (joinSelectedLinear S (A,m)) (joinSelectedLinear S (0,Z)) = 0) ∧
      κ * (coordinateMass A + coordinateMass m) ≤ K * coordinateMass A := by
  let J := joinSelectedLinear S
  let E := Complement n j S → Vector
  let L : E →L[ℝ] HistoryTangent n j := J.comp (ContinuousLinearMap.inr ℝ (S → Vector) E)
  let freeForm := H.bilinearComp L L
  have hm₀ : coordinateMass (0 : S → Vector) = 0 := by simp [coordinateMass]
  have hpos (x : E) (hx : x ≠ 0) : 0 < freeForm x x := by
    have h := hLower (L x)
    change κ*coordinateMass (J (0,x)) ≤ freeForm x x at h
    rw [coordinateMass_joinSelected S,hm₀,zero_add] at h
    exact (mul_pos hκ (coordinateMass_pos hx)).trans_le h
  obtain ⟨m,hm⟩ := exists_bilinear_solve freeForm hpos (-((H (J (A,0))).comp L))
  have hj : J (A,0) + L m = J (A,m) := by
    change J (A,0) + J (0,m) = _
    rw [← map_add]
    simp
  have hstat (Z : E) : H (J (A,m)) (L Z) = 0 := by
    rw [← hj, map_add, add_apply]
    have h := hm Z
    change H (L m) (L Z) = -(H (J (A,0)) (L Z)) at h
    rw [h,add_neg_cancel]
  refine ⟨m,hstat,?_⟩
  let x := J (A,m)
  let y := L m
  have hstat' : H x y = 0 := hstat m
  have he : H (J (A,0)) (J (A,0)) = H x x + H y y := by
    have hd : J (A,0) = x-y := eq_sub_of_add_eq hj
    rw [hd]
    simp only [map_sub, sub_apply, hsym y x, hstat', sub_zero, zero_sub, sub_neg_eq_add]
  have hy : 0 ≤ H y y := (mul_nonneg hκ.le (sum_nonneg (fun i _ => sq_nonneg ‖y i‖))).trans (hLower y)
  have hU := hUpper
  have hx := hLower x
  change κ*coordinateMass (J (A,m)) ≤ H x x at hx
  rw [coordinateMass_joinSelected S] at hx
  exact hx.trans ((le_add_of_nonneg_right hy).trans (he.symm.le.trans hU))

/-- The stationary lift for the raw curved Wilson Hessian. -/
theorem exists_curved_stationary_shift (R : HistoryBounds n j α β V)
    (S : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (hb : ∀ i, ‖b i‖ ≤ R.radius)
    (hκ : 0 < β*R.lowerRate-64*Real.exp 2) (A : S → Vector) :
    let H := fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) b
    ∃ m : Complement n j S → Vector,
      (∀ Z : Complement n j S → Vector, H (joinSelectedLinear S (A,m)) (joinSelectedLinear S (0,Z)) = 0) ∧
      (β*R.lowerRate-64*Real.exp 2)*(coordinateMass A+coordinateMass m) ≤
        (β*R.upperRate+64*Real.exp 2)*coordinateMass A := by
  intro H
  have hF := (contDiff_fixedChartCost n j β α V).of_le (by simp : (2:ℕ∞ω) ≤ ω)
  have hsym : ∀ X Y, H X Y = H Y X := fun X Y =>
    (hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq X Y
  refine exists_stationary_shift_of_bounds S H hsym hκ (fun W => ?_) A ?_
  · change _ ≤ fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) b W W
    rw [← deriv2_ray_at hF.contDiffAt]
    exact R.raw_second_lower b W hb
  · let W := joinSelectedLinear S (A,(0 : Complement n j S → Vector))
    have h := (R.raw_second_bounds b W hb).2
    rw [deriv2_ray_at hF.contDiffAt] at h
    change H W W ≤ (β*R.upperRate + 64*Real.exp 2) * coordinateMass W at h
    have hmass : coordinateMass W = coordinateMass A := by
      dsimp only [W]
      rw [coordinateMass_joinSelected]
      simp [coordinateMass]
    rw [hmass] at h
    exact h

end CurvedSchur

section ActualMixedResponse

private def hemisphereNumerator (b : Vector) : ℍ := 1 + imaginaryL b

private theorem hemisphereNumerator_ne_zero (b : Vector) : hemisphereNumerator b ≠ 0 := by
  intro h
  have hr : (hemisphereNumerator b).re = (0:ℝ) := by simp [h]
  have he : (hemisphereNumerator b).re = (1:ℝ) := by simp [hemisphereNumerator, imaginaryL_apply, imaginary_re]
  rw [he] at hr
  exact one_ne_zero hr

private def hemisphereQuaternion (b : Vector) : ℍ :=
  ‖hemisphereNumerator b‖⁻¹ • hemisphereNumerator b

private theorem norm_hemisphereQuaternion (b : Vector) : ‖hemisphereQuaternion b‖ = 1 := by
  rw [hemisphereQuaternion,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hemisphereNumerator_ne_zero b))

/-- The normalized affine quaternion chart of the hemisphere with positive scalar part. -/
def hemisphereChart (b : Vector) : SU2 :=
  ⟨matrix (hemisphereQuaternion b),matrix_mem _ (norm_hemisphereQuaternion b)⟩

private theorem quaternion_hemisphereChart (b : Vector) : quaternion (hemisphereChart b) = hemisphereQuaternion b :=
  matrix_injective (matrix_quaternion (hemisphereChart b))

theorem contDiff_hemisphereChart : ContDiff ℝ ω (fun b => quaternion (hemisphereChart b)) := by
  simp only [quaternion_hemisphereChart,hemisphereQuaternion]
  have hc : ContDiff ℝ ω hemisphereNumerator := contDiff_const.add imaginaryL.contDiff
  have hn : ContDiff ℝ ω (fun b => ‖hemisphereNumerator b‖) := contDiff_iff_contDiffAt.mpr
    (fun b => hc.contDiffAt.norm ℝ (hemisphereNumerator_ne_zero b))
  exact (hn.inv (fun b => norm_ne_zero_iff.mpr (hemisphereNumerator_ne_zero b))).smul hc

private def hemisphereCoordinate (q : ℍ) : Vector := q.re⁻¹ • vectorCLM q

private theorem hemisphereChart_coordinate (u : SU2) (hu : 0 < (quaternion u).re) :
    hemisphereChart (hemisphereCoordinate (quaternion u)) = u := by
  let q := quaternion u
  let v := hemisphereCoordinate q
  change 0 < q.re at hu
  have hv : q.re • hemisphereNumerator v = q := by
    simp only [hemisphereNumerator,hemisphereCoordinate,v,map_smul,smul_add,smul_smul,mul_inv_cancel₀ hu.ne',one_smul]
    have he : imaginaryL (vectorCLM q) = q.im := imaginary_vectorL q
    rw [he]
    apply Quaternion.ext <;> simp
  have hk : hemisphereNumerator v = q.re⁻¹ • q := by
    calc
      _ = q.re⁻¹ • (q.re • hemisphereNumerator v) := by rw [smul_smul,inv_mul_cancel₀ hu.ne',one_smul]
      _ = _ := by rw [hv]
  have hn : ‖hemisphereNumerator v‖ = q.re⁻¹ := by
    rw [hk,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu)]
    simp only [q,norm_quaternion,mul_one]
  have he : quaternion (hemisphereChart v) = q := by
    rw [quaternion_hemisphereChart,hemisphereQuaternion,hn,inv_inv,hv]
  apply Subtype.ext
  simpa only [matrix_quaternion,q] using congrArg matrix he

private theorem contDiffAt_hemisphereCoordinate {q : ℍ} (hq : q.re ≠ 0) :
    ContDiffAt ℝ ω hemisphereCoordinate q := by
  have hr : ContDiffAt ℝ ω (fun x : ℍ => x.re) q := realCLM.contDiff.contDiffAt
  exact (hr.inv hq).smul vectorCLM.contDiff.contDiffAt


section MixedChain

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem mixed_chain_eq (C : D → ℝ) (U W : ℝ × E → D)
    (hC : ContDiffAt ℝ 2 C (U (0,0))) (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W)
    (hbase : ∀ b, U (0,b) = W (0,b))
    (hzero : fderiv ℝ U (0,0) (1,0) = fderiv ℝ W (0,0) (1,0))
    (hD : HasFDerivAt (fun b : E => fderiv ℝ U (0,b) (1,0) - fderiv ℝ W (0,b) (1,0)) (0 : E →L[ℝ] D) 0) :
    fderiv ℝ (fun b : E => fderiv ℝ (C ∘ U) (0,b) (1,0)) 0 =
      fderiv ℝ (fun b : E => fderiv ℝ (C ∘ W) (0,b) (1,0)) 0 := by
  let h (b : E) : ℝ × E := (0,b)
  have hh : ContDiff ℝ 2 h := contDiff_const.prodMk contDiff_id
  let g (b : E) := fderiv ℝ C (U (0,b))
  let Δ (b : E) := fderiv ℝ U (0,b) (1,0) - fderiv ℝ W (0,b) (1,0)
  have hg : ContDiffAt ℝ 1 g 0 := by
    have hc' : ContDiffAt ℝ 1 (fderiv ℝ C) (U (0,0)) := hC.fderiv_right (by norm_num)
    have hu : ContDiff ℝ 1 (fun b : E => U (0,b)) := (hU.comp hh).of_le (by norm_num)
    exact hc'.comp (0:E) hu.contDiffAt
  have hd : HasFDerivAt (fun b => g b (Δ b)) (0 : E →L[ℝ] ℝ) 0 := by
    have h := (hg.differentiableAt (by norm_num)).hasFDerivAt.clm_apply hD
    have hD0 : Δ 0 = 0 := sub_eq_zero.mpr hzero
    change HasFDerivAt (fun b => g b (Δ b)) ((g 0).comp 0 + (fderiv ℝ g 0).flip (Δ 0)) 0 at h
    simpa only [hD0, ContinuousLinearMap.comp_zero, map_zero, add_zero] using h
  have hCev : ∀ᶠ b : E in 𝓝 0, DifferentiableAt ℝ C (U (0,b)) := by
    have hc : Continuous (fun b : E => U (0,b)) := (hU.comp hh).continuous
    apply hc.continuousAt.tendsto.eventually
    exact (hC.eventually (by norm_num)).mono (fun _ hb => hb.differentiableAt (by norm_num))
  have he : (fun b : E => fderiv ℝ (C ∘ U) (0,b) (1,0) - fderiv ℝ (C ∘ W) (0,b) (1,0)) =ᶠ[𝓝 0]
      (fun b => g b (Δ b)) := by
    filter_upwards [hCev] with b hb
    have hb' : DifferentiableAt ℝ C (W (0,b)) := by rwa [← hbase]
    rw [fderiv_comp (0,b) hb (hU.differentiable (by norm_num)).differentiableAt,
      fderiv_comp (0,b) hb' (hW.differentiable (by norm_num)).differentiableAt]
    simp only [g, Δ, ContinuousLinearMap.comp_apply, ← hbase, map_sub]
  have hdu : DifferentiableAt ℝ (fun b : E => fderiv ℝ (C ∘ U) (0,b) (1,0)) 0 := by
    have hu : ContDiffAt ℝ 2 (C ∘ U) (0,0) := hC.comp (0,0) hU.contDiffAt
    have hv : ContDiffAt ℝ 1 (fun b : E => fderiv ℝ (C ∘ U) (0,b)) 0 :=
      (hu.fderiv_right (by norm_num)).comp 0 (hh.of_le (by norm_num)).contDiffAt
    exact (hv.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1,0))
  have hdw : DifferentiableAt ℝ (fun b : E => fderiv ℝ (C ∘ W) (0,b) (1,0)) 0 := by
    have hC' : ContDiffAt ℝ 2 C (W (0,0)) := by rwa [← hbase]
    have hu : ContDiffAt ℝ 2 (C ∘ W) (0,0) := hC'.comp (0,0) hW.contDiffAt
    have hv : ContDiffAt ℝ 1 (fun b : E => fderiv ℝ (C ∘ W) (0,b)) 0 :=
      (hu.fderiv_right (by norm_num)).comp 0 (hh.of_le (by norm_num)).contDiffAt
    exact (hv.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1,0))
  have h := (hd.congr_of_eventuallyEq he).fderiv
  change fderiv ℝ ((fun b : E => fderiv ℝ (C ∘ U) (0,b) (1,0)) -
    (fun b : E => fderiv ℝ (C ∘ W) (0,b) (1,0))) 0 = 0 at h
  rw [fderiv_sub hdu hdw] at h
  exact sub_eq_zero.mp h

end MixedChain

section WilsonMixedJet

private theorem vertical_ray {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (f : ℝ × E → D) (hf : Differentiable ℝ f) (b : E) :
    fderiv ℝ f (0,b) (1,0) = deriv (fun t : ℝ => f (t,b)) 0 := by
  have h := deriv_ray hf (0,b) (1,0) 0
  simpa only [zero_smul,add_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,mul_one,smul_zero,zero_add] using h.symm

private theorem vertical_differentiable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (f : ℝ × E → D) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fun b : E => fderiv ℝ f (0,b) (1,0)) := by
  intro b
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h := (hf'.differentiable (by norm_num)).differentiableAt (x := (0,b))
  have hh : DifferentiableAt ℝ (fun z : E => ((0:ℝ),z)) b := by fun_prop
  exact (h.comp b hh).clm_apply (differentiableAt_const (1,0))

private theorem symmetric_quaternion_control (m : SU2WilsonCoordinates.Vector) :
    ContDiff ℝ 2 (fun p : ℝ × SU2WilsonCoordinates.Vector => quaternion
      (expChart ((p.1/2) • m) * expChart p.2 * expChart ((p.1/2) • m))) := by
  simp only [quaternion_mul]
  have hq := contDiff_quaternion_expChart.of_le (by simp : (2:ℕ∞ω) ≤ ω)
  have h1 : ContDiff ℝ 2 (fun p : ℝ × SU2WilsonCoordinates.Vector => quaternion (expChart ((p.1/2) • m))) := hq.comp (by fun_prop)
  exact (h1.mul (hq.comp contDiff_snd)).mul h1

private theorem differentiable_symmetric_velocity (m : SU2WilsonCoordinates.Vector) :
    Differentiable ℝ (fun b : SU2WilsonCoordinates.Vector => deriv (fun t : ℝ => quaternion
      (expChart ((t/2) • m) * expChart b * expChart ((t/2) • m))) 0) := by
  simp_rw [← vertical_ray _ ((symmetric_quaternion_control m).differentiable (by norm_num))]
  exact vertical_differentiable _ (symmetric_quaternion_control m)

private def ambientCost (F : C(NoiseConfig n j, ℝ)) (x : NoiseIndex n j → ℍ) : ℝ :=
  F (fun i => hemisphereChart (hemisphereCoordinate (x i)))

private theorem cost_eq_ambient_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : C(NoiseConfig n j, ℝ)) (U : E → NoiseConfig n j) (z : E)
    (hU : ∀ i, ContinuousAt (fun p => quaternion (U p i)) z)
    (hreg : ∀ i, 0 < (quaternion (U z i)).re) :
    (fun p => F (U p)) =ᶠ[𝓝 z] ambientCost F ∘ (fun p i => quaternion (U p i)) := by
  have h : ∀ᶠ p in 𝓝 z, ∀ i, 0 < (quaternion (U p i)).re := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun p => (quaternion (U p i)).re) z := realCLM.continuous.continuousAt.comp (hU i)
    exact hc.eventually (Ioi_mem_nhds (hreg i))
  filter_upwards [h] with p hp
  change F (U p) = F _
  congr 1
  funext i
  exact (hemisphereChart_coordinate (U p i) (hp i)).symm

private theorem contDiffAt_ambientCost (F : C(NoiseConfig n j, ℝ)) (x : NoiseIndex n j → ℍ)
    (hreg : ∀ i, 0 < (x i).re)
    (hF : ContDiff ℝ 2 (fun v : HistoryTangent n j => F (fun i => hemisphereChart (v i)))) :
    ContDiffAt ℝ 2 (ambientCost F) x := by
  let Q (q : NoiseIndex n j → ℍ) (i : NoiseIndex n j) := hemisphereCoordinate (q i)
  have hcoord : ContDiffAt ℝ 2 Q x := by
    apply contDiffAt_pi.mpr
    intro i
    have hi : ContDiffAt ℝ 2 hemisphereCoordinate (x i) :=
      (contDiffAt_hemisphereCoordinate (hreg i).ne').of_le (by simp)
    have he : ContDiff ℝ 2 (fun q : NoiseIndex n j → ℍ => q i) := contDiff_apply ℝ (fun _ => ℍ) i
    change ContDiffAt ℝ 2 (hemisphereCoordinate ∘ (fun q : NoiseIndex n j → ℍ => q i)) x
    exact hi.comp x he.contDiffAt
  exact hF.contDiffAt.comp x hcoord

private theorem mixedFDerivEventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ × E → ℝ} (he : f =ᶠ[𝓝 (0,0)] g) :
    fderiv ℝ (fun b : E => fderiv ℝ f (0,b) (1,0)) 0 =
      fderiv ℝ (fun b : E => fderiv ℝ g (0,b) (1,0)) 0 := by
  have ht : Tendsto (fun b : E => ((0:ℝ),b)) (𝓝 0) (𝓝 (0,0)) := (by fun_prop : ContinuousAt (fun b : E => ((0:ℝ),b)) 0).tendsto
  have hw : (fun b : E => fderiv ℝ f (0,b) (1,0)) =ᶠ[𝓝 0] (fun b : E => fderiv ℝ g (0,b) (1,0)) :=
    ((he.fderiv (𝕜 := ℝ)).comp_tendsto ht).mono (fun _ h => congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L (1,0)) h)
  exact hw.fderiv_eq

/-- At the aligned free origin the symmetric Haar translation gives
the mixed free derivative of the complete chart Hessian. -/
theorem translatedScoreOfCost_free_first (F : C(NoiseConfig n j, ℝ)) (a A : S → Vector)
    (ha : ∀ i, ‖a i‖ < Real.pi/2) (m b : Complement n j S → Vector)
    (hF : ContDiff ℝ 2 (fun v : HistoryTangent n j => F (fun i => hemisphereChart (v i))))
    (hchart : ContDiff ℝ 2 (fun v : HistoryTangent n j => F (fun i => expChart (v i)))) :
    fderiv ℝ (fun B => fderiv ℝ (rayCostOfCost F a A 1 m) (0,B) (1,0)) 0 b =
      fderiv ℝ (fderiv ℝ (fun v : HistoryTangent n j => F (fun i => expChart (v i))))
        (joinSelectedLinear S (a,0))
        (joinSelectedLinear S (0,b)) (joinSelectedLinear S (A,m)) := by
  let E := Complement n j S → SU2WilsonCoordinates.Vector
  let U (p : ℝ × E) : NoiseConfig n j := fill S (selectedPins S (a+p.1 • A))
    (translate 1 m p.1 (centeredFreeField 1 p.2))
  let W (p : ℝ × E) : NoiseConfig n j := fill S (selectedPins S (a+p.1 • A))
    (fun i => expChart (p.2 i+p.1 • m i))
  let q (x : NoiseConfig n j) (i : NoiseIndex n j) := quaternion (x i)
  let X := q ∘ U
  let Y := q ∘ W
  let C := ambientCost F
  let G (p : ℝ × E) := F (W p)
  have hQ := contDiff_quaternion_expChart.of_le (by simp : (2:ℕ∞ω) ≤ ω)
  have hu_pin (p : ℝ × E) (i : NoiseIndex n j) (hi : i ∈ S) :
      X p i = quaternion (expChart (a ⟨i,hi⟩ + p.1 • A ⟨i,hi⟩)) := by
    simp only [X,q,U,Function.comp_apply,fill,dite_eq_left hi,selectedPins,Pi.add_apply,Pi.smul_apply]
  have hw_pin (p : ℝ × E) (i : NoiseIndex n j) (hi : i ∈ S) :
      Y p i = quaternion (expChart (a ⟨i,hi⟩ + p.1 • A ⟨i,hi⟩)) := by
    simp only [Y,q,W,Function.comp_apply,fill,dite_eq_left hi,selectedPins,Pi.add_apply,Pi.smul_apply]
  have hu_free (p : ℝ × E) (i : NoiseIndex n j) (hi : i ∉ S) :
      X p i = quaternion (expChart ((p.1/2) • m ⟨i,hi⟩) * expChart (p.2 ⟨i,hi⟩) * expChart ((p.1/2) • m ⟨i,hi⟩)) := by
    simp only [X,q,U,Function.comp_apply,fill,dite_eq_right hi,translate,centeredFreeField,Pi.one_apply,inv_one,one_mul,mul_one]
  have hw_free (p : ℝ × E) (i : NoiseIndex n j) (hi : i ∉ S) :
      Y p i = quaternion (expChart (p.2 ⟨i,hi⟩+p.1 • m ⟨i,hi⟩)) := by
    simp only [Y,q,W,Function.comp_apply,fill,dite_eq_right hi]
  have hX : ContDiff ℝ 2 X := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i ∈ S
    · simp_rw [hu_pin _ i hi]
      exact hQ.comp (by fun_prop)
    · simp_rw [hu_free _ i hi]
      have ha : ContDiff ℝ 2 (fun p : ℝ × E => (p.1,p.2 ⟨i,hi⟩)) := contDiff_fst.prodMk
        ((contDiff_apply ℝ (fun _ => SU2WilsonCoordinates.Vector) (⟨i,hi⟩ : Complement n j S)).comp contDiff_snd)
      simpa only [Function.comp_def] using (symmetric_quaternion_control (m ⟨i,hi⟩)).comp ha
  have hY : ContDiff ℝ 2 Y := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i ∈ S
    · simp_rw [hw_pin _ i hi]
      exact hQ.comp (by fun_prop)
    · simp_rw [hw_free _ i hi]
      exact hQ.comp (by fun_prop)
  have hbase (B : E) : X (0,B) = Y (0,B) := by
    funext i
    by_cases hi : i ∈ S
    · rw [hu_pin _ _ hi,hw_pin _ _ hi]
    · rw [hu_free _ _ hi, hw_free _ _ hi]
      simp
  have hXreg (i : NoiseIndex n j) : 0 < (X (0,0) i).re := by
    by_cases hi : i ∈ S
    · rw [hu_pin _ _ hi, zero_smul,add_zero, ← scalar_eq_quaternion_re, scalar_expChart]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [norm_nonneg (a ⟨i,hi⟩),Real.pi_pos], ha _⟩
    · rw [hu_free _ _ hi]
      change 0 < (quaternion (expChart (((0:ℝ)/2) • m ⟨i,hi⟩) * expChart ((0:E) ⟨i,hi⟩) *
        expChart (((0:ℝ)/2) • m ⟨i,hi⟩))).re
      rw [show (0:E) ⟨i,hi⟩ = 0 from rfl]
      simp
  have hC := contDiffAt_ambientCost F (X (0,0)) hXreg hF
  have hYreg (i : NoiseIndex n j) : 0 < (Y (0,0) i).re := by
    rw [← hbase 0]
    exact hXreg i
  have hGev : G =ᶠ[𝓝 (0,0)] C ∘ Y :=
    cost_eq_ambient_eventually F W (0,0)
      (fun i => ((contDiff_pi.mp hY) i).continuous.continuousAt) hYreg
  have hUev : rayCostOfCost F a A 1 m =ᶠ[𝓝 (0,0)] C ∘ X :=
    cost_eq_ambient_eventually F U (0,0)
      (fun i => ((contDiff_pi.mp hX) i).continuous.continuousAt) hXreg
  let R (B : E) := fderiv ℝ X (0,B) (1,0)
  let T (B : E) := fderiv ℝ Y (0,B) (1,0)
  have hR := vertical_differentiable X hX
  have hT := vertical_differentiable Y hY
  have hv (Z : ℝ × E → NoiseIndex n j → ℍ) (hZ : ContDiff ℝ 2 Z) (B : E) (i : NoiseIndex n j) :
      fderiv ℝ Z (0,B) (1,0) i = deriv (fun s : ℝ => Z (s,B) i) 0 := by
    change (fderiv ℝ (fun p i => Z p i) (0,B) (1,0)) i = _
    rw [fderiv_pi (fun i => ((contDiff_pi.mp hZ) i).differentiable (by norm_num) (0,B))]
    exact vertical_ray _ (((contDiff_pi.mp hZ) i).differentiable (by norm_num)) B
  have hRT0 : R 0 = T 0 := by
    funext i
    change fderiv ℝ X (0,0) (1,0) i = fderiv ℝ Y (0,0) (1,0) i
    rw [hv X hX,hv Y hY]
    congr 2
    funext t
    by_cases hi : i ∈ S
    · rw [hu_pin _ _ hi,hw_pin _ _ hi]
    · rw [hu_free _ _ hi, hw_free _ _ hi]
      change quaternion (expChart ((t/2) • m ⟨i,hi⟩) * expChart ((0:E) ⟨i,hi⟩) *
        expChart ((t/2) • m ⟨i,hi⟩)) = quaternion (expChart ((0:E) ⟨i,hi⟩ + t • m ⟨i,hi⟩))
      rw [show (0:E) ⟨i,hi⟩ = 0 from rfl,zero_add,expChart_zero,mul_one]
      rw [← pow_two, ← expChart_half_square (t • m ⟨i,hi⟩),smul_smul,show (1/2:ℝ)*t=t/2 by ring]
  have hRTval (i : NoiseIndex n j) : fderiv ℝ (fun B => R B i) 0 = fderiv ℝ (fun B => T B i) 0 := by
    simp_rw [R,T,hv X hX,hv Y hY]
    by_cases hi : i ∈ S
    · simp_rw [hu_pin _ i hi,hw_pin _ i hi]
    · let l := m ⟨i,hi⟩
      let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Complement n j S => SU2WilsonCoordinates.Vector) ⟨i,hi⟩
      let F (v : SU2WilsonCoordinates.Vector) := deriv (fun t : ℝ => quaternion
        (expChart ((t/2) • l) * expChart v * expChart ((t/2) • l))) 0
      let P (v : SU2WilsonCoordinates.Vector) := fderiv ℝ (fun x : SU2WilsonCoordinates.Vector => quaternion (expChart x)) v l
      simp_rw [hu_free _ i hi,hw_free _ i hi,deriv_ray (hQ.differentiable (by norm_num))]
      simp only [zero_smul,add_zero]
      change fderiv ℝ (F ∘ p) 0 = fderiv ℝ (P ∘ p) 0
      have hF : DifferentiableAt ℝ F (p 0) := (differentiable_symmetric_velocity l).differentiableAt
      have hq1 : ContDiff ℝ 1 (fderiv ℝ (fun x : SU2WilsonCoordinates.Vector => quaternion (expChart x))) :=
        hQ.fderiv_right (by norm_num)
      have hP : DifferentiableAt ℝ P (p 0) :=
        ((hq1.differentiable (by norm_num)).differentiableAt).clm_apply (differentiableAt_const l)
      rw [fderiv_comp _ hF p.differentiableAt, fderiv_comp _ hP p.differentiableAt,p.fderiv]
      simp only [map_zero]
      congr 1
      apply ContinuousLinearMap.ext
      intro x
      have hD := ((hq1.differentiable (by norm_num)).differentiableAt (x := (0:SU2WilsonCoordinates.Vector))).hasFDerivAt
      have hh := hD.clm_apply (hasFDerivAt_const (x := (0:SU2WilsonCoordinates.Vector)) l)
      change HasFDerivAt P _ 0 at hh
      rw [hh.fderiv]
      simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
      exact symmetricTranslation_mixedAtZero l x
  have hd : HasFDerivAt (fun B : E => R B-T B) (0 : E →L[ℝ] (NoiseIndex n j → ℍ)) 0 := by
    apply hasFDerivAt_pi''
    intro i
    let ev : (NoiseIndex n j → ℍ) →L[ℝ] ℍ := ContinuousLinearMap.proj i
    have h₁ : DifferentiableAt ℝ (fun B : E => R B i) 0 := by
      change DifferentiableAt ℝ (ev ∘ R) 0
      exact ev.differentiableAt.comp (0:E) (hR 0)
    have h₂ : DifferentiableAt ℝ (fun B : E => T B i) 0 := by
      change DifferentiableAt ℝ (ev ∘ T) 0
      exact ev.differentiableAt.comp (0:E) (hT 0)
    have hi := h₁.hasFDerivAt.sub h₂.hasFDerivAt
    change HasFDerivAt (fun B => R B i - T B i) _ 0 at hi
    simpa only [hRTval i,sub_self,ContinuousLinearMap.comp_zero,Pi.sub_apply] using hi
  have hcost := (mixedFDerivEventuallyEq hUev).trans
    ((mixed_chain_eq C X Y hC hX hY hbase hRT0 hd).trans (mixedFDerivEventuallyEq hGev).symm)
  rw [hcost]
  let J := joinSelectedLinear S
  let b₀ := J (a,0)
  let h : E →L[ℝ] HistoryTangent n j := J.comp (ContinuousLinearMap.inr ℝ (S → SU2WilsonCoordinates.Vector) E)
  let d := J (A,m)
  let H (v : HistoryTangent n j) := F (fun i => expChart (v i))
  have hf : ContDiff ℝ 2 H := hchart
  have hG (t : ℝ) (B : E) : G (t,B) = H (b₀+h B+t • d) := by
    change F _ = F _
    congr 1
    funext i
    by_cases hi : i ∈ S
    · have h₁ : b₀ i = a ⟨i,hi⟩ := dite_eq_left hi
      have h₂ : h B i = 0 := dite_eq_left hi
      have h₃ : d i = A ⟨i,hi⟩ := dite_eq_left hi
      simp only [W,fill,dite_eq_left hi,selectedPins,Pi.add_apply,Pi.smul_apply,h₁,h₂,h₃,add_zero]
    · have h₁ : b₀ i = 0 := dite_eq_right hi
      have h₂ : h B i = B ⟨i,hi⟩ := dite_eq_right hi
      have h₃ : d i = m ⟨i,hi⟩ := dite_eq_right hi
      simp only [W,fill,dite_eq_right hi,Pi.add_apply,Pi.smul_apply,h₁,h₂,h₃,zero_add]
  have hgc : ContDiff ℝ 2 G := by
    have hGe : G = fun p => H (b₀+h p.2+p.1 • d) := funext fun ⟨t,B⟩ => hG t B
    rw [hGe]
    exact hf.comp (by fun_prop)
  have hg (B : E) : fderiv ℝ G (0,B) (1,0) = fderiv ℝ H (b₀+h B) d := by
    rw [vertical_ray G (hgc.differentiable (by norm_num))]
    simp_rw [hG _ B]
    rw [deriv_ray (hf.differentiable (by norm_num)),zero_smul,add_zero]
  rw [funext hg]
  have h0 : HasFDerivAt (fun B => b₀+h B) h 0 := h.hasFDerivAt.const_add b₀
  have hf1 : ContDiff ℝ 1 (fderiv ℝ H) := hf.fderiv_right (by norm_num)
  have hF := (hf1.differentiable (by norm_num)).differentiableAt (x := b₀+(h (0:E)))
  have h1 := (hF.hasFDerivAt.comp 0 h0).clm_apply (hasFDerivAt_const (x := (0:E)) d)
  change HasFDerivAt (fun B : E => fderiv ℝ H (b₀+h B) d) _ 0 at h1
  change fderiv ℝ (fun B : E => fderiv ℝ H (b₀+h B) d) 0 b = _
  have he := h1.fderiv
  rw [he]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply, map_zero, add_zero]
  rfl

/-- The mixed jet for the Wilson history cost specializes the
group-cost identity, including at nonzero selected pins. -/
theorem translatedScore_free_first (β α : ℝ) (V : Field n) (a A : S → Vector)
    (ha : ∀ i, ‖a i‖ < Real.pi/2) (m b : Complement n j S → Vector) :
    fderiv ℝ (fun B => fderiv ℝ (rayCost β α V a A 1 m) (0,B) (1,0)) 0 b =
      fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) (joinSelectedLinear S (a,0))
        (joinSelectedLinear S (0,b)) (joinSelectedLinear S (A,m)) := by
  apply translatedScoreOfCost_free_first (fixedCost n j β α V) a A ha m b
  · have hv (i : NoiseIndex n j) : ContDiff ℝ ω
        (fun v : HistoryTangent n j => quaternion (hemisphereChart (v i))) :=
      contDiff_hemisphereChart.comp (contDiff_apply ℝ (fun _ => Vector) i)
    exact (contDiff_fixedReferenceCost_all (X := HistoryTangent n j) n β α V j
      (fun _ => V) (fun v i => hemisphereChart (v i)) (fun _ => contDiff_const) hv).of_le (by simp)
  · exact (contDiff_fixedChartCost n j β α V).of_le (by simp)

/-- Positive bounds for the complete chart Hessian give a translated
score with zero linear free term and a controlled shift mass. -/
theorem exists_cancelled_scoreOfCost (F : C(NoiseConfig n j, ℝ)) (a A : S → Vector)
    (ha : ∀ i, ‖a i‖ < Real.pi/2)
    (hF : ContDiff ℝ 2 (fun v : HistoryTangent n j => F (fun i => hemisphereChart (v i))))
    (hchart : ContDiff ℝ 2 (fun v : HistoryTangent n j => F (fun i => expChart (v i))))
    {κ K : ℝ} (hκ : 0 < κ)
    (hLower : let H := fderiv ℝ (fderiv ℝ (fun v : HistoryTangent n j =>
        F (fun i => expChart (v i)))) (joinSelectedLinear S (a,0))
      ∀ W, κ * coordinateMass W ≤ H W W)
    (hUpper : let H := fderiv ℝ (fderiv ℝ (fun v : HistoryTangent n j =>
        F (fun i => expChart (v i)))) (joinSelectedLinear S (a,0))
      H (joinSelectedLinear S (A,0)) (joinSelectedLinear S (A,0)) ≤ K * coordinateMass A) :
    ∃ m : Complement n j S → Vector,
      fderiv ℝ (fun B => fderiv ℝ (rayCostOfCost F a A 1 m) (0,B) (1,0)) 0 = 0 ∧
      κ * (coordinateMass A + coordinateMass m) ≤ K * coordinateMass A := by
  let H := fderiv ℝ (fderiv ℝ (fun v : HistoryTangent n j =>
    F (fun i => expChart (v i)))) (joinSelectedLinear S (a,0))
  have hsym : ∀ X Y, H X Y = H Y X := fun X Y =>
    (hchart.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq X Y
  obtain ⟨m, hm, hmass⟩ := exists_stationary_shift_of_bounds S H hsym hκ hLower A hUpper
  refine ⟨m, ?_, hmass⟩
  apply ContinuousLinearMap.ext
  intro Z
  rw [translatedScoreOfCost_free_first F a A ha m Z hF hchart, zero_apply]
  exact (hsym _ _).trans (hm Z)

/-- A single complementary shift cancels the linear free response of
the actual score and preserves the aligned contact bound. -/
theorem exists_cancelled_aligned_score {β α : ℝ} {V : Field n} (R : HistoryBounds n j α β V)
    (a A : S → Vector) (ha : ∀ i, ‖a i‖ ≤ R.radius) (hκ : 0 < β*R.lowerRate-64*Real.exp 2) :
    ∃ m : Complement n j S → Vector,
      fderiv ℝ (fun B => fderiv ℝ (rayCost β α V a A 1 m) (0,B) (1,0)) 0 = 0 ∧
      (β*R.lowerRate-64*Real.exp 2)*(coordinateMass A+coordinateMass m) ≤
        deriv (deriv (fun t : ℝ => rayCost β α V a A 1 m (t,0))) 0 ∧
      (β*R.lowerRate-64*Real.exp 2)*(coordinateMass A+coordinateMass m) ≤
        (β*R.upperRate+64*Real.exp 2)*coordinateMass A := by
  let b := joinSelectedLinear S (a,0)
  have hb (i : NoiseIndex n j) : ‖b i‖ ≤ R.radius := by
    by_cases hi : i ∈ S
    · rw [show b i = a ⟨i,hi⟩ from dite_eq_left hi]
      exact ha _
    · rw [show b i = 0 from dite_eq_right hi,norm_zero]
      exact R.radius_pos.le
  have ha' (i : S) : ‖a i‖ < Real.pi/2 := by linarith only [ha i,R.radius_le,Real.two_le_pi]
  obtain ⟨m, hm, hmass⟩ := exists_curved_stationary_shift R S b hb hκ A
  refine ⟨m, ?_, ?_, hmass⟩
  · apply ContinuousLinearMap.ext
    intro Z
    rw [translatedScore_free_first β α V a A ha',zero_apply]
    have h := (contDiff_fixedChartCost n j β α V).contDiffAt (x := b)
    rw [(h.isSymmSndFDerivAt (by simp)).eq]
    exact hm Z
  · rw [← coordinateMass_joinSelected S A m]
    exact aligned_contact_lower R a A ha m

end WilsonMixedJet

end ActualMixedResponse

section FactorRays

open StrongCouplingCrossing (holonomy linkAt)
open SU2WilsonAveragedFixedRoot (fixedRootMap referenceFamily)
open SU2WilsonAveragedLaplace (finestField)
open SU2WilsonAveragedHaarHistory (contDiff_mean_section)
open SU2WilsonAveragedRelativeEntropy (contDiff_finest_fixedReference)
open SU2WilsonAveragedSmallFieldVariance (groupFinePlaquetteMark)
open SU2WilsonBlockIntegration.Thermal (potential_eq)

theorem contDiff_factorValue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β α : ℝ) (V : Field n) (u : X → NoiseConfig n j)
    (hu : ∀ i, ContDiff ℝ ω (fun x => quaternion (u x i))) (f : FactorIndex n j) :
    ContDiff ℝ ω (fun x => factorValue n j β α V f (u x)) := by
  cases f with
  | inl p =>
    let U (x : X) := finestField n j (fixedRootMap n j V (u x))
    have h (i : Fin 4) := contDiff_finest_fixedReference n V j u hu (linkAt p i)
    have h₂ := (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (h 2)
    have h₃ := (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (h 3)
    have hq : ContDiff ℝ ω (fun x => quaternion (holonomy (fun i => U x (linkAt p i)))) := by
      simpa only [holonomy,quaternion_mul,U,SU2WilsonAveragedLinearization.quaternion_inv_star,
        Function.comp_def,starL'_apply] using (((h 0).mul (h 1)).mul h₂).mul h₃
    simp only [factorValue,groupFinePlaquetteMark,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,potential_eq,scalar_eq_quaternion_re]
    exact contDiff_const.mul (contDiff_const.sub (realCLM.contDiff.comp hq))
  | inr f =>
    induction j with
    | zero =>
      exact contDiff_relativeKernelCost_all (α*β) _ _
        (contDiff_mean_section (fun _ : X => V) u (fun _ => contDiff_const) hu f) contDiff_const
    | succ j ih =>
      cases f with
      | inl k => exact ih (fun x i => u x (.inl i)) (fun i => hu (.inl i)) k
      | inr l =>
        exact contDiff_relativeKernelCost_all (α*β) _ _
          (contDiff_mean_section (fun _ : X => referenceFamily n V (j+1))
            (fun x i => u x (.inr i)) (fun _ => contDiff_const) (fun i => hu (.inr i)) l)
          (contDiff_finest_fixedReference n V j
            (fun x i => u x (.inl i)) (fun i => hu (.inl i)) l)

private theorem contDiff_quaternion_pinnedRay {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a A : S → Vector) (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (t : X → ℝ) (ht : ContDiff ℝ ω t) (u : X → (Complement n j S → SU2))
    (hu : ∀ i, ContDiff ℝ ω (fun x => quaternion (u x i))) (i : NoiseIndex n j) :
    ContDiff ℝ ω (fun x => quaternion (pinnedRay a A c m (t x) (u x) i)) := by
  by_cases hi : i ∈ S
  · simp only [pinnedRay,fill,dite_eq_left hi,selectedPins,Pi.add_apply,Pi.smul_apply]
    exact contDiff_quaternion_expChart.comp (contDiff_const.add (ht.smul contDiff_const))
  · simp only [pinnedRay,fill,dite_eq_right hi,translate,quaternion_mul]
    have hx : ContDiff ℝ ω (fun x => quaternion (expChart ((t x/2) • m ⟨i,hi⟩))) :=
      contDiff_quaternion_expChart.comp ((ht.div_const 2).smul contDiff_const)
    exact (hx.mul (hu ⟨i,hi⟩)).mul ((contDiff_const.mul hx).mul contDiff_const)

/-- A factor on the translated ray based at a free group configuration. -/
def factorGroupRay (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (f : FactorIndex n j) (u : Complement n j S → SU2) (t : ℝ) : ℝ :=
  factorValue n j β α V f (pinnedRay a A c m t u)

/-- The actual factors in the translated logarithmic cost. -/
def rayFactor (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (f : FactorIndex n j) (p : ℝ × (Complement n j S → Vector)) : ℝ :=
  factorGroupRay β α V a A c m f (centeredFreeField c p.2) p.1

theorem contDiff_rayFactor (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector) (f : FactorIndex n j) :
    ContDiff ℝ ω (rayFactor β α V a A c m f) :=
  contDiff_factorValue β α V _ (contDiff_quaternion_pinnedRay a A c m _ contDiff_fst _ (fun i => by
    simp only [centeredFreeField,quaternion_mul]
    exact (contDiff_quaternion_expChart.comp (by fun_prop)).mul contDiff_const)) f

/-- The first two ray derivatives are continuous marks on the full
free Haar space. Local quaternion charts about each free field suffice. -/
theorem continuous_factorGroupRay_jets (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector) (f : FactorIndex n j) :
    Continuous (fun u => deriv (factorGroupRay β α V a A c m f u) 0) ∧
      Continuous (fun u => deriv (deriv (factorGroupRay β α V a A c m f u)) 0) := by
  let U := Complement n j S → SU2
  let B := Complement n j S → Vector
  let H := factorGroupRay β α V a A c m f
  have heach (u : U) :
      ContinuousAt (fun v => deriv (H v) 0) u ∧
      ContinuousAt (fun v => deriv (deriv (H v)) 0) u := by
    let x (b : B) : U := fun i => hemisphereChart (b i)*u i
    let G (p : ℝ × B) := H (x p.2) p.1
    have hG : ContDiff ℝ ω G :=
      contDiff_factorValue β α V _
        (contDiff_quaternion_pinnedRay a A c m _ contDiff_fst _ (fun i => by
          simp only [x,quaternion_mul]
          exact (contDiff_hemisphereChart.comp (by fun_prop)).mul contDiff_const)) f
    let L (b : B) : ℝ × B := (0,b)
    let d : ℝ × B := (1,0)
    have hL : Continuous L := continuous_const.prodMk continuous_id
    have hfirst : Continuous (fun b : B => deriv (H (x b)) 0) := by
      have he (b : B) : fderiv ℝ G (L b) d = deriv (H (x b)) 0 := by
        simpa only [G,L,d] using vertical_ray G (hG.differentiable (by simp)) b
      simp_rw [← he]
      exact ((hG.continuous_fderiv (by simp)).comp hL).clm_apply continuous_const
    have hsecond : Continuous (fun b : B => deriv (deriv (H (x b))) 0) := by
      have he (b : B) :
          fderiv ℝ (fderiv ℝ G) (L b) d d = deriv (deriv (H (x b))) 0 := by
        have hh := deriv2_ray_at (hG.contDiffAt (x := L b) |>.of_le (by simp)) d
        simpa only [G,L,d,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,
          smul_zero,zero_add,add_zero] using hh.symm
      simp_rw [← he]
      have hd := (hG.fderiv_right (m := ω) (by simp)).continuous_fderiv (by simp)
      exact (((hd.comp hL).clm_apply continuous_const).clm_apply continuous_const)
    let q (v : U) (i : Complement n j S) := quaternion (v i*(u i)⁻¹)
    let b (v : U) : B := fun i => hemisphereCoordinate (q v i)
    have hq (i : Complement n j S) : Continuous (fun v : U => q v i) :=
      SU2WilsonCoordinates.continuous_quaternion.comp ((continuous_apply i).mul continuous_const)
    have hq₀ (i : Complement n j S) : q u i = 1 := by
      change quaternion (u i*(u i)⁻¹) = 1
      rw [mul_inv_cancel,SU2WilsonCoordinates.quaternion_one]
    have hb : ContinuousAt b u := by
      apply continuousAt_pi.2
      intro i
      apply ContinuousAt.comp (f := fun v : U => q v i)
        (g := hemisphereCoordinate) _ (hq i).continuousAt
      apply (contDiffAt_hemisphereCoordinate _).continuousAt
      rw [hq₀]
      norm_num
    have hp (i : Complement n j S) : ∀ᶠ v in 𝓝 u, 0 < (q v i).re := by
      have h := (realCLM.continuous.comp (hq i)).continuousAt (x := u)
      have h' : ∀ᶠ r : ℝ in 𝓝 (realCLM (q u i)), 0 < r := by
        change Set.Ioi 0 ∈ 𝓝 (q u i).re
        rw [hq₀,Quaternion.re_one]
        exact Ioi_mem_nhds zero_lt_one
      exact h.tendsto.eventually h'
    have hEq : (fun v => x (b v)) =ᶠ[𝓝 u] id := by
      filter_upwards [Filter.eventually_all.mpr hp] with v hv
      funext i
      change hemisphereChart (hemisphereCoordinate (quaternion (v i*(u i)⁻¹)))*u i = v i
      rw [hemisphereChart_coordinate _ (hv i)]
      group
    constructor
    · exact (hfirst.continuousAt.comp (f := b) hb).congr
        (hEq.mono (fun v hv => congrArg (fun z => deriv (H z) 0) hv))
    · exact (hsecond.continuousAt.comp (f := b) hb).congr
        (hEq.mono (fun v hv => congrArg (fun z => deriv (deriv (H z)) 0) hv))
  exact ⟨continuous_iff_continuousAt.mpr (fun u => (heach u).1),
    continuous_iff_continuousAt.mpr (fun u => (heach u).2)⟩

theorem rayCost_eq_sum_rayFactor (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (p : ℝ × (Complement n j S → Vector)) :
    rayCost β α V a A c m p = ∑ f, rayFactor β α V a A c m f p :=
  fixedCost_eq_sum_factorValue _ _ _ _ _ _

/-- A factor along the translated ray depends only on free fields in its support. -/
theorem rayFactor_free_depends (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector) (f : FactorIndex n j)
    (B D : Complement n j S → Vector)
    (h : ∀ i : Complement n j S, i.val ∈ factorSupport n j f → B i = D i) :
    ∀ t, rayFactor β α V a A c m f (t,B) = rayFactor β α V a A c m f (t,D) := by
  intro t
  apply factorValue_depends
  intro i hi
  by_cases hs : i ∈ S
  · simp only [pinnedRay,fill,dite_eq_left hs]
  · simp only [pinnedRay,fill,dite_eq_right hs,translate,centeredFreeField,h ⟨i,hs⟩ hi]

end FactorRays

theorem contDiff_rayCost (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector) :
    ContDiff ℝ ω (rayCost β α V a A c m) := by
  rw [funext (rayCost_eq_sum_rayFactor β α V a A c m)]
  exact ContDiff.sum (fun f _ => contDiff_rayFactor β α V a A c m f)

/-- Every derivative of the actual translated cost is the sum of the
derivatives of the original Wilson and normalized kernel factors. -/
theorem iteratedFDeriv_rayCost (β α : ℝ) (V : Field n) (a A : S → Vector)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (k : ℕ) (p : ℝ × (Complement n j S → Vector)) :
    iteratedFDeriv ℝ k (rayCost β α V a A c m) p =
      ∑ f, iteratedFDeriv ℝ k (rayFactor β α V a A c m f) p := by
  rw [funext (rayCost_eq_sum_rayFactor β α V a A c m)]
  exact iteratedFDeriv_fun_sum_apply (fun f _ =>
    ((contDiff_rayFactor β α V a A c m f).of_le (by simp)).contDiffAt)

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
    simp only [H, rayCost, pinnedRay, zero_smul, add_zero, translate_zero, W, u, fixedWeight, ContinuousMap.coe_mk]
  simp_rw [he]
  have hu : Measurable u := (continuous_fill S a).measurable
  exact congrArg₂ (· / ·)
    (hi (fun v => W (u v)*F (u v)) ((W.continuous.measurable.comp hu).mul (hF.comp hu)))
    (hi (fun v => W (u v)) (W.continuous.measurable.comp hu))

variable (S)

/-- The literal selected Haar partition for a group cost, including an
interaction or source carried by that cost. -/
def selectedPartitionOfCost (F : C(NoiseConfig n j, ℝ)) (a : S → Vector) : ℝ :=
  ∫ u, Real.exp (-F (fill S (selectedPins S a) u))

/-- The selected log density for a group cost, up to its constant
normalizer. -/
def selectedLogCostOfCost (F : C(NoiseConfig n j, ℝ)) (a : S → Vector) : ℝ :=
  -Real.log (selectedPartitionOfCost S F a) + ∑ i, haarPotential (a i)

variable {S}

/-- Signed second derivative with an arbitrary smooth translated group
cost. Both the score law and the partition use the entire same cost. -/
theorem selectedLogCostOfCost_signed_second (F : C(NoiseConfig n j, ℝ)) (a A : S → Vector)
    (ha : ∀ i, ‖a i‖ < Real.pi)
    (c : Complement n j S → SU2) (m : Complement n j S → Vector)
    (hH : ContDiff ℝ 2 (rayCostOfCost F a A c m)) :
    let H := rayCostOfCost F a A c m
    let μ := law (fun B => H (0,B))
    deriv (deriv (fun t : ℝ => selectedLogCostOfCost S F (a+t • A))) 0 =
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
  let : IsLocallyFiniteMeasure (volume : Measure (Complement n j S → Vector)) :=
    IsFiniteMeasure.toIsLocallyFiniteMeasure _
  change ContDiff ℝ 2 H at hH
  have hK : IsCompact K := isCompact_closedBall _ _
  have hν : ν.restrict K = ν := Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  let W (b : S → Vector) : C(Complement n j S → SU2, ℝ) :=
    ⟨fun u => Real.exp (-F (fill S (selectedPins S b) u)),
      (F.continuous.comp (continuous_fill S b)).neg.rexp⟩
  have hW (b : S → Vector) : 0 < selectedPartitionOfCost S F b :=
    partition_pos MeasureTheory.MeasureSpace.volume (W b) (fun _ => Real.exp_pos _)
  have he (t : ℝ) : (∫ B in K, Real.exp (-H (t,B))) =
      selectedPartitionOfCost S F (a+t • A) := by
    change (∫ B, Real.exp (-H (t,B)) ∂ν.restrict K) = _
    let v := translate c m t ∘ centeredFreeField c
    have hm : MeasurePreserving v ν (volume : Measure (Complement n j S → SU2)) :=
      (measurePreserving_translate c m t).comp (measurePreserving_centeredFreeField c)
    change (∫ B, W (a+t • A) (v B) ∂ν.restrict K) = ∫ u, W (a+t • A) u
    rw [hν]
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable (W (a+t • A)).continuous.aestronglyMeasurable]
  have hp (t : ℝ) : 0 < ∫ B in K, Real.exp (-H (t,B)) :=
    (he t).symm ▸ hW (a+t • A)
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
  have hscore : Continuous (fun B => fderiv ℝ H (0,B) (1,0)) :=
    ((hH.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  rw [covariance_self hscore.aemeasurable] at hh
  change deriv (deriv (fun t => selectedLogCostOfCost S F (a+t • A))) 0 = _ - _ + deriv (deriv J) 0
  have hsum := Mettapedia.Analysis.deriv_deriv_linearCombination hZ.contDiffAt hJ 1 1
  simp only [one_mul] at hsum
  have hcost : (fun t => selectedLogCostOfCost S F (a+t • A)) = fun t => Z t+J t := by
    funext t
    simp only [selectedLogCostOfCost, Z, J, he, Pi.add_apply, Pi.smul_apply]
  rw [hcost, hsum]
  have hZ2 : deriv (deriv Z) 0 = fderiv ℝ (fderiv ℝ Z) 0 1 1 := by
    simpa only [smul_eq_mul, mul_one, zero_add] using deriv2_ray_at (B := (0:ℝ)) hZ.contDiffAt (1:ℝ)
  rw [hZ2]
  have hswap (x y z : ℝ) (h : x = y-z) : z = y-x := by linarith
  exact congrArg (· + deriv (deriv J) 0) (hswap _ _ _ hh)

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
        deriv (deriv (fun t : ℝ => ∑ i, haarPotential (a i+t • A i))) 0 :=
  selectedLogCostOfCost_signed_second (fixedCost n j β α V) a A ha c m
    ((contDiff_rayCost β α V a A c m).of_le (by simp))

section WindingSource

open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAveragedFixedRoot (fixedRootMap continuous_fixedRootMap)
open SU2WilsonAveragedRelativeEntropy (coarsestField continuous_coarsestField)
open WilsonKineticWinding (integerEnergy continuous_integerEnergy)

/-- Whole-group history cost with the complete selected current
energy inserted at the stated source strength. -/
def sourcedHistoryCost (β α β' t : ℝ) (V : Field n) (k : ℕ)
    (T : Finset (StrongCouplingCrossing.Plaquette 4 (doubleIndex n))) : C(NoiseConfig n j, ℝ) :=
  ⟨fun u => fixedCost n j β α V u - (t * β') *
      integerEnergy k T (coarsestField n j (fixedRootMap n j V u)),
    (fixedCost n j β α V).continuous.sub (continuous_const.mul
      ((continuous_integerEnergy k T).comp ((continuous_coarsestField n j).comp
        (continuous_fixedRootMap n V j))))⟩

/-- The selected partition of the sourced cost is the literal Wilson
weight times the complete source on the same complementary variables. -/
theorem selectedPartition_sourcedHistoryCost (β α β' t : ℝ) (V : Field n) (k : ℕ)
    (T : Finset (StrongCouplingCrossing.Plaquette 4 (doubleIndex n))) (a : S → Vector) :
    selectedPartitionOfCost S (sourcedHistoryCost β α β' t V k T) a =
      ∫ u, selectedWeight S β α V a u * Real.exp ((t * β') *
        integerEnergy k T (coarsestField n j (fixedRootMap n j V (fill S (selectedPins S a) u)))) := by
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    change Real.exp (-(fixedCost n j β α V _ - _)) = Real.exp (-fixedCost n j β α V _) * _
    rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add]
    rfl

end WindingSource

end Mettapedia.QuantumTheory.YangMills.WilsonSelectedHistoryResponse
