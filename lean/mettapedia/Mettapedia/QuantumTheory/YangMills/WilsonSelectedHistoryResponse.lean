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
open scoped Classical ContDiff Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonSelectedHistoryResponse

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart expChart_zero expChart_half_square continuous_expChart
  quaternion quaternion_expChart quaternion_mul imaginaryL imaginaryL_apply logHaar measurePreserving_pi_expChart haarPotential contDiffAt_haarPotential
  productJacobian productJacobian_pos log_productJacobian logDomain)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight fixedChart)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedLaplace (relativeDensity relativeDensity_pos)
open SU2WilsonAveragedRelativeEntropy (pi_logHaar_ae_closedBall joinSelectedLinear)
open SU2WilsonAveragedSmallFieldHessian (contDiff_quaternion_expChart deriv2_ray deriv2_ray_at fixedChartCost)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open WilsonCurrentScoreNormalForm (Complement)
open WilsonHaarCompensation (contDiff_fixedReferenceCost_all contDiff_fixedChartCost law)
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

private theorem coordinateMass_joinSelected (S : Finset (NoiseIndex n j))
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

/-- The free block of the actual raw curved Wilson Hessian has an
orthogonal lift. The joint squared mass is controlled by the ratio of
its certified upper and lower diagonal bounds. -/
theorem exists_curved_stationary_shift (R : HistoryBounds n j α β V)
    (S : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (hb : ∀ i, ‖b i‖ ≤ R.radius)
    (hκ : 0 < β*R.lowerRate-64*Real.exp 2) (A : S → Vector) :
    let H := fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) b
    ∃ m : Complement n j S → Vector,
      (∀ Z : Complement n j S → Vector, H (joinSelectedLinear S (A,m)) (joinSelectedLinear S (0,Z)) = 0) ∧
      (β*R.lowerRate-64*Real.exp 2)*(coordinateMass A+coordinateMass m) ≤
        (β*R.upperRate+64*Real.exp 2)*coordinateMass A := by
  intro H
  let κ := β*R.lowerRate-64*Real.exp 2
  let J := joinSelectedLinear S
  let E := Complement n j S → Vector
  let L : E →L[ℝ] HistoryTangent n j := J.comp (ContinuousLinearMap.inr ℝ (S → Vector) E)
  let K := H.bilinearComp L L
  have hF := (contDiff_fixedChartCost n j β α V).of_le (by simp : (2:ℕ∞ω) ≤ ω)
  have hLower (W : HistoryTangent n j) : κ*coordinateMass W ≤ H W W := by
    change _ ≤ fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) b W W
    rw [← deriv2_ray_at hF.contDiffAt]
    exact R.raw_second_lower b W hb
  have hm₀ : coordinateMass (0 : S → Vector) = 0 := by simp [coordinateMass]
  have hpos (x : E) (hx : x ≠ 0) : 0 < K x x := by
    have h := hLower (L x)
    change κ*coordinateMass (J (0,x)) ≤ K x x at h
    rw [coordinateMass_joinSelected S,hm₀,zero_add] at h
    exact (mul_pos hκ (coordinateMass_pos hx)).trans_le h
  obtain ⟨m,hm⟩ := exists_bilinear_solve K hpos (-((H (J (A,0))).comp L))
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
  have hsym : H y x = H x y := (hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
  have he : H (J (A,0)) (J (A,0)) = H x x + H y y := by
    have hd : J (A,0) = x-y := eq_sub_of_add_eq hj
    rw [hd]
    simp only [map_sub, sub_apply, hsym, hstat', sub_zero, zero_sub, sub_neg_eq_add]
  have hy : 0 ≤ H y y := (mul_nonneg hκ.le (sum_nonneg (fun i _ => sq_nonneg ‖y i‖))).trans (hLower y)
  have hU : H (J (A,0)) (J (A,0)) ≤ (β*R.upperRate+64*Real.exp 2)*coordinateMass (J (A,0)) :=
    by
      change fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) b (J (A,0)) (J (A,0)) ≤ _
      rw [← deriv2_ray_at hF.contDiffAt]
      exact (R.raw_second_bounds b (J (A,0)) hb).2
  rw [coordinateMass_joinSelected S,show coordinateMass (0 : E)=0 by simp [coordinateMass,E],add_zero] at hU
  have hx := hLower x
  change κ*coordinateMass (J (A,m)) ≤ H x x at hx
  rw [coordinateMass_joinSelected S] at hx
  exact hx.trans ((le_add_of_nonneg_right hy).trans (he.symm.le.trans hU))

end CurvedSchur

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
