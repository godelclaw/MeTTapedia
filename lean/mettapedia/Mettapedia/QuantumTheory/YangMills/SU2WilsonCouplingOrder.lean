import Mettapedia.QuantumTheory.YangMills.SU2WilsonDyadicReserve
import Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy

/-!
# Comparing generated Wilson densities at two inverse couplings

The radial normalizer has a signed response to the coupling. The Ward
identity gives a scalar equation for the susceptibility. It lets us keep
the kernel normalization at both couplings on every lattice.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonCouplingOrder

open SU2WilsonBlockPilot SU2WilsonAveragedKernel SU2WilsonAveragedHessian
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedThermalResponse (radial_ward radialMean_nonneg)
open WilsonFiniteKernelExtraction (coefficient)
open SU2WilsonAveragedClassical

private def m (t : ℝ) := radialMean t 1

private lemma md (t : ℝ) : HasDerivAt m (radialVariance t) t := by
  have he : m = radialMean 1 := funext (fun z => by rw [m,radialMean_scale 1 z,one_mul])
  rw [he]
  simpa only [one_mul] using hasDerivAt_radialMean_variance 1 t

private lemma ode (t : ℝ) :
    t * radialVariance t = t * (1 - m t ^ 2) - 3 * m t := by
  have h := radial_ward t
  have hz := (radialZ_pos t 1).ne'
  unfold radialVariance m radialMean
  field_simp
  linear_combination -(radialZ t 1) * h

private def D (t : ℝ) := 1 + 2 * m t - t * (1 - m t ^ 2)

private lemma D_deriv (t : ℝ) :
    HasDerivAt D (2 * radialVariance t - (1 - m t ^ 2 - t * (2 * m t * radialVariance t))) t := by
  convert! (((md t).const_mul 2).const_add 1).sub
    ((hasDerivAt_id' t).mul (((md t).pow 2).const_sub 1)) using 1
  norm_num
  ring

private lemma D_pos_deriv (t : ℝ) (ht : 0 < t) (hd : D t < 0) : 0 < deriv D t := by
  have hm : 0 ≤ m t := radialMean_nonneg ht.le (by norm_num)
  have he : m t ≤ 1 := radialMean_le_one _ _
  have hx : (1 + m t) * t * deriv D t =
      1 - m t - (1 + 3*m t + 2*t*m t*(1 + m t))*D t := by
    rw [(D_deriv t).deriv]
    unfold D
    linear_combination 2*(1+m t)*(1+t*m t)*ode t
  have ha := mul_neg_of_pos_of_neg (by positivity : 0 < 1+3*m t+2*t*m t*(1+m t)) hd
  exact pos_of_mul_pos_right (hx.symm ▸ sub_pos.mpr (ha.trans_le (sub_nonneg.mpr he)))
    (by positivity)


private lemma positive_slope {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h0 : 0 ≤ f 0) (hd : ∀ t, 0 < t → f t < 0 → 0 < deriv f t)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  by_contra! h
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) hf.continuous.continuousOn
  have hn : f t < 0 := (hm (right_mem_Icc.mpr hs)).trans_lt h
  have hp : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hn.not_ge h0)
  have htend := (hf t).hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun _ hx => (ne_of_lt hx)))
  have he : ∀ᶠ u in 𝓝[<] t, 0 < slope f t u :=
    htend.eventually (lt_mem_nhds (hd t hp hn))
  obtain ⟨u,hu,hu'⟩ := (he.and (eventually_mem_set.mpr (Ico_mem_nhdsLT hp))).exists
  rw [slope_comm] at hu
  exact ((slope_pos_iff hu'.2).mp hu).not_ge (hm (show u ∈ Icc 0 s from
    ⟨hu'.1,hu'.2.le.trans ht.2⟩))

private lemma D_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ D s := by
  apply positive_slope (fun t => (D_deriv t).differentiableAt) _ D_pos_deriv hs
  have hu : 0 ≤ m 0 := radialMean_nonneg le_rfl (by norm_num)
  unfold D
  linarith

private lemma coefficient_deriv (s : ℝ) : HasDerivAt coefficient (D s) s := by
  convert! (hasDerivAt_id' s).mul ((md s).const_sub 1) using 1
  unfold D
  linarith only [ode s]

/-- The angular cost of a unit-center Haar kernel increases with its
precision, including the region close to the Haar law itself. -/
theorem coefficient_mono : MonotoneOn coefficient (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s _ => (coefficient_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => (coefficient_deriv s).differentiableAt.differentiableWithinAt)
  intro s hs
  rw [(coefficient_deriv s).deriv]
  exact D_nonneg (interior_subset hs)

/-- At fixed radius, raising the precision can only increase the
normalizer correction. This includes a vanishing path average. -/
theorem normalizer_mono {s t r : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hr : 0 ≤ r) (hu : r ≤ 1) :
    radialRemainder s r ≤ radialRemainder t r := by
  let f (z : ℝ) := radialRemainder s z - radialRemainder t z
  have hf (z : ℝ) := (hasDerivAt_radialRemainder s z).sub (hasDerivAt_radialRemainder t z)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z _ => (hf z).continuousAt.continuousWithinAt)
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [interior_Ici] at hz
    have hz' : 0 < z := hz
    rw [(hf z).deriv]
    apply nonneg_of_mul_nonneg_right _ hz'
    have h := coefficient_mono (show s*z ∈ Ici 0 from mul_nonneg hs hz'.le)
      (show t*z ∈ Ici 0 from mul_nonneg (hs.trans ht) hz'.le) (mul_le_mul_of_nonneg_right ht hz'.le)
    rw [coefficient,coefficient,←radialMean_scale,←radialMean_scale] at h
    linarith only [h]
  have he := hm (mem_Ici.mpr hr) (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 1)) hu
  simpa [f,radialRemainder, sub_nonpos] using he

theorem cost_increment {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) :
    (t-s) * (‖q‖ - pairing v q) ≤ relativeKernelCost t q v - relativeKernelCost s q v := by
  rw [relativeKernelCost_eq,relativeKernelCost_eq]
  linarith only [normalizer_mono hs ht (norm_nonneg q) hq]


open SU2WilsonAveragedPaths (mean norm_mean_le)
open SU2WilsonAveragedLaplace
open WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo (totalAction)
open SU2WilsonDyadicReserve
open StrongCouplingCrossing (Link Plaquette)
open Finset (sum_le_sum univ mul_sum sum_sub_distrib)

variable {n : ℕ} {a b α : ℝ} (V : SU2WilsonAveragedBlock.Field n)

theorem joint_increment (ha : 0 ≤ a) (hb : a ≤ b) (hα : 0 ≤ α)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    (b-a)*classicalAction α V U ≤ jointCost b α V U - jointCost a α V U := by
  have he := sum_le_sum (s := (univ : Finset (Link 4 n))) (fun e _ =>
    cost_increment (mul_nonneg hα ha) (mul_le_mul_of_nonneg_left hb hα)
      (norm_mean_le U e) (V e))
  rw [← mul_sum] at he
  conv_rhs at he => rw [sum_sub_distrib]
  unfold classicalAction softPenalty jointCost
  linarith only [he]

/-- Comparison on the same history, with arbitrary background,
volume and number of integrations. -/
theorem history_increment (ha : 0 ≤ a) (hb : a ≤ b) (hα : 0 ≤ α)
    (j : ℕ) (y : History n j) :
    (b-a) * historyAction n j α (V,y) ≤
      historyCost n j b α (V,y) - historyCost n j a α (V,y) := by
  induction j with
  | zero =>
    rw [historyCost_zero,historyCost_zero]
    exact joint_increment V ha hb hα y
  | succ j ih =>
    rw [historyCost_succ,historyCost_succ,historyAction_succ]
    linarith only [joint_increment (finestField n j y.2) ha hb hα y.1,ih y.2]

/-- Ratios of actual integrated densities, with the vacuum factor
removed at the aligned unit kernel on each coarse link. -/
theorem integrated_increment (ha : 0 ≤ a) (hb : a ≤ b) (hα : 0 ≤ α)
    (j : ℕ) {L : ℝ} (hl : ∀ y, L ≤ historyAction n j α (V,y)) :
    relativeDensity n j b α V ≤ Real.exp (-(b-a)*L) * relativeDensity n j a α V := by
  rw [← integral_exp_neg_historyCost,← integral_exp_neg_historyCost,← integral_const_mul]
  have hi (s : ℝ) : Integrable (fun y => Real.exp (-historyCost n j s α (V,y)))
      (historyMeasure n j) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  refine integral_mono (hi b) ((hi a).const_mul _) fun y => ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [history_increment V ha hb hα j y, mul_le_mul_of_nonneg_left (hl y) (sub_nonneg.mpr hb)]

/-- Any region can be tested after all integrations, including a
separated family with the individual truncated charges. -/
theorem integrated_budget (ha : 0 ≤ a) (hb : a ≤ b) (j : ℕ)
    (H : Finset (Plaquette 4 n)) {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1/2^145) :
    relativeDensity n j b 4 V ≤
      Real.exp (-(b-a)*(budget V H c / 1573662)) * relativeDensity n j a 4 V :=
  integrated_increment V ha hb (by norm_num) j (budget_history_four V H hc hu j)

/-- The constant is chosen independently of depth and lattice side. -/
theorem integrated_action (ha : 0 ≤ a) (hb : a ≤ b) (j : ℕ) :
    relativeDensity n j b 4 V ≤
      Real.exp (-(b-a)*(totalAction n V / 2^186)) * relativeDensity n j a 4 V := by
  apply integrated_increment V ha hb (by norm_num)
  intro y
  have he := (budget_sandwich V univ).1
  rw [moment_sq,← SU2WilsonAssembly.ScaleTwo.totalAction_apply] at he
  linarith only [he,budget_history_four V univ (by norm_num) le_rfl j y,
    SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ V]

/-- Subtracting the identity-field density leaves an explicit entropy
increment. This inequality alone gives no sign for its compensation. -/
theorem generated_increment (ha : 0 ≤ a) (hb : a ≤ b) (j : ℕ) :
    (b-a)*(totalAction n V / 2^186) ≤
      generatedFreeEnergy n j b 4 V - generatedFreeEnergy n j a 4 V +
      Real.log (relativeDensity n j a 4 1 / relativeDensity n j b 4 1) := by
  have he := Real.log_le_log (relativeDensity_pos _ _ _ _ _) (integrated_action V ha hb j)
  rw [Real.log_mul (Real.exp_ne_zero _) (relativeDensity_pos _ _ _ _ _).ne',Real.log_exp] at he
  unfold generatedFreeEnergy
  simp only [Real.log_div (relativeDensity_pos _ _ _ _ _).ne' (relativeDensity_pos _ _ _ _ _).ne']
  linarith only [he]


/-- The uniform upper bound is the dimension of SU(2) divided by two. -/
theorem coefficient_le_three_halves {s : ℝ} (hs : 0 ≤ s) : coefficient s ≤ 3/2 := by
  have he := D_nonneg hs
  have hm : 0 ≤ m s := radialMean_nonneg hs (by norm_num)
  change s*(1-m s) ≤ _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+m s by positivity)
  unfold D at he
  linarith only [he,show m s ≤ 1 from radialMean_le_one _ _]


/-- The angular fluctuation in precision units is also at most three halves. -/
theorem variance_bound {s : ℝ} (hs : 0 ≤ s) : s^2 * radialVariance s ≤ 3/2 := by
  refine le_trans ?_ (coefficient_le_three_halves hs)
  have he := mul_nonneg hs (D_nonneg hs)
  change _ ≤ s*(1-m s)
  unfold D at he
  linarith only [he,congrArg (s*·) (ode s)]

private def aVar (t : ℝ) := t*(1 - m t ^ 2) - 3*m t

private lemma ad (t : ℝ) :
    HasDerivAt aVar (1 - m t ^ 2 - (3+2*t*m t)*radialVariance t) t := by
  convert! ((hasDerivAt_id' t).mul (((md t).pow 2).const_sub 1)).sub ((md t).const_mul 3) using 1
  norm_num
  ring

private def slopeVar (t : ℝ) := 3*m t - (1+2*t*m t)*aVar t

private lemma var_slope (t : ℝ) :
    HasDerivAt (fun z => z^2 * radialVariance z) (slopeVar t) t := by
  have he : (fun z => z^2 * radialVariance z) = fun z => z * aVar z :=
    funext fun z => by rw [sq,mul_assoc,ode]; rfl
  rw [he]
  convert! (hasDerivAt_id' t).mul (ad t) using 1
  unfold slopeVar aVar
  linear_combination (3+2*t*m t)*ode t

private lemma slopeVar_deriv (t : ℝ) : HasDerivAt slopeVar
    (3*radialVariance t - ((2*m t+2*t*radialVariance t)*aVar t +
      (1+2*t*m t)*(1-m t ^ 2-(3+2*t*m t)*radialVariance t))) t := by
  convert! ((md t).const_mul 3).sub
    (((((hasDerivAt_id' t).const_mul 2).mul (md t)).const_add 1).mul (ad t)) using 1
  simp only [Pi.mul_apply]
  ring

private lemma slopeVar_eq (t : ℝ) : t * deriv slopeVar t =
    2*t*radialVariance t*(2-t^2*radialVariance t) - (1+2*t*m t)*slopeVar t := by
  rw [(slopeVar_deriv t).deriv]
  unfold slopeVar aVar
  linear_combination (2+8*t*m t+2*t^2*radialVariance t+4*t^2*m t^2)*ode t

private lemma slopeVar_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ slopeVar s := by
  refine positive_slope (fun t => (slopeVar_deriv t).differentiableAt) ?_ ?_ hs
  · have hm : 0 ≤ m 0 := radialMean_nonneg le_rfl (by norm_num)
    unfold slopeVar aVar
    linarith
  intro t ht hn
  have hm : 0 ≤ m t := radialMean_nonneg ht.le (by norm_num)
  have he := slopeVar_eq t
  have hv := radialVariance_nonneg t
  have hb : 0 ≤ 2-t^2*radialVariance t := by linarith only [variance_bound ht.le]
  have hx := mul_neg_of_pos_of_neg (by positivity : 0 < 1+2*t*m t) hn
  apply pos_of_mul_pos_right _ ht.le
  rw [he]
  exact sub_pos.mpr (hx.trans_le (by positivity))

theorem scaledVariance_mono : MonotoneOn (fun s => s^2 * radialVariance s) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s _ => (var_slope s).continuousAt.continuousWithinAt)
    (fun s _ => (var_slope s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [(var_slope s).deriv]
  exact slopeVar_nonneg (interior_subset hs)


private lemma logZ_deriv (r s : ℝ) :
    HasDerivAt (fun z => Real.log (radialZ z r)) (r*m (s*r)) s := by
  have he : (fun z => Real.log (radialZ z r)) =
      (fun z => Real.log (radialZ 1 z)) ∘ (fun z => z*r) := by
    funext z
    simp only [Function.comp_apply,radialZ_scale z r,radialZ_scale 1 (z*r),one_mul]
  rw [he]
  convert! (hasDerivAt_log_radialZ 1 (s*r)).comp s ((hasDerivAt_id' s).mul_const r) using 1
  simp only [one_mul,radialMean_scale 1,m]
  ring

private lemma rem_deriv (r s : ℝ) : HasDerivAt (fun z => radialRemainder z r)
    (r*m (s*r)-r-(m s-1)) s := by
  convert! ((logZ_deriv r s).sub ((hasDerivAt_id' s).mul_const r)).sub
    ((logZ_deriv 1 s).sub (hasDerivAt_id' s)) using 1
  simp

private lemma rem_deriv2 (r s : ℝ) : HasDerivAt (fun z => r*m (z*r)-r-(m z-1))
    (r^2*radialVariance (s*r) - radialVariance s) s := by
  convert! ((((md (s*r)).comp s ((hasDerivAt_id' s).mul_const r)).const_mul r).sub_const r).sub
    ((md s).sub_const 1) using 1
  ring

theorem normalizer_concave {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    ConcaveOn ℝ (Ici 0) (fun s => radialRemainder s r) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (fun s _ => (rem_deriv r s).continuousAt.continuousWithinAt)
    (fun s _ => (rem_deriv r s).hasDerivWithinAt)
    (fun s _ => (rem_deriv2 r s).hasDerivWithinAt) ?_
  intro s hs
  rw [interior_Ici] at hs
  have hp : 0 < s := hs
  have he := scaledVariance_mono (show s*r ∈ Ici 0 from mul_nonneg hp.le hr)
    (show s ∈ Ici 0 from hp.le) (mul_le_of_le_one_right hp.le hu)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [he]


theorem joint_concave (hα : 0 ≤ α) (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    ConcaveOn ℝ (Ici 0) (fun s => jointCost s α V U) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul,jointCost]
  rw [mul_add,mul_add]
  have he (e : Link 4 n) :
      u * relativeKernelCost (α*x) (mean U e) (V e) +
      v * relativeKernelCost (α*y) (mean U e) (V e) ≤
      relativeKernelCost (α*(u*x+v*y)) (mean U e) (V e) := by
    have hh := (normalizer_concave (norm_nonneg _) (norm_mean_le U e)).2
      (show α*x ∈ Ici 0 from mul_nonneg hα hx) (show α*y ∈ Ici 0 from mul_nonneg hα hy)
      hu hv huv
    simp only [smul_eq_mul] at hh
    rw [show u*(α*x)+v*(α*y) = α*(u*x+v*y) by ring] at hh
    simp only [relativeKernelCost_eq]
    linarith only [hh]
  have hm := sum_le_sum (s := univ) (fun e _ => he e)
  rw [Finset.sum_add_distrib,← mul_sum,← mul_sum] at hm
  linarith only [hm]

/-- Every intermediate normalization has the same curvature sign
as the effect of integrating out the corresponding field. -/
theorem history_concave (hα : 0 ≤ α) (j : ℕ) (y : History n j) :
    ConcaveOn ℝ (Ici 0) (fun s => historyCost n j s α (V,y)) := by
  induction j with
  | zero =>
    simp only [historyCost_zero]
    exact joint_concave V hα y
  | succ j ih =>
    refine ⟨convex_Ici _,?_⟩
    intro x hx z hz u v hu hv huv
    have he := (joint_concave (finestField n j y.2) hα y.1).2 hx hz hu hv huv
    have hh := (ih y.2).2 hx hz hu hv huv
    simp only [smul_eq_mul] at he hh
    simp only [smul_eq_mul,historyCost_succ n j]
    linarith only [he,hh]
open SU2WilsonAveragedRelativeEntropy (historyLaw historyWeight historyWeight_pos integral_historyWeight)
open WilsonBlockElimination
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Mettapedia.ProbabilityTheory.ExponentialTiltEntropy

/-- Exact change of inverse coupling at fixed retained links.
The coarser kernel and the finest input both change. -/
theorem history_change (j : ℕ) (α a b : ℝ) :
    InformationTheory.klDiv (historyLaw n j b α V) (historyLaw n j a α V) ≠ ⊤ ∧
    Real.log (relativeDensity n j a α V) - Real.log (relativeDensity n j b α V) =
      (∫ y, historyCost n j b α (V,y) - historyCost n j a α (V,y) ∂historyLaw n j b α V) +
        (InformationTheory.klDiv (historyLaw n j b α V) (historyLaw n j a α V)).toReal := by
  let F : C(History n j,ℝ) :=
    ⟨fun y => historyCost n j b α (V,y) - historyCost n j a α (V,y),by fun_prop⟩
  let μ := historyLaw n j b α V
  have hw (y) : historyWeight n j a α V y = historyWeight n j b α V y * Real.exp (F y) := by
    simp only [historyWeight,F,ContinuousMap.coe_mk,← Real.exp_add]
    congr 1
    ring
  have hi : Integrable (fun y => Real.exp (Real.log (historyWeight n j b α V y)))
      (historyMeasure n j) := by
    simpa only [Real.exp_log (historyWeight_pos n j b α V _)] using
      integrable_continuous_fun (historyMeasure n j) (historyWeight n j b α V).continuous
  have ht : historyLaw n j a α V = μ.tilted F := by
    unfold μ historyLaw
    rw [normalizedLaw_eq_tilted_log _ _ (historyWeight_pos n j a α V),
      normalizedLaw_eq_tilted_log _ _ (historyWeight_pos n j b α V),tilted_tilted hi]
    congr 1
    funext y
    rw [hw,Real.log_mul (historyWeight_pos n j b α V y).ne' (Real.exp_pos _).ne',
      Real.log_exp,Pi.add_apply]
  have hs : (∫ y, Real.exp (F y) ∂μ) = relativeDensity n j a α V / relativeDensity n j b α V := by
    let W : C(History n j,ℝ) := ⟨_,F.continuous.rexp⟩
    change (∫ y, W y ∂historyLaw n j b α V) = _
    rw [historyLaw, integral_normalizedLaw _ _ (historyWeight_pos n j b α V)]
    unfold expectation
    rw [integral_historyWeight,← integral_historyWeight n j a α V]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => (hw y).symm)
  have hF := integrable_continuous_fun μ F.continuous
  have hE := integrable_continuous_fun μ F.continuous.rexp
  have he := klDiv_tilted_toReal μ F hF hE
  rw [hs,Real.log_div (relativeDensity_pos _ _ _ _ _).ne' (relativeDensity_pos _ _ _ _ _).ne'] at he
  rw [ht]
  exact ⟨klDiv_tilted_ne_top μ F hF hE, by rw [he]; change _ = (∫ y, F y ∂μ) + _; ring⟩


/-- The non-affine part of the history cost is the same function of
the eliminated fields for every retained configuration. -/
def contactGap (n j : ℕ) (α a b u v : ℝ) (y : History n j) :=
  historyCost n j (u*a+v*b) α (1,y) -
    (u*historyCost n j a α (1,y) + v*historyCost n j b α (1,y))

lemma contactGap_eq (j : ℕ) (α a b u v : ℝ) (y : History n j) :
    contactGap n j α a b u v y =
      historyCost n j (u*a+v*b) α (V,y) -
        (u*historyCost n j a α (V,y) + v*historyCost n j b α (V,y)) := by
  have he (t : ℝ) := SU2WilsonAveragedRelativeEntropy.historyCost_difference n t α j V 1 y
  simp only [SU2WilsonAveragedRelativeEntropy.retainedSource,ContinuousMap.coe_mk] at he
  unfold contactGap
  linear_combination -(he (u*a+v*b)) + u*he a + v*he b

variable {u v : ℝ}

theorem contactGap_nonneg (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1) (j : ℕ) (y : History n j) :
    0 ≤ contactGap n j α a b u v y := by
  exact sub_nonneg.mpr ((history_concave (n := n) 1 hα j y).2 ha hb hu hv huv)

/-- The three terms are an expectation under the interpolated history
law and two KL divergences from that law to the endpoint laws. -/
def interpolationCost (j : ℕ) (α a b u v : ℝ) :=
  let μ := historyLaw n j (u*a+v*b) α V
  (∫ y, contactGap n j α a b u v y ∂μ) +
    u * (InformationTheory.klDiv μ (historyLaw n j a α V)).toReal +
    v * (InformationTheory.klDiv μ (historyLaw n j b α V)).toReal

theorem interpolation_eq (j : ℕ) (α a b u v : ℝ) (huv : u+v = 1) :
    interpolationCost V j α a b u v =
      -Real.log (relativeDensity n j (u*a+v*b) α V) +
        u*Real.log (relativeDensity n j a α V) + v*Real.log (relativeDensity n j b α V) := by
  let t := u*a+v*b
  let μ := historyLaw n j t α V
  let f (z : ℝ) (y : History n j) := historyCost n j t α (V,y) - historyCost n j z α (V,y)
  have hi (z) : Integrable (f z) μ := integrable_continuous_fun _ (by unfold f; fun_prop)
  have he (y) : contactGap n j α a b u v y = u * f a y + v * f b y := by
    rw [contactGap_eq V]
    unfold f t
    linear_combination -historyCost n j (u*a+v*b) α (V,y)*huv
  have hh : (∫ y, contactGap n j α a b u v y ∂μ) = u*(∫ y, f a y ∂μ) + v*(∫ y, f b y ∂μ) := by
    simp_rw [he]
    rw [integral_add ((hi a).const_mul _) ((hi b).const_mul _),integral_const_mul,integral_const_mul]
  have hx := (history_change V j α a t).2
  have hz := (history_change V j α b t).2
  unfold interpolationCost
  dsimp only
  rw [hh]
  unfold f μ t at *
  linear_combination -u*hx - v*hz - Real.log (relativeDensity n j (u*a+v*b) α V)*huv

theorem interpolation_nonneg (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1) (j : ℕ) :
    0 ≤ interpolationCost V j α a b u v := by
  have hi := integral_nonneg (f := contactGap n j α a b u v) (μ := historyLaw n j (u*a+v*b) α V)
    (fun y => contactGap_nonneg hα ha hb hu hv huv j y)
  exact add_nonneg (add_nonneg hi (mul_nonneg hu ENNReal.toReal_nonneg))
    (mul_nonneg hv ENNReal.toReal_nonneg)

theorem integrated_concave (hα : 0 ≤ α) (j : ℕ) :
    ConcaveOn ℝ (Ici 0) (fun s => -Real.log (relativeDensity n j s α V)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx z hz u v hu hv huv
  have he := interpolation_nonneg V hα hx hz hu hv huv j
  rw [interpolation_eq V j _ _ _ _ _ huv] at he
  simp only [smul_eq_mul]
  linarith only [he]

/-- At the identity-normalized free energy one must compare two
interpolation costs. Each one separately is nonnegative on the
physical coupling interval. -/
theorem generated_interpolation (j : ℕ) (α a b u v : ℝ) (huv : u+v = 1) :
    generatedFreeEnergy n j (u*a+v*b) α V -
      (u * generatedFreeEnergy n j a α V + v * generatedFreeEnergy n j b α V) =
    interpolationCost V j α a b u v - interpolationCost (n := n) 1 j α a b u v := by
  rw [interpolation_eq V j _ _ _ _ _ huv,interpolation_eq (n := n) 1 j _ _ _ _ _ huv]
  unfold generatedFreeEnergy
  simp only [Real.log_div (relativeDensity_pos _ _ _ _ _).ne' (relativeDensity_pos _ _ _ _ _).ne']
  ring


private lemma slopeVar_le {s : ℝ} (hs : 0 ≤ s) : slopeVar s ≤ 3 := by
  have hm : 0 ≤ m s := radialMean_nonneg hs (by norm_num)
  unfold slopeVar aVar
  rw [← ode]
  exact (sub_le_self _ (mul_nonneg (by positivity) (mul_nonneg hs (radialVariance_nonneg s)))).trans
    (by linarith only [show m s ≤ 1 from radialMean_le_one _ _])

private lemma slopeVar_weight {s : ℝ} (hs : 0 ≤ s) : s^2*slopeVar s ≤ 27 := by
  let f (z : ℝ) := 27 - z^2*slopeVar z
  have hd (z) : HasDerivAt f (-(2*z*slopeVar z + z^2*deriv slopeVar z)) z := by
    convert! (((hasDerivAt_id' z).pow 2).mul
      (slopeVar_deriv z).differentiableAt.hasDerivAt).const_sub 27 using 1
    norm_num
  suffices 0 ≤ f s from sub_nonneg.mp this
  refine positive_slope (fun t => (hd t).differentiableAt) (by simp [f]) ?_ hs
  intro t ht hn
  have hb : 27 < t^2*slopeVar t := sub_neg.mp hn
  have ht' : 3 < t := by
    by_contra! h
    linarith only [hb,mul_le_mul_of_nonneg_left (slopeVar_le ht.le) (sq_nonneg t),
      pow_le_pow_left₀ ht.le h 2]
  have hw : 1 - 2*t*m t ≤ -t/2 := by
    have hc : t*(1-m t) ≤ 3/2 := coefficient_le_three_halves ht.le
    linarith only [hc,ht']
  have hh : t*deriv f t =
      -(2*t*(t^2*radialVariance t)*(2-t^2*radialVariance t) + (1-2*t*m t)*(t^2*slopeVar t)) := by
    rw [(hd t).deriv]
    linear_combination -t^2*slopeVar_eq t
  apply pos_of_mul_pos_right _ ht.le
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ t^2*slopeVar t by linarith only [hb]),
    mul_lt_mul_of_pos_left hb ht,mul_nonneg ht.le (sq_nonneg (t^2*radialVariance t-1)),ht]

private lemma scaled_difference {r t : ℝ} (hr : 0 < r) (hu : r ≤ 1) (ht : 0 < t) :
    t^2*radialVariance t - (t*r)^2*radialVariance (t*r) ≤ 27*(1-r)/(t*r) := by
  let f (s : ℝ) := s^2*radialVariance s + 27/s
  have hd (s : ℝ) (hs : s ∈ Ioi 0) : HasDerivAt f (slopeVar s-27/s^2) s := by
    have hn : s ≠ 0 := (show 0 < s from hs).ne'
    convert! (var_slope s).add ((hasDerivAt_const s (27:ℝ)).div (hasDerivAt_id' s) hn) using 1
    ring
  have he : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hp : 0 < s := interior_subset hs
    rw [(hd s hp).deriv]
    exact sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact slopeVar_weight hp.le))
  have hm := he (mem_Ioi.mpr (mul_pos ht hr)) (mem_Ioi.mpr ht)
    (mul_le_of_le_one_right ht.le hu)
  have hc : 27*(1-r)/(t*r) = 27/(t*r)-27/t := by field_simp
  rw [hc]
  unfold f at hm
  linarith only [hm]


private lemma small_difference {r t : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (ht : 0 < t)
    (hx : t*r ≤ 1) :
    t^2*radialVariance t - (t*r)^2*radialVariance (t*r) ≤ 27*(1-r) := by
  by_cases h : r ≤ 1/2
  · linarith only [h,variance_bound ht.le,mul_nonneg (sq_nonneg (t*r)) (radialVariance_nonneg (t*r))]
  let f (z : ℝ) := z^2*radialVariance z - 3*z
  have hd (s : ℝ) : HasDerivAt f (slopeVar s-3) s := by
    convert! (var_slope s).sub ((hasDerivAt_id' s).const_mul 3) using 1
    ring
  have he : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s).deriv]
    exact sub_nonpos.mpr (slopeVar_le (interior_subset hs))
  have hm := he (mem_Ici.mpr (mul_nonneg ht.le hr)) (mem_Ici.mpr ht.le)
    (mul_le_of_le_one_right ht.le hu)
  have ht' : t ≤ 2 := by linarith only [mul_lt_mul_of_pos_left (lt_of_not_ge h) ht,hx]
  unfold f at hm
  linarith only [hm,hu,mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hu)]

/-- A relative curvature bound. It vanishes on aligned path families,
gains an inverse power of the precision away from zero centers, and
remains finite at a vanishing center. -/
theorem normalizer_curvature {r s : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hs : 0 < s) :
    s^2*radialVariance s - (s*r)^2*radialVariance (s*r) ∈
      Icc 0 (min (3/2) (27*(1-r)/max 1 (s*r))) := by
  refine ⟨sub_nonneg.mpr (scaledVariance_mono (mem_Ici.mpr (mul_nonneg hs.le hr))
    (mem_Ici.mpr hs.le) (mul_le_of_le_one_right hs.le hu)),le_min ?_ ?_⟩
  · exact (sub_le_self _ (mul_nonneg (sq_nonneg _) (radialVariance_nonneg _))).trans
      (variance_bound hs.le)
  · rcases le_total (s*r) 1 with h|h
    · rw [max_eq_left h,div_one]
      exact small_difference hr hu hs h
    · rw [max_eq_right h]
      exact scaled_difference (lt_of_le_of_ne hr (by rintro rfl; norm_num at h)) hu hs


private lemma normalizer_tangent {r l C : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hl : 0 < l)
    (hc : 27*(1-r)/max 1 (l*r) ≤ C) :
    ConcaveOn ℝ (Ici l) (fun s => C * Real.log s - radialRemainder s r) := by
  let f (s : ℝ) := C * Real.log s - radialRemainder s r
  let f' (s : ℝ) := C / s - (r*m (s*r)-r-(m s-1))
  let f'' (s : ℝ) := -C/s^2 - (r^2*radialVariance (s*r)-radialVariance s)
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f (f' s) s := by
    convert! (((hasDerivAt_id' s).log hs.ne').const_mul C).sub (rem_deriv r s) using 1
    unfold f'
    ring
  have he (s : ℝ) (hs : 0 < s) : HasDerivAt f' (f'' s) s := by
    convert! ((hasDerivAt_const s C).div (hasDerivAt_id' s) hs.ne').sub (rem_deriv2 r s) using 1
    unfold f''
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (fun s hs => (hd s (hl.trans_le hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (hl.trans_le (interior_subset hs))).hasDerivWithinAt)
    (fun s hs => (he s (hl.trans_le (interior_subset hs))).hasDerivWithinAt) ?_
  intro s hs
  have hh : l ≤ s := interior_subset hs
  have hp := hl.trans_le hh
  have hx := (normalizer_curvature hr hu hp).2.trans (min_le_right _ _)
  have hy : 27*(1-r)/max 1 (s*r) ≤ C := by
    refine le_trans ?_ hc
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hu))
      (by positivity) (max_le_max le_rfl (mul_le_mul_of_nonneg_right hh hr))
  unfold f''
  field_simp
  linarith only [hx,hy]

/-- The gap in the relative log normalizer is bounded by the gap
in log precision, with a weight charged to the current field. -/
theorem normalizer_gap {r l C : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hl : 0 < l)
    (hc : 27*(1-r)/max 1 (l*r) ≤ C) (ha : l ≤ a) (hb : l ≤ b)
    (hp : 0 ≤ u) (hq : 0 ≤ v) (hpq : u+v=1) :
    radialRemainder (u*a+v*b) r - (u*radialRemainder a r + v*radialRemainder b r) ≤
      C * (Real.log (u*a+v*b) - (u*Real.log a + v*Real.log b)) := by
  have he := (normalizer_tangent hr hu hl hc).2 ha hb hp hq hpq
  simp only [smul_eq_mul] at he
  linarith only [he]


def precisionGap (α a b u v : ℝ) :=
  Real.log (α * (u*a+v*b)) - (u*Real.log (α*a)+v*Real.log (α*b))

lemma precisionGap_nonneg (hα : 0 < α) (ha : 0 < a) (hb : a ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    0 ≤ precisionGap α a b u v := by
  have he := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr (mul_pos hα ha))
    (mem_Ioi.mpr (mul_pos hα (ha.trans_le hb))) hu hv huv
  simp only [smul_eq_mul] at he
  rw [precisionGap,show α*(u*a+v*b) = u*(α*a)+v*(α*b) by ring]
  exact sub_nonneg.mpr he

private lemma joint_gap_bound (hα : 0 < α) (ha : 0 < a) (hb : a ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n))
    {d : ℝ} (hd : ∀ l, d ≤ ‖mean U l‖) :
    jointCost (u*a+v*b) α V U - (u*jointCost a α V U + v*jointCost b α V U) ≤
    (27648 / max 1 (α*a*d) * precisionGap α a b u v) * totalAction (doubleIndex n) U := by
  let k := 27 / max 1 (α*a*d) * precisionGap α a b u v
  have hg := precisionGap_nonneg hα ha hb hu hv huv
  have hl := mul_pos hα ha
  have hx (e : Link 4 n) :
      radialRemainder (α*(u*a+v*b)) ‖mean U e‖ -
        (u*radialRemainder (α*a) ‖mean U e‖ + v*radialRemainder (α*b) ‖mean U e‖) ≤
      k * meanDefect U e := by
    have hc : 27*(1-‖mean U e‖)/max 1 (α*a*‖mean U e‖) ≤
        27 / max 1 (α*a*d) * meanDefect U e := by
      have ht := norm_defect_le_meanDefect U e
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by have := meanDefect_nonneg U e; positivity)
        (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
        (max_le_max le_rfl (mul_le_mul_of_nonneg_left (hd e) hl.le))
    have he := normalizer_gap (norm_nonneg _) (norm_mean_le U e) hl hc le_rfl
      (mul_le_mul_of_nonneg_left hb hα.le) hu hv huv
    rw [show u*(α*a)+v*(α*b) = α*(u*a+v*b) by ring] at he
    unfold k precisionGap
    linarith only [he]
  have hs := sum_le_sum (s := univ) (fun e _ => hx e)
  rw [sum_sub_distrib,Finset.sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    ←jointCost_sub_classicalAction (u*a+v*b) α V U,←jointCost_sub_classicalAction a α V U,
    ←jointCost_sub_classicalAction b α V U] at hs
  have he := mul_le_mul_of_nonneg_left (sum_meanDefect_le U) (by unfold k; positivity : 0 ≤ k)
  unfold k at hs he
  simp only [div_eq_mul_inv] at hs he ⊢
  linarith only [hs,he]

/-- Every level incurs a cost controlled by its curvature. One can
always take d = 0. For a history with all means at least half the
maximal length, d = 1/2 gains an inverse power of the precision. -/
theorem contactGap_bound (hα : 0 < α) (ha : 0 < a) (hb : a ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1)
    (j : ℕ) (y : History n j) {d : ℝ} (hd : d = 0 ∨ d ≤ 1/2 ∧ WellCentered n j y) :
    contactGap n j α a b u v y ≤
      (27648 / max 1 (α*a*d) * precisionGap α a b u v) * historyCurvatureSum n j y := by
  induction j with
  | zero =>
    rw [contactGap,historyCost_zero,historyCost_zero,historyCost_zero]
    apply joint_gap_bound _ hα ha hb hu hv huv
    intro e
    rcases hd with h|⟨h,hh⟩
    · exact h.trans_le (norm_nonneg _)
    · exact h.trans (hh e)
  | succ j ih =>
    have hh := ih y.2 (hd.imp_right (fun h => ⟨h.1,h.2.2⟩))
    have hm : ∀ e, d ≤ ‖mean y.1 e‖ := by
      intro e
      rcases hd with h|⟨h,hi⟩
      · exact h.trans_le (norm_nonneg _)
      · exact h.trans (hi.1 e)
    have hq := joint_gap_bound (finestField n j y.2) hα ha hb hu hv huv y.1 hm
    rw [contactGap,historyCost_succ,historyCost_succ,historyCost_succ,historyCurvatureSum]
    unfold contactGap at hh
    simp only [scaleIndex] at hh hq ⊢
    linarith only [hh,hq]


private lemma action_le (V : SU2WilsonAveragedBlock.Field n) :
    totalAction n V ≤ 2^165 * budget V univ (1/2^145) := by
  have he := (budget_sandwich V univ).1
  rw [moment_sq,← SU2WilsonAssembly.ScaleTwo.totalAction_apply] at he
  linarith only [he]

private lemma budget_all (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    budget V univ (1/2^145) ≤ budget U univ (1/2^145) + 6294648*softPenalty V U := by
  have he := budget_descent U V univ univ (by norm_num) le_rfl (fun _ _ q _ => Finset.mem_univ q)
  linarith only [he,patchNoise_le U V univ]

private lemma curvature_le (j : ℕ) (y : History n j) :
    historyCurvatureSum n j y ≤
      ((j:ℝ)+1)*2^165*(budget (finestField n j y) univ (1/2^145) + 6294648*historyPenalty n j (V,y)) := by
  induction j with
  | zero =>
    rw [historyCurvatureSum,finestField,Nat.cast_zero]
    linarith only [action_le (n := doubleIndex n) y,historyPenalty_nonneg n 0 (V,y)]
  | succ j ih =>
    have he := mul_le_mul_of_nonneg_left (budget_all (finestField n j y.2) y.1)
      (by positivity : 0 ≤ ((j:ℝ)+1)*2^165)
    have ht := historyPenalty_nonneg n (j+1) (V,y)
    rw [historyCurvatureSum,finestField,Nat.cast_succ]
    simp only [historyPenalty,ContinuousMap.coe_mk] at ht ⊢
    linarith only [action_le (n := scaleIndex n (j+2)) y.1,he,ih y.2,ht]

/-- Summing the instantaneous Wilson actions over all integrated
levels costs at most linearly in the number of steps. -/
theorem accumulated_curvature (j : ℕ) (y : History n j) :
    historyCurvatureSum n j y ≤ ((j:ℝ)+1)*2^186*historyAction n j 4 (V,y) := by
  have he := budget_le_action (finestField n j y) univ (c := 1/2^145)
  have hn := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ (finestField n j y)
  have hp := historyPenalty_nonneg n j (V,y)
  refine (curvature_le V j y).trans ?_
  rw [mul_assoc,mul_assoc ((j:ℝ)+1) (2^186)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [historyAction,ContinuousMap.coe_mk]
  linarith only [he,hn,hp]


/-- Exponential reweighting on the same conditional history law. -/
theorem posterior_bound (j : ℕ) (α a b : ℝ) (F : C(History n j,ℝ))
    (hf : ∀ y, F y ≤ historyCost n j b α (V,y) - historyCost n j a α (V,y)) :
    (∫ y, Real.exp (F y) ∂historyLaw n j b α V) ≤
      relativeDensity n j a α V / relativeDensity n j b α V := by
  let W : C(History n j,ℝ) := ⟨_,F.continuous.rexp⟩
  change (∫ y, W y ∂historyLaw n j b α V) ≤ _
  rw [historyLaw, integral_normalizedLaw _ _ (historyWeight_pos n j b α V)]
  unfold expectation
  rw [integral_historyWeight,← integral_historyWeight n j a α V]
  refine div_le_div_of_nonneg_right ?_ (relativeDensity_pos _ _ _ _ _).le
  refine integral_mono (integrable_continuous_fun _
    ((historyWeight n j b α V).continuous.mul W.continuous))
    (integrable_continuous_fun _ (historyWeight n j a α V).continuous) ?_
  intro y
  simp only [W,historyWeight,ContinuousMap.coe_mk,←Real.exp_add]
  rw [Real.exp_le_exp]
  linarith only [hf y]

/-- Joint moment bound for the complete classical history cost,
including the soft discrepancies at all intermediate steps. -/
theorem posterior_action (ha : 0 ≤ a) (hb : a ≤ b) (hα : 0 ≤ α) (j : ℕ) :
    (∫ y, Real.exp ((b-a)*historyAction n j α (V,y)) ∂historyLaw n j b α V) ≤
      relativeDensity n j a α V / relativeDensity n j b α V :=
  posterior_bound V j α a b ⟨fun y => (b-a)*historyAction n j α (V,y),by fun_prop⟩ (history_increment V ha hb hα j)

/-- An all-field exponential bound for the nonlinear contribution
of the angular normalizers to a coupling interpolation. It retains
the ratio of partition functions at the two precisions. -/
theorem posterior_contact (ha : 0 < a) (hb : a ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1)
    (j : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (h : w * 27648 * precisionGap 4 a b u v * (j+1) * 2^186 ≤ u*a+v*b-a) :
    (∫ y, Real.exp (w * contactGap n j 4 a b u v y)
      ∂historyLaw n j (u*a+v*b) 4 V) ≤
      relativeDensity n j a 4 V / relativeDensity n j (u*a+v*b) 4 V := by
  have ht : a ≤ u*a + v*b := by
    linarith only [mul_le_mul_of_nonneg_left hb hv, congrArg (fun z : ℝ => z*a) huv]
  let F : C(History n j,ℝ) := ⟨fun y => w*contactGap n j 4 a b u v y,by
    unfold contactGap; fun_prop⟩
  apply posterior_bound V j 4 a (u*a+v*b) F
  intro y
  refine le_trans ?_ (history_increment V ha.le ht (by norm_num : (0:ℝ) ≤ 4) j y)
  have he := contactGap_bound (by norm_num : (0:ℝ) < 4) ha hb hu hv huv j y (Or.inl rfl)
  norm_num at he
  have hn := precisionGap_nonneg (by norm_num : (0:ℝ) < 4) ha hb hu hv huv
  have hx := mul_le_mul_of_nonneg_left (accumulated_curvature V j y)
    (by positivity : 0 ≤ 27648 * precisionGap 4 a b u v)
  have hh := mul_le_mul_of_nonneg_right h
    (historyAction_nonneg n j (by norm_num : (0:ℝ) ≤ 4) (V,y))
  change w * contactGap n j 4 a b u v y ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_left (he.trans hx) hw]


lemma midpoint_precision (ha : 0 < a) :
    precisionGap 4 a (a+2) (1/2) (1/2) ≤ 1/(2*a^2) := by
  let z := (4*(a+1))^2 / (4*a * (4*(a+2)))
  have hz : z = 1 + 1/(a*(a+2)) := by unfold z; field_simp; ring
  have he : Real.log z = 2*precisionGap 4 a (a+2) (1/2) (1/2) := by
    unfold z precisionGap
    rw [show (1:ℝ)/2*a+1/2*(a+2)=a+1 by ring,Real.log_div (by positivity) (by positivity),
      Real.log_pow,Real.log_mul (by positivity : 4*a ≠ 0) (by positivity : 4*(a+2) ≠ 0)]
    push_cast
    ring
  have hu := Real.log_le_sub_one_of_pos (show 0 < z by rw [hz]; positivity)
  rw [he,hz] at hu
  have hh := one_div_le_one_div_of_le (by positivity : 0 < a^2)
      (show a^2 ≤ a*(a+2) by linarith only [ha])
  rw [show 1/(2*a^2) = 1/2*(1/a^2) by ring]
  linarith only [hu,hh]

/-- At unit distance from the endpoints, the admissible tilt is
quadratic in the lower coupling divided by the number of steps. -/
theorem midpoint_contact (ha : 0 < a) (j : ℕ) :
    (∫ y, Real.exp (a^2 / ((j+1)*2^200) * contactGap n j 4 a (a+2) (1/2) (1/2) y)
      ∂historyLaw n j (a+1) 4 V) ≤ relativeDensity n j a 4 V / relativeDensity n j (a+1) 4 V := by
  have he : (1:ℝ)/2*a+1/2*(a+2) = a+1 := by ring
  have hb : a^2 / ((j+1)*2^200) * 27648 * precisionGap 4 a (a+2) (1/2) (1/2) *
      (j+1)*2^186 ≤ 1/2*a+1/2*(a+2)-a := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (midpoint_precision ha) (by positivity)) (by positivity))
      (by positivity)) ?_
    rw [he,add_sub_cancel_left]
    field_simp
    linarith
  simpa only [he] using posterior_contact V ha (by linarith) (by norm_num) (by norm_num)
    (by norm_num) j (by positivity) hb

end Mettapedia.QuantumTheory.YangMills.SU2WilsonCouplingOrder
