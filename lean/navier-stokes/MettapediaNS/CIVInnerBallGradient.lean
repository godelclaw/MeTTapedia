import MettapediaNS.CIVRadialCutoff
import MettapediaNS.CIVScaledGradientTime
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The original velocity gradient on shrinking physical balls

The ball observation uses the original spatial derivative and physical
volume. Its continuity and integrability are established before the
terminal time comparison with the fixed-cutoff observation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVInnerBallGradient

open Set Filter Function MeasureTheory Metric InnerProductSpace
open _root_.NavierStokes.ProblemStatement
  (VelocityField PressureField navierStokesResidual spatialDivergence)
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open SwirlBudget CIVAngularTensor CIVWeightedAngularTensor CIVEnstrophyGradient
open CIVAngularEquation CIVComponentRescaling CIVRecedingPhysicalObservers
open CIVCirculation CIVPartialDiffusion CIVWeightedPerturbation
open EulerSmoothLimit
open scoped Topology ContDiff

/-- The original Frobenius derivative energy on a physical spatial ball. -/
def ballEnergy (U : Space → Space) (ℓ : ℝ) : ℝ :=
  ∫ x in ball (0 : Space) ℓ, derivativeSq U x

/-- A cutoff equal to one on the inner ball bounds its actual derivative
energy and proves spatial integrability of that observation. -/
theorem ballEnergy_le_cutoff {χ : Space → ℝ} {U : Space → Space} {ℓ ρ : ℝ}
    (hℓρ : ℓ ≤ ρ) (hone : ∀ x ∈ closedBall (0 : Space) ρ, χ x = 1)
    (hi : Integrable (fun x => χ x ^ 2 * derivativeSq U x)) :
    IntegrableOn (derivativeSq U) (ball (0 : Space) ℓ) ∧
      ballEnergy U ℓ ≤ gradientEnergy χ U := by
  have he : (fun x => χ x ^ 2 * derivativeSq U x) =ᶠ[ae (volume.restrict (ball (0 : Space) ℓ))]
      derivativeSq U := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [hone x (ball_subset_closedBall (ball_subset_ball hℓρ hx)), one_pow, one_mul]
  have hb := hi.integrableOn.congr he
  have heI : ballEnergy U ℓ = ∫ x in ball (0 : Space) ℓ, χ x ^ 2 * derivativeSq U x :=
    integral_congr_ae he.symm
  refine ⟨hb, ?_⟩
  rw [heI]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall
    (fun x => mul_nonneg (sq_nonneg _) (derivativeSq_nonneg U x)))

private theorem global_ballEnergy_continuousOn {g : VelocityField} {a b ℓ : ℝ}
    (hg : ContDiff ℝ ∞ g) :
    ContinuousOn (fun s => ballEnergy (fun y => g (s, y)) ℓ) (Icc a b) := by
  let A := fun q : ℝ × Space =>
    (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ Space)
  let F := fun q : ℝ × Space => ∑ i : Fin 3, ‖A q (e i)‖ ^ 2
  have hA : Continuous A := (hg.continuous_fderiv (by simp)).clm_comp continuous_const
  have hF : Continuous F :=
    continuous_finsetSum _ (fun i _ => (hA.clm_apply continuous_const).norm.pow 2)
  have he : (fun s => ballEnergy (fun y => g (s, y)) ℓ) =
      fun s => ∫ x in ball (0 : Space) ℓ, F (s, x) := by
    funext s
    apply integral_congr_ae
    filter_upwards [] with x
    have hs := Euler.ComparatorBridge.fderiv_spatial_slice (hg.differentiable (by simp) (s, x))
    simp only [derivativeSq, hs, F, A]
  rw [he]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) ℓ)).exists_bound_of_continuousOn
    hF.continuousOn
  have hfin : volume (ball (0 : Space) ℓ) ≠ ⊤ :=
    ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : Space) ℓ).measure_lt_top)
  apply continuousOn_of_dominated (bound := fun _ : Space => C)
  · intro s _
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC (s, x) ⟨hs, ball_subset_closedBall hx⟩
  · exact integrableOn_const hfin
  · exact Filter.Eventually.of_forall (fun x =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)

/-- The original physical ball energy is continuous at each observed
time, using a common open velocity neighbourhood for the nearby curves. -/
theorem original_ballEnergy_continuousAt {u : VelocityField} {a b r t R ℓ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r) (hℓR : ℓ ≤ R) :
    ContinuousAt (fun s => ballEnergy (fun y => u (s, y)) ℓ) t := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α < t := by dsimp [α]; linarith [ht.1]
  have htb : t < β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hR hRr
  have hcurve : (fun s => ballEnergy (fun y => u (s, y)) ℓ) =ᶠ[𝓝 t]
      fun s => ballEnergy (fun y => g (s, y)) ℓ := by
    filter_upwards [Icc_mem_nhds hta htb] with s hs
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxR : x ∈ closedBall (0 : Space) R :=
      ball_subset_closedBall (ball_subset_ball hℓR hx)
    have hj : u =ᶠ[𝓝 (s, x)] g :=
      Filter.mem_of_superset (ho.mem_nhds (hi ⟨hs, hxR⟩)) (fun _ h => hug h)
    have hjx : (fun y => u (s, y)) =ᶠ[𝓝 x] fun y => g (s, y) :=
      hj.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
    simp only [derivativeSq, hjx.fderiv_eq]
  have hc := (global_ballEnergy_continuousOn (a := α) (b := β) (ℓ := ℓ) hg).continuousAt
    (Icc_mem_nhds hta htb)
  exact hc.congr_of_eventuallyEq hcurve

private theorem derivativeSq_joint {u : VelocityField} {q : ℝ × Space}
    (hu : DifferentiableAt ℝ u q) :
    derivativeSq (fun y => u (q.1, y)) q.2 =
      ∑ i : Fin 3, ‖((fderiv ℝ u q).comp (ContinuousLinearMap.inr ℝ ℝ Space)) (e i)‖ ^ 2 := by
  simp only [derivativeSq, Euler.ComparatorBridge.fderiv_spatial_slice hu]

/-- The genuine spatial derivative is jointly continuous on the
original physical cylinder, with time still in the first slot. -/
theorem original_derivativeSq_continuousOn {u : VelocityField} {a b r : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r)) :
    ContinuousOn (fun q => derivativeSq (fun y => u (q.1, y)) q.2)
      (CIVLocalCutoff.cylinder a b r) := by
  have hd := (hu.continuousOn_fderiv_of_isOpen (CIVLocalCutoff.cylinder_isOpen a b r) (by simp)).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ Space))
  have hf : ContinuousOn (fun q : ℝ × Space =>
      ∑ i : Fin 3, ‖((fderiv ℝ u q).comp (ContinuousLinearMap.inr ℝ ℝ Space)) (e i)‖ ^ 2)
      (CIVLocalCutoff.cylinder a b r) :=
    continuousOn_finsetSum _ (fun i _ => (hd.clm_apply continuousOn_const).norm.pow 2)
  apply ContinuousOn.congr hf
  intro q hq
  have hq' := (hu.contDiffAt ((CIVLocalCutoff.cylinder_isOpen a b r).mem_nhds hq)).differentiableAt
    (by simp)
  exact derivativeSq_joint hq'

/-- Local smoothness gives actual spatial integrability on each closed
inner ball; no future gradient bound is assumed. -/
theorem original_ball_spatial_integrable {u : VelocityField} {a b r t ℓ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hℓr : ℓ < r) :
    IntegrableOn (derivativeSq (fun y => u (t, y))) (ball (0 : Space) ℓ) := by
  have hm : MapsTo (fun x : Space => (t, x)) (ball (0 : Space) r)
      (CIVLocalCutoff.cylinder a b r) := fun _ hx => ⟨ht, hx⟩
  have hs : ContDiffOn ℝ 1 (fun y => u (t, y)) (ball (0 : Space) r) :=
    (hu.of_le (by simp)).comp (f := fun y : Space => (t, y))
      (contDiff_const.prodMk contDiff_id).contDiffOn hm
  have hD := hs.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hDSq : ContinuousOn (derivativeSq (fun y => u (t, y))) (ball (0 : Space) r) := by
    apply continuousOn_finsetSum
    intro i _
    exact ((hD.clm_apply continuousOn_const).norm.pow 2)
  have hc := hDSq.mono (fun x (hx : x ∈ closedBall (0 : Space) ℓ) =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hℓr))
  exact (hc.integrableOn_compact (isCompact_closedBall (0 : Space) ℓ)).mono_set ball_subset_closedBall

/-- The original gradient density is integrable for the genuine
space-time product measure. Its terminal time integral is the already
proved physical ball-energy observation. -/
theorem original_cylinder_gradient_integrable {u : VelocityField} {a₀ a r ℓ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha : a₀ < a) (hℓr : ℓ < r)
    (hi : IntegrableOn (fun t => ballEnergy (fun y => u (t, y)) ℓ) (Ioo a 0)) :
    IntegrableOn (fun q => derivativeSq (fun y => u (q.1, y)) q.2)
      (CIVLocalCutoff.cylinder a 0 ℓ) := by
  let μ : Measure ℝ := volume.restrict (Ioo a 0)
  let ν : Measure Space := volume.restrict (ball (0 : Space) ℓ)
  have hsub : CIVLocalCutoff.cylinder a 0 ℓ ⊆ CIVLocalCutoff.cylinder a₀ 0 r :=
    fun _ hq => ⟨⟨ha.trans hq.1.1, hq.1.2⟩, ball_subset_ball hℓr.le hq.2⟩
  have hm : AEStronglyMeasurable (fun q => derivativeSq (fun y => u (q.1, y)) q.2)
      (volume.restrict (CIVLocalCutoff.cylinder a 0 ℓ)) :=
    ((original_derivativeSq_continuousOn hu).mono hsub).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_ball)
  have hm' : AEStronglyMeasurable (fun q => derivativeSq (fun y => u (q.1, y)) q.2) (μ.prod ν) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict]
    convert! hm using 1
  have hf := (integrable_prod_iff hm').mpr (show
      (∀ᵐ t ∂μ, Integrable (fun x => derivativeSq (fun y => u (t, y)) x) ν) ∧
        Integrable (fun t => ∫ x, ‖derivativeSq (fun y => u (t, y)) x‖ ∂ν) μ from by
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact original_ball_spatial_integrable hu ⟨ha.trans ht.1, ht.2⟩ hℓr
    · change Integrable (fun t => ∫ x in ball (0 : Space) ℓ, derivativeSq (fun y => u (t, y)) x) μ at hi
      simpa only [ν, Real.norm_eq_abs, abs_of_nonneg (derivativeSq_nonneg _ _)] using hi)
  dsimp only [μ, ν] at hf
  rw [Measure.prod_restrict] at hf
  change Integrable (fun q => derivativeSq (fun y => u (q.1, y)) q.2)
    ((volume.prod volume).restrict (Ioo a 0 ×ˢ ball (0 : Space) ℓ))
  exact hf

/-- Fubini identifies the physical cylinder integral with the actual
iterated time and ball integral, after proving joint integrability. -/
theorem original_cylinder_integral_eq_iterated {u : VelocityField} {a₀ a r ℓ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha : a₀ < a) (hℓr : ℓ < r)
    (hi : IntegrableOn (fun t => ballEnergy (fun y => u (t, y)) ℓ) (Ioo a 0)) :
    (∫ q in CIVLocalCutoff.cylinder a 0 ℓ, derivativeSq (fun y => u (q.1, y)) q.2) =
      ∫ t in Ioo a 0, ballEnergy (fun y => u (t, y)) ℓ := by
  have hf := original_cylinder_gradient_integrable hu ha hℓr hi
  change Integrable (fun q => derivativeSq (fun y => u (q.1, y)) q.2)
    ((volume.prod volume).restrict (Ioo a 0 ×ˢ ball (0 : Space) ℓ)) at hf
  rw [← Measure.prod_restrict] at hf
  change (∫ q, derivativeSq (fun y => u (q.1, y)) q.2
    ∂((volume.prod volume).restrict (Ioo a 0 ×ˢ ball (0 : Space) ℓ))) =
      ∫ t in Ioo a 0, ∫ x in ball (0 : Space) ℓ, derivativeSq (fun y => u (t, y)) x
  rw [← Measure.prod_restrict]
  exact integral_prod (fun q => derivativeSq (fun y => u (q.1, y)) q.2) hf

/-- Actual ball-energy histories are integrable up to the terminal end
and inherit the fixed-cutoff decay. Continuity is derived from the same
original velocity, rather than supplied as a separate scalar premise. -/
theorem original_ball_time_decay {u : VelocityField} {a₀ a r ρ R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha : a₀ < a) (ha0 : a < 0) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hRr : R < r)
    {χ : Space → ℝ} (hone : ∀ x ∈ closedBall (0 : Space) ρ, χ x = 1)
    (hweighted : ∀ t ∈ Ico a 0,
      Integrable (fun x => χ x ^ 2 * derivativeSq (fun y => u (t, y)) x))
    (hG : IntegrableOn (fun t => gradientEnergy χ (fun y => u (t, y))) (Ioo a 0))
    (hdecay : Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
      gradientEnergy χ (fun y => u (t, y))) (𝓝[>] 0) (𝓝 0)) :
    (∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ρ →
      IntegrableOn (fun t => ballEnergy (fun y => u (t, y)) ℓ) (Ioo a 0)) ∧
    Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
      ballEnergy (fun y => u (t, y)) ℓ) (𝓝[>] 0) (𝓝 0) := by
  have hR : 0 < R := hρ.trans_le hρR
  have hnonneg (t ℓ : ℝ) : 0 ≤ ballEnergy (fun y => u (t, y)) ℓ :=
    integral_nonneg (fun x => derivativeSq_nonneg _ x)
  have hi (ℓ : ℝ) (_hℓ : 0 < ℓ) (hℓρ : ℓ ≤ ρ) :
      IntegrableOn (fun t => ballEnergy (fun y => u (t, y)) ℓ) (Ioo a 0) := by
    have hc : ContinuousOn (fun t => ballEnergy (fun y => u (t, y)) ℓ) (Ioo a 0) := by
      intro t ht
      exact (original_ballEnergy_continuousAt hu ⟨ha.trans ht.1, ht.2⟩ hR hRr
        (hℓρ.trans hρR)).continuousWithinAt
    apply hG.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t ℓ)]
    exact (ballEnergy_le_cutoff hℓρ hone (hweighted t (Ioo_subset_Ico_self ht))).2
  refine ⟨hi, ?_⟩
  have hrad : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ℓ < ρ :=
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds
  have htime : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, a < -(ℓ ^ 2) := by
    have hc : ContinuousAt (fun ℓ : ℝ => -(ℓ ^ 2)) 0 := (continuousAt_id.pow 2).neg
    have ht : Tendsto (fun ℓ : ℝ => -(ℓ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (eventually_gt_nhds ha0)
  have hbounds : ∀ᶠ ℓ : ℝ in 𝓝[>] 0,
      0 ≤ ℓ⁻¹ * (∫ t in Ioo (-(ℓ ^ 2)) 0, ballEnergy (fun y => u (t, y)) ℓ) ∧
      ℓ⁻¹ * (∫ t in Ioo (-(ℓ ^ 2)) 0, ballEnergy (fun y => u (t, y)) ℓ) ≤
        ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0, gradientEnergy χ (fun y => u (t, y)) := by
    filter_upwards [self_mem_nhdsWithin, hrad, htime] with ℓ hℓ hℓρ ht
    have hℓ0 : 0 < ℓ := hℓ
    have hsub : Ioo (-(ℓ ^ 2)) 0 ⊆ Ioo a 0 := fun _ hs => ⟨ht.trans hs.1, hs.2⟩
    refine ⟨mul_nonneg (inv_nonneg.mpr hℓ0.le)
      (integral_nonneg (fun t => hnonneg t ℓ)), ?_⟩
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hℓ0.le)
    exact setIntegral_mono_on ((hi ℓ hℓ0 hℓρ.le).mono_set hsub) (hG.mono_set hsub)
      measurableSet_Ioo (fun t hs =>
        (ballEnergy_le_cutoff hℓρ.le hone (hweighted t (Ioo_subset_Ico_self (hsub hs)))).2)
  exact squeeze_zero' (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2) hdecay

/-- Actual joint integrability makes shrinking-cylinder decay the same
physical observation as the iterated ball-energy decay. -/
theorem original_cylinder_decay_of_ball {u : VelocityField} {a₀ a r ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha : a₀ < a) (ha0 : a < 0) (hρ : 0 < ρ) (hρr : ρ < r)
    (hi : ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ρ →
      IntegrableOn (fun t => ballEnergy (fun y => u (t, y)) ℓ) (Ioo a 0))
    (hdecay : Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
      ballEnergy (fun y => u (t, y)) ℓ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ q in CIVLocalCutoff.cylinder (-(ℓ ^ 2)) 0 ℓ,
      derivativeSq (fun y => u (q.1, y)) q.2) (𝓝[>] 0) (𝓝 0) := by
  have hrad : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ℓ < ρ :=
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds
  have htime : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, a < -(ℓ ^ 2) := by
    have hc : ContinuousAt (fun ℓ : ℝ => -(ℓ ^ 2)) 0 := (continuousAt_id.pow 2).neg
    have ht : Tendsto (fun ℓ : ℝ => -(ℓ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (eventually_gt_nhds ha0)
  apply hdecay.congr'
  filter_upwards [self_mem_nhdsWithin, hrad, htime] with ℓ hℓ hℓρ ht
  have hh := original_cylinder_integral_eq_iterated hu (ha.trans ht) (hℓρ.trans hρr)
    ((hi ℓ hℓ hℓρ.le).mono_set (fun _ hs => ⟨ht.trans hs.1, hs.2⟩))
  rw [hh]

/-- A universal angular-defect threshold gives decay of the actual
shrinking-ball gradient integral under full CIV geometry and the same
original annular bound. The cutoff is constructed, not assumed to be
nondegenerate. Terminal suitability and regularity remain separate. -/
theorem exists_universal_inner_ball_decay :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {u : VelocityField} {p : PressureField} {r ρ R C h K a₁ : ℝ},
      0 < ρ → ρ < R → R < r → 0 < h → h < 1 / 2 → 0 ≤ C → 0 ≤ K → a₁ < 0 →
      ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r) →
      (∀ t ∈ Ioo (-(r ^ 2)) 0,
        ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r)) →
      (∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0) →
      (∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0) →
      (∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε₀) →
      (∀ z : ProfilePoint,
        (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
        0 ≤ z.2.1 → ∀ i : Fin 3,
        |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
        (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
          C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
        (∀ j k : Fin 2, |directional (spaceDirection j)
          (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
          C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2)))) →
      (∀ t ∈ Ico a₁ 0, ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
        ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K) →
      ∃ a ∈ Ioo (-(r ^ 2)) 0,
        (∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ρ →
          IntegrableOn (fun t => ballEnergy (fun y => u (t, y)) ℓ) (Ioo a 0)) ∧
        Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
          ballEnergy (fun y => u (t, y)) ℓ) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ q in CIVLocalCutoff.cylinder (-(ℓ ^ 2)) 0 ℓ,
          derivativeSq (fun y => u (q.1, y)) q.2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε₀, hε₀, hcutoff⟩ := CIVScaledGradientTime.exists_universal_cutoff_time_decay
  refine ⟨ε₀, hε₀, ?_⟩
  intro u p r ρ R C h K a₁ hρ hρR hRr hh hhhalf hC hK ha₁ hu hp heq hdiv hE hbound hsource
  have hR : 0 < R := hρ.trans hρR
  obtain ⟨χ, hχ, hχrot, hone, hsχ, hsgrad⟩ := CIVRadialCutoff.exists_cutoff hρ hρR
  obtain ⟨a₀, ha₀, hG, hdecay⟩ := hcutoff hR hRr hρR.le hh hhhalf hC hK ha₁
    hu hp heq hdiv hE hbound hsource hχ hχrot hsχ hsgrad
  let a := max a₀ a₁ / 2
  have hmax : max a₀ a₁ < 0 := max_lt ha₀.2 ha₁
  have hma : max a₀ a₁ < a := by dsimp [a]; linarith
  have ha0 : a < 0 := by dsimp [a]; linarith
  have ha₀a : a₀ < a := (le_max_left _ _).trans_lt hma
  have ha₁a : a₁ < a := (le_max_right _ _).trans_lt hma
  have ha : -(r ^ 2) < a := ha₀.1.trans ha₀a
  have hweighted (t : ℝ) (ht : t ∈ Ico a 0) :
      Integrable (fun x => χ x ^ 2 * derivativeSq (fun y => u (t, y)) x) := by
    have ht' : t ∈ Ioo (-(r ^ 2)) 0 := ⟨ha.trans_le ht.1, ht.2⟩
    exact (original_gradient_estimate hu ht' hR hRr hK (hdiv t ht')
      (fun x hx => (hsource t ⟨ha₁a.le.trans ht.1, ht.2⟩ x hx).1) hχ hsχ hsgrad).1
  have hball := original_ball_time_decay hu ha ha0 hρ hρR.le hRr hone hweighted
    (hG.mono_set (fun _ ht => ⟨ha₀a.trans ht.1, ht.2⟩)) hdecay
  exact ⟨a, ⟨ha, ha0⟩, hball.1, hball.2,
    original_cylinder_decay_of_ball hu ha ha0 hρ (hρR.trans hRr) hball.1 hball.2⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVInnerBallGradient
