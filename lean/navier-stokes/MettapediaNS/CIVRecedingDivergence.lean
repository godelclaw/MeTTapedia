import MettapediaNS.CIVRecedingJointLimits

/-!
# The actual receding drift has a vanishing trace correction

Physical incompressibility identifies the sum of the two actual spatial
diagonal derivatives with minus the radial component divided by the
translated radius. The original component bound makes this correction
vanish on each fixed compact cylinder. No lifted radial measure or
finite-axis divergence formula is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingDivergence

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVRawCirculationRescaling
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingGeometry CIVRecedingActual CIVRecedingPrices CIVRecedingDriftCompactness
open CIVRecedingJointLimits CIVRecedingEquation CIVActualScalarLipschitz
open scoped Topology ContDiff

def traceObservation (g : VelocityField) (ℓ δ a c : ℝ) : Profile := fun p =>
  observation g ℓ δ a c (0, some 0) p + observation g ℓ δ a c (1, some 1) p

theorem trace_eq_of_source {u g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ a c r C h b ε t : ℝ} {x : Plane} (hℓ : 0 < ℓ)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) :
    traceObservation g ℓ (ℓ ^ (2 * h)) a c (t, x) =
      -translatedComponent g ℓ (ℓ ^ (2 * h)) a c 0 (t, x) / (x.1 + a) := by
  have hv := meanVelocity_contDiff hg
  have hrot : ∀ z : SpaceTime, ∀ θ, meanVelocity g (z.1, SwirlBudget.rot θ z.2) =
      SwirlBudget.rot θ (meanVelocity g z) := by
    intro z θ
    exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ z.2
  have hd := CIVRawPotentialRescaling.normalized_meridianDivergence_eq_actual
    (δ := ℓ ^ (2 * h)) (c := c) (p := (t, (x.1 + a, x.2))) hv hrot hℓ.ne'
    (Real.rpow_pos_of_pos hℓ _).ne' D.positive_radius.ne'
  have hdiv : CIVActualMeridianMomentum.meridianDivergence
      (scaled ℓ (ℓ ^ (2 * h)) c ℓ (component (meanVelocity g) 0))
      (scaled ℓ (ℓ ^ (2 * h)) c (ℓ * ℓ ^ (2 * h)) (component (meanVelocity g) 2))
      (t, (x.1 + a, x.2)) = 0 := by
    rw [hd]
    have hh : spatialDivergence (meanVelocity g) (ℓ ^ 2 * t)
        (physicalSample ℓ (ℓ ^ (2 * h)) c (x.1 + a, x.2)) = 0 := D.divergence
    rw [hh, mul_zero]
  have hV := scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) ℓ (ℓ ^ (2 * h)) c ℓ
  have hW := scaled_smooth (CIVMeridianProfiles.component_smooth hv 2)
    ℓ (ℓ ^ (2 * h)) c (ℓ * ℓ ^ (2 * h))
  have he : observation g ℓ (ℓ ^ (2 * h)) a c (0, some 0) (t, x) +
      translatedComponent g ℓ (ℓ ^ (2 * h)) a c 0 (t, x) / (x.1 + a) +
      observation g ℓ (ℓ ^ (2 * h)) a c (1, some 1) (t, x) = 0 := by
    simpa only [observation, physicalComponent, Fin.reduceEq, ite_true, ite_false,
      translatedComponent, directional_translate hV, directional_translate hW,
      translate, Prod.add_def, zero_add, add_zero,
      CIVActualMeridianMomentum.meridianDivergence] using hdiv
  unfold traceObservation
  rw [neg_div]
  linarith only [he]

theorem trace_abs_le_of_source {u g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ a c r C h b ε t L : ℝ} {x : Plane} (hℓ : 0 < ℓ)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x)
    (hC : 0 ≤ C) (hb : 0 < b) (hx : x ∈ window L) (hgap : 0 < a - L) :
    |traceObservation g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ jetConstant C b / (a - L) := by
  rw [trace_eq_of_source hg hℓ D, abs_div, abs_neg, abs_of_pos D.positive_radius]
  apply (div_le_div_of_nonneg_right (component_jet_of_source hℓ D 0).1
    D.positive_radius.le).trans
  apply div_le_div_of_nonneg_left (jetConstant_nonneg hC hb) hgap
  linarith [hx.1.1]

/-- The price has its inverse translated-radius factor and tends to zero
with the source index before the observation region is enlarged. -/
theorem trace_price_tendsto_zero {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (K L : ℝ) :
    Tendsto (fun n => K / (a n - L)) atTop (𝓝 0) := by
  exact (show Tendsto (fun n => a n - L) atTop atTop by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-L) ha).const_div_atTop K

/-- A vanishing uniform amplitude pays pairings against every L1 test.
No derivative of the observation or boundedness of the test is required. -/
theorem pairing_tendsto_zero_of_amplitude {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {w : X → ℝ} {price : ℕ → ℝ}
    (hw : Integrable w μ) (hp : Tendsto price atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |f n x| ≤ price n) :
    Tendsto (fun n => ∫ x, f n x * w x ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hp.mul_const (∫ x, |w x| ∂μ))
  filter_upwards [hb] with n hn
  have hbound : ∀ᵐ x ∂μ, ‖f n x * w x‖ ≤ price n * ‖w x‖ := by
    filter_upwards [hn] with x hx
    simpa only [norm_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right hx (abs_nonneg (w x))
  simpa only [integral_const_mul, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le (hw.norm.const_mul (price n)) hbound

/-- The SAME actual diagonal observations have vanishing pairings on
fixed cylinders. The limit n->infinity precedes any enlargement. -/
theorem trace_pairing_tendsto_zero_of_source
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n)
    (ha : Tendsto a atTop atTop) (hC : 0 ≤ C) (hT : T < 0)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x)
    (k : ℕ) {w : Profile} (hw : IntegrableOn w (cylinder T k)) :
    Tendsto (fun n => ∫ p in cylinder T k,
      traceObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) p * w p) atTop (𝓝 0) := by
  apply pairing_tendsto_zero_of_amplitude hw
    (trace_price_tendsto_zero ha (jetConstant C (-T)) ((k : ℝ) + 1))
  have hgap : ∀ᶠ n in atTop, 0 < a n - ((k : ℝ) + 1) :=
    (ha.eventually_gt_atTop ((k : ℝ) + 1)).mono (fun n hn => sub_pos.mpr hn)
  filter_upwards [hsource (((k : ℝ) + 1) - T) ((k : ℝ) + 1) (-T) (neg_pos.mpr hT), hgap]
    with n hn hg
  filter_upwards [ae_restrict_mem (cylinder_compact T k).measurableSet] with p hp
  exact trace_abs_le_of_source (hG n) (hℓ n)
    (hn p.1 (by simpa only [neg_sub, neg_neg] using hp.1) p.2 hp.2)
    hC (neg_pos.mpr hT) hp.2 hg

/-- The two diagonal rows extracted from the actual fluid have trace
zero almost everywhere on every observation cylinder. -/
theorem ae_trace_zero_of_actual_source
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n)
    (ha : Tendsto a atTop atTop) (hC : 0 ≤ C) (hT : T < 0)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {v : Observation → Profile} (k : ℕ)
    (hv : ∀ i, MemLp (v i) 2 (volume.restrict (cylinder T k)))
    (hweak : ∀ i w, MemLp w 2 (volume.restrict (cylinder T k)) →
      Tendsto (fun n => ∫ p in cylinder T k,
        observation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
          (a (σ n)) (c (σ n)) i p * w p) atTop
        (𝓝 (∫ p in cylinder T k, v i p * w p))) :
    ∀ᵐ p ∂volume.restrict (cylinder T k), v (0, some 0) p + v (1, some 1) p = 0 := by
  let ν := (volume : Measure ProfilePoint).restrict (cylinder T k)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (cylinder_compact T k).measure_lt_top.ne
  have hpair (w : Profile) (hw : MemLp w 2 ν) :
      (∫ p in cylinder T k, (v (0, some 0) p + v (1, some 1) p) * w p) = 0 := by
    have hn (n : ℕ) : (∫ p in cylinder T k,
        traceObservation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
          (a (σ n)) (c (σ n)) p * w p) =
        (∫ p in cylinder T k, observation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
          (a (σ n)) (c (σ n)) (0, some 0) p * w p) +
        (∫ p in cylinder T k, observation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
          (a (σ n)) (c (σ n)) (1, some 1) p * w p) := by
      simp only [traceObservation, add_mul]
      exact integral_add
        ((observation_memLp_on_compact (hG (σ n)) _ _ _ _ _ (cylinder_compact T k)).integrable_mul hw)
        ((observation_memLp_on_compact (hG (σ n)) _ _ _ _ _ (cylinder_compact T k)).integrable_mul hw)
    have he : (∫ p in cylinder T k, (v (0, some 0) p + v (1, some 1) p) * w p) =
        (∫ p in cylinder T k, v (0, some 0) p * w p) +
          (∫ p in cylinder T k, v (1, some 1) p * w p) := by
      simp only [add_mul]
      exact integral_add ((hv _).integrable_mul hw) ((hv _).integrable_mul hw)
    have hlim := (hweak (0, some 0) w hw).add (hweak (1, some 1) w hw)
    have hz := (trace_pairing_tendsto_zero_of_source hG hℓ ha hC hT hsource k
      (hw.integrable (by norm_num))).comp hσ.tendsto_atTop
    have hsumzero : Tendsto (fun n =>
        (∫ p in cylinder T k, observation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
          (a (σ n)) (c (σ n)) (0, some 0) p * w p) +
        (∫ p in cylinder T k, observation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
          (a (σ n)) (c (σ n)) (1, some 1) p * w p)) atTop (𝓝 0) := by
      exact hz.congr hn
    rw [he]
    exact tendsto_nhds_unique hlim hsumzero
  have hi : Integrable (fun p => v (0, some 0) p + v (1, some 1) p) ν :=
    ((hv _).add (hv _)).integrable (by norm_num)
  have hh := hi.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => by
    have hz := hpair (s.indicator (fun _ => (1 : ℝ))) ((memLp_const 1).indicator hs.nullMeasurableSet)
    change (∫ p, (v (0, some 0) p + v (1, some 1) p) * s.indicator (fun _ => 1) p ∂ν) = 0 at hz
    have hew : (fun p => (v (0, some 0) p + v (1, some 1) p) * s.indicator (fun _ => 1) p) =
        s.indicator (fun p => v (0, some 0) p + v (1, some 1) p) := by
      funext p
      by_cases hp : p ∈ s <;> simp [hp]
    rw [hew, integral_indicator hs] at hz
    exact hz)
  filter_upwards [hh] with p hp
  exact hp

/-- The actual derivative rows and their zero trace give the weak
incompressibility identity for the same two limiting components. -/
theorem weak_divergence_of_joint_rows {K : Set ProfilePoint} {v : Observation → Profile}
    (hv : ∀ i, MemLp (v i) 2 (volume.restrict K))
    (ht : ∀ᵐ p ∂volume.restrict K, v (0, some 0) p + v (1, some 1) p = 0)
    (hder : ∀ i j (φ : Profile), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
      (∫ p in K, v (i, none) p * directional (spaceDirection j) φ p) =
        -(∫ p in K, v (i, some j) p * φ p))
    {φ : Profile} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ K) :
    (∫ p in K, v (0, none) p * directional (spaceDirection 0) φ p) +
      (∫ p in K, v (1, none) p * directional (spaceDirection 1) φ p) = 0 := by
  have hm : MemLp φ 2 (volume.restrict K) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict K
  have he : (∫ p in K, v (0, some 0) p * φ p) +
      (∫ p in K, v (1, some 1) p * φ p) = 0 := by
    have hadd := integral_add (μ := volume.restrict K)
      ((hv (0, some 0)).integrable_mul hm) ((hv (1, some 1)).integrable_mul hm)
    simp only [Pi.mul_apply] at hadd
    rw [← hadd]
    have hz : (∫ p in K, v (0, some 0) p * φ p + v (1, some 1) p * φ p) =
        ∫ _p in K, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ht] with p hp
      rw [← add_mul, hp, zero_mul]
    simpa only [integral_zero] using hz
  rw [hder 0 0 φ hφ hc hs, hder 1 1 φ hφ hc hs]
  linarith only [he]

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingDivergence
