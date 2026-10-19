import MettapediaNS.CIVActualScalarCompactness
import MettapediaNS.CIVRawScalarWeakLimit
import MettapediaNS.CIVActualDriftDerivative
import MettapediaNS.CIVRawDerivativeLimit
import MettapediaNS.CIVRawLimitCompatibility

/-!
# Joint scalar, drift and trace limits from the original fluid

The same actual unforced fluid supplies scalar compactness and bounds
for all six raw velocity/trace observations. One common refinement gives
their compatible measurable weak limits and their products with the same
strong scalar. The bounds are independent of the spatial compact region
on a fixed negative-time strip. No derivative bound for an auxiliary
axis-cutoff extension is used. Actual incompressibility supplies the
limiting space-time weak-divergence identity. The original vanishing
residual identifies the same scalar's partial-diffusion equation. The
actual 25 spatial derivative observations are extracted on the same
final subsequence and their row identities identify the existing drift's
derivative matrix. The same limits retain the radial drift, the genuine
trace and the scalar-curl relation. Complete comparison assembly remains
separate. The scalar's sharp eventual essential bound is also retained.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualDriftCompactness

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVCirculationComparison CIVComponentRescaling CIVPartialDiffusion
open CIVRawCirculationRescaling CIVRawPotentialVorticity CIVRawScalarSources
open CIVPotentialLift CIVActualLiftBounds CIVAngularEquation CIVAngularSmooth CIVActualMeanWeakEquation
open CIVOriginalScalarResidual CIVActualScalarCompactness CIVRawDriftCompactness
open CIVDriftCompactness (Coordinate)
open CIVScalarCompactness CIVPrelimitExtensions
open CIVPrelimitComponentBounds CIVActualScalarLipschitz
open CIVScalarAxisLimit (zeroExtension)
open scoped Topology ContDiff NNReal

private theorem mean_equivariant {g : VelocityField} (hg : ContDiff ℝ ∞ g) :
    ∀ z : SpaceTime, ∀ θ,
      meanVelocity g (z.1, SwirlBudget.rot θ z.2) = SwirlBudget.rot θ (meanVelocity g z) := by
  intro z θ
  exact AveragedSwirl.meanVel_rot (hg.continuous.comp
    (continuous_const.prodMk continuous_id)) θ z.2

private theorem compact_cylinder {K : Set (ℝ × LiftSpace)} (hK : IsCompact K)
    {T : ℝ} (hKT : ∀ z ∈ K, z.1 ≤ T) :
    ∃ L : ℝ, ∀ z ∈ K, z.1 ∈ Icc (-L) (-(-T)) ∧ (‖z.2.1‖, z.2.2) ∈ box L := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun z : ℝ × LiftSpace => z)).continuousOn
  let L : ℝ := max R 0 + 1
  have hnorm (z : ℝ × LiftSpace) (hz : z ∈ K) : ‖z‖ ≤ L :=
    (hR z hz).trans (by dsimp [L]; linarith [le_max_left R 0])
  refine ⟨L, ?_⟩
  intro z hz
  have ht : |z.1| ≤ L := by simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans (hnorm z hz)
  have hx := (norm_snd_le z).trans (hnorm z hz)
  have hZ : |z.2.2| ≤ L := by simpa only [Real.norm_eq_abs] using (norm_snd_le z.2).trans hx
  refine ⟨⟨(abs_le.mp ht).1, ?_⟩,
    ⟨⟨norm_nonneg _, (norm_fst_le z.2).trans hx⟩, abs_le.mp hZ⟩⟩
  simpa only [neg_neg] using hKT z hz

/-- The actual original fluid constructs all limit fields together.
The scalar subsequence works on every off-axis compact; all six weak
observations and their scalar products use its SAME refinement. Through-
axis strong scalar convergence is preserved on every compact set, not
only the prescribed countable family. The SAME final subsequence also
extracts all 25 spatial derivative observations, whose genuine row
identities identify the derivative of the existing limiting drift. Its
trace and radial scalar-curl relation are conclusions for these same
fields, locally almost everywhere through the axis. -/
theorem actual_joint_compactness_of_extensions
    {u : VelocityField} {p : PressureField} {G : ℕ → VelocityField} {Ω : ℕ → Set SpaceTime}
    {ℓ c : ℕ → ℝ} {r M C h ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hdiv : ∀ z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u z.1 z.2 = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε)
    (hε : 0 ≤ ε)
    (hbound : ∀ z : ProfilePoint,
      (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ z.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hdata : ∀ n, ContDiff ℝ ∞ (G n) ∧ IsOpen (Ω n) ∧
      Ω n ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
      (∀ z ∈ Ω n, ∀ θ, (z.1, SwirlBudget.rot θ z.2) ∈ Ω n) ∧ EqOn u (G n) (Ω n) ∧
      ((ℓ n) ^ 4 < r ^ 2 / 2 →
        Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n))
    (hcover : ∀ S L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-S) (-b), ∀ x ∈ box L,
      ((ℓ n) ^ 2 * t, physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x) ∈ Ω n)
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C) (T : ℝ) (hT : T < 0)
    (K : ℕ → Set (ℝ × LiftSpace)) (hK : ∀ k, IsCompact (K k))
    (hKT : ∀ k z, z ∈ K k → z.1 ≤ T) :
    let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
    let B : ℕ → Profile := fun n => normalizedRadial (meanVelocity (G n)) (ℓ n) (δ n) (c n)
    let W : ℕ → Profile := fun n => normalizedAxial (meanVelocity (G n)) (ℓ n) (δ n) (c n)
    let Q : ℕ → Profile := fun n => normalizedPotential (meanVelocity (G n)) (ℓ n) (δ n) (c n)
    let D : ℝ≥0 := (coefficientBound C h (-T)).toNNReal
    ∃ q : C(AncientDomain T, ℝ), ∃ a : Option Coordinate → (ℝ × LiftSpace) → ℝ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ S, IsCompact S → TendstoUniformlyOn (fun n z => rawLift (Q (σ n)) z.1) q atTop S) ∧
      (∀ S : Set (ℝ × LiftSpace), IsCompact S → (∀ z ∈ S, z.1 ≤ T) →
        MemLp (zeroExtension q) 2 (volume.restrict S) ∧
        ∀ m : ℕ, m ≠ 0 → Tendsto (fun n => ∫ z in S,
          |rawLift (Q (σ n)) z - zeroExtension q z| ^ m) atTop (𝓝 0)) ∧
      (∀ i, Measurable (a i)) ∧
      (∀ k i, MemLp (a i) 2 (volume.restrict (K k))) ∧
      (∀ k i, ∀ᵐ z ∂volume.restrict (K k), |a i z| ≤ D) ∧
      (∀ k i w, MemLp w 2 (volume.restrict (K k)) →
        Tendsto (fun n => ∫ z in K k, observation (B (σ n)) (W (σ n)) i z * w z)
          atTop (𝓝 (∫ z in K k, a i z * w z))) ∧
      (∀ k i (φ : (ℝ × LiftSpace) → ℝ) (L : ℝ≥0),
        AEStronglyMeasurable φ (volume.restrict (K k)) →
        (∀ᵐ z ∂volume.restrict (K k), |φ z| ≤ L) →
        Tendsto (fun n => ∫ z in K k, rawLift (Q (σ n)) z *
          observation (B (σ n)) (W (σ n)) i z * φ z) atTop
          (𝓝 (∫ z in K k, zeroExtension q z * a i z * φ z))) ∧
      (∀ k (Φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ 1 Φ → HasCompactSupport Φ →
        tsupport Φ ⊆ K k →
        Integrable (CIVRawDriftWeakLimit.limitPairing a Φ) volume ∧
          (∫ z, CIVRawDriftWeakLimit.limitPairing a Φ z) = 0) ∧
      (∀ k (Φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
        tsupport Φ ⊆ K k →
        Integrable (CIVRawScalarWeakLimit.limitPairing q a Φ) volume ∧
          (∫ z, CIVRawScalarWeakLimit.limitPairing q a Φ z) = 0) ∧
      ∃ g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ,
        (∀ i j, Measurable (g i j)) ∧
        (∀ k i j, MemLp (g i j) 2 (volume.restrict (K k))) ∧
        (∀ k i j, ∀ᵐ z ∂volume.restrict (K k),
          |g i j z| ≤ (4 * CIVActualScalarLipschitz.jetConstant C (-T)).toNNReal) ∧
        (∀ k i j w, MemLp w 2 (volume.restrict (K k)) →
          Tendsto (fun n => ∫ z in K k, CIVRawDerivativeObservations.observation
            (B (σ n)) (W (σ n)) i j z * w z) atTop (𝓝 (∫ z in K k, g i j z * w z))) ∧
        (∀ k i j (Φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
          tsupport Φ ⊆ K k →
          IntegrableOn (fun z => a (some i) z * directional (CIVDriftCompactness.direction j) Φ z) (K k) ∧
            IntegrableOn (fun z => g i j z * Φ z) (K k) ∧
            (∫ z in K k, a (some i) z * directional (CIVDriftCompactness.direction j) Φ z) =
              -(∫ z in K k, g i j z * Φ z)) ∧
        (∀ (k : ℕ) (i : Fin 4), ∀ᵐ z ∂volume.restrict (K k),
          a (some (.inl i)) z = (a none z / 2) * z.2.1 i) ∧
        (∀ k, ∀ᵐ z ∂volume.restrict (K k),
          (∑ i : Coordinate, g i i z) = a none z) ∧
        (∀ (k : ℕ) (i : Fin 4), ∀ᵐ z ∂volume.restrict (K k),
          g (.inr ()) (.inl i) z = -z.2.1 i * zeroExtension q z) ∧
        ∀ k, ∀ᵐ z ∂volume.restrict (K k), |zeroExtension q z| ≤ D := by
  dsimp only
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  let B : ℕ → Profile := fun n => normalizedRadial (meanVelocity (G n)) (ℓ n) (δ n) (c n)
  let W : ℕ → Profile := fun n => normalizedAxial (meanVelocity (G n)) (ℓ n) (δ n) (c n)
  let Q : ℕ → Profile := fun n => normalizedPotential (meanVelocity (G n)) (ℓ n) (δ n) (c n)
  let D : ℝ≥0 := (coefficientBound C h (-T)).toNNReal
  have hG : ∀ n, ContDiff ℝ ∞ (G n) := fun n => (hdata n).1
  have hBs (n : ℕ) : ContDiff ℝ ∞ (B n) :=
    normalizedRadial_smooth (meanVelocity_contDiff (hG n)) (mean_equivariant (hG n)) _ _ _
  have hWs (n : ℕ) : ContDiff ℝ ∞ (W n) :=
    normalizedAxial_smooth (meanVelocity_contDiff (hG n)) _ _ _
  have hB (n : ℕ) : Continuous (B n) := (hBs n).continuous
  have hW (n : ℕ) : Continuous (W n) := (hWs n).continuous
  have hQ (n : ℕ) : ContDiff ℝ ∞ (Q n) :=
    normalizedPotential_smooth (meanVelocity_contDiff (hG n)) (mean_equivariant (hG n)) _ _ _
  obtain ⟨q, τ, hτ, hlim, hstrong⟩ := actual_scalar_compactness_of_extensions
    hu hp heq hdiv hE hε hbound hdata hcover hℓ hℓ0 hh hhhalf hmargin hc hC T hT
  have hmatch : ∀ S L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-S) (-b), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)] meanVelocity (G n) := by
    intro S L b hb
    filter_upwards [hcover S L b hb] with n hn t ht x hx
    exact (mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 (hn t ht x hx)).2.1
  have hgeom := bounds_of_actual_mean_germs hu hG hbound hℓ hℓ0 hh hhhalf hmargin hc hC hmatch
  have hb (k : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ K k,
      |rawLift (Q n) z| ≤ D ∧ ∀ i, |observation (B n) (W n) i z| ≤ D := by
    obtain ⟨L, hL⟩ := compact_cylinder (hK k) (hKT k)
    filter_upwards [hgeom L L (-T) (neg_pos.mpr hT)] with n hn z hz
    have hj := hn z (hL z hz).1 (hL z hz).2
    refine ⟨hj.1.trans (Real.le_coe_toNNReal _), ?_⟩
    intro i
    exact (observation_abs_le hj.2.1 hj.2.2 i).trans (Real.le_coe_toNNReal _)
  have hrawlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n z => rawLift (Q (τ n)) z.1) q atTop S := hlim
  obtain ⟨a, σ, hσ, ham, ha, hab, haw, hlim', hprod⟩ :=
    exists_scalar_drift_products hB hW hQ K hK hKT (fun _ _ => D) (fun _ => D)
      (fun k i => (hb k).mono (fun n hn z hz => (hn z hz).2 i))
      (fun k => (hb k).mono (fun n hn z hz => (hn z hz).1)) τ hτ hrawlim
  let Dg : ℝ≥0 := (4 * CIVActualScalarLipschitz.jetConstant C (-T)).toNNReal
  have hder := CIVActualDriftDerivative.actual_drift_derivative_bound_of_mean_germs
    hu hG hbound hℓ hℓ0 hh hhhalf hmargin hc hC hmatch
  have hgbound (k : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ K k, ∀ i j,
      |CIVRawDerivativeObservations.observation (B n) (W n) i j z| ≤ Dg := by
    obtain ⟨L, hL⟩ := compact_cylinder (hK k) (hKT k)
    filter_upwards [hder L L (-T) (neg_pos.mpr hT)] with n hn z hz i j
    exact ((hn z (hL z hz).1 (hL z hz).2).2 i j).trans (Real.le_coe_toNNReal _)
  obtain ⟨g, κ, hκ, hgm, hg, hgb, hgw, hrow⟩ :=
    CIVRawDerivativeLimit.exists_refinement_with_derivatives hBs hWs K hK (fun _ => Dg) hgbound
      (fun n => τ (σ n)) (hτ.comp hσ) (fun k i => ha k (some i))
      (fun k i w hwm => haw k (some i) w hwm)
  have hfinalScalar : ∀ S, IsCompact S → TendstoUniformlyOn
      (fun n z => rawLift (Q (τ (σ (κ n)))) z.1) q atTop S := by
    intro S hS
    exact (hlim' S hS).seq_tendstoUniformlyOn κ hκ.tendsto_atTop
  have hfinalWeak (k : ℕ) (i : Option Coordinate) (w : (ℝ × LiftSpace) → ℝ)
      (hwm : MemLp w 2 (volume.restrict (K k))) :
      Tendsto (fun n => ∫ z in K k, observation (B (τ (σ (κ n)))) (W (τ (σ (κ n)))) i z * w z)
        atTop (𝓝 (∫ z in K k, a i z * w z)) := by
    simpa only [Function.comp_def] using (haw k i w hwm).comp hκ.tendsto_atTop
  have hfinalProd (k : ℕ) (i : Option Coordinate) (φ : (ℝ × LiftSpace) → ℝ) (L : ℝ≥0)
      (hφ : AEStronglyMeasurable φ (volume.restrict (K k)))
      (hφb : ∀ᵐ z ∂volume.restrict (K k), |φ z| ≤ L) :
      Tendsto (fun n => ∫ z in K k, rawLift (Q (τ (σ (κ n)))) z *
        observation (B (τ (σ (κ n)))) (W (τ (σ (κ n)))) i z * φ z) atTop
        (𝓝 (∫ z in K k, zeroExtension q z * a i z * φ z)) := by
    simpa only [Function.comp_def] using (hprod k i φ L hφ hφb).comp hκ.tendsto_atTop
  have hfinalMono : StrictMono (fun n => τ (σ (κ n))) := hτ.comp (hσ.comp hκ)
  have hradial (k : ℕ) (i : Fin 4) : ∀ᵐ z ∂volume.restrict (K k),
      a (some (.inl i)) z = (a none z / 2) * z.2.1 i :=
    CIVRawLimitCompatibility.radial_limit (hK k) (ha k) (hfinalWeak k) i
  have hpretrace (k : ℕ) : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (K k),
      (∑ i : Coordinate, CIVRawDerivativeObservations.observation (B n) (W n) i i z) =
        observation (B n) (W n) none z := by
    obtain ⟨L, hL⟩ := compact_cylinder (hK k) (hKT k)
    filter_upwards [hcover L L (-T) (neg_pos.mpr hT)] with n hn
    filter_upwards [ae_restrict_of_ae CIVScalarAxisLimit.ae_off_axis,
      ae_restrict_mem (hK k).measurableSet] with z hzaxis hzK
    let x : SpaceTime := ((ℓ n) ^ 2 * z.1,
      physicalSample (ℓ n) (δ n) (c n) (‖z.2.1‖, z.2.2))
    have hxΩ : x ∈ Ω n := hn z.1 (hL z hzK).1 _ (hL z hzK).2
    have hx := (hdata n).2.2.1 hxΩ
    have hmg := mean_force_germs_of_extension (hdata n).2.1
      (hdata n).2.2.2.1 (hdata n).2.2.2.2.1 hxΩ
    have hd : spatialDivergence (meanVelocity u) x.1 x.2 = 0 :=
      CIVAngularLocal.mean_incompressible_on_cylinder (hu.of_le (by simp)) hx.1
        (mem_ball_zero_iff.mp hx.2) (fun y hy => hdiv (x.1, y) ⟨hx.1, hy⟩)
    exact CIVRawObservationRelations.normalized_trace
      (meanVelocity_contDiff (hG n)) (mean_equivariant (hG n)) (ne_of_gt (hℓ n))
      (ne_of_gt (Real.rpow_pos_of_pos (hℓ n) (2 * h))) (norm_pos_iff.mpr hzaxis)
      ((CIVAngularLocal.divergence_congr_of_eventuallyEq hmg.2.1).symm.trans hd)
  have htrace (k : ℕ) : ∀ᵐ z ∂volume.restrict (K k),
      (∑ i : Coordinate, g i i z) = a none z :=
    CIVRawLimitCompatibility.trace_limit hBs hWs (hK k) hfinalMono (ha k none)
      (hg k) (hfinalWeak k none) (hgw k) (hpretrace k)
  let V : ℕ → Profile := fun n => scaled (ℓ n) (δ n) (c n) (ℓ n)
    (component (meanVelocity (G n)) 0)
  have hcomponents := component_bounds_of_actual_mean_germs hu hbound hℓ hℓ0
    hh hhhalf hmargin hc hmatch
  have hVz (k : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ K k,
      |rawLift (directional (spaceDirection 1) (V n)) z| ≤ jetConstant C (-T) := by
    obtain ⟨L, hL⟩ := compact_cylinder (hK k) (hKT k)
    filter_upwards [hcomponents L L (-T) (neg_pos.mpr hT)] with n hn z hz
    have he := first_exponent_bounds hh.le hhhalf.le 0 1
    have hp := ((hn z.1 (hL z hz).1 _ (hL z hz).2 0).2.1 1).trans
      (time_power_le_jetConstant hC (neg_pos.mpr hT) (hL z hz).1.2 he.1 he.2)
    simpa only [V, δ, rawLift, component_amplitude (hℓ n) h 0, ite_true] using hp
  let e : ℕ → ℝ := fun n => (δ n) ^ 2 * jetConstant C (-T)
  have he : ∀ n, 0 ≤ e n := fun n => mul_nonneg (sq_nonneg _)
    (jetConstant_nonneg hC (neg_pos.mpr hT))
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa only [e, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      using (hδ0.pow 2).mul_const (jetConstant C (-T))
  have herror (k : ℕ) (i : Fin 4) : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (K k),
      |CIVRawDerivativeObservations.observation (B n) (W n) (.inr ()) (.inl i) z +
        z.2.1 i * rawLift (Q n) z| ≤ e n := by
    filter_upwards [hVz k] with n hn
    filter_upwards [ae_restrict_of_ae CIVScalarAxisLimit.ae_off_axis,
      ae_restrict_mem (hK k).measurableSet] with z hzaxis hzK
    exact CIVRawObservationRelations.scalar_curl_error_abs_le (hBs n) (hWs n)
      (V n) (δ n) (norm_pos_iff.mpr hzaxis) (jetConstant_nonneg hC (neg_pos.mpr hT))
      (hn z hzK) i
  have hcurl (k : ℕ) (i : Fin 4) : ∀ᵐ z ∂volume.restrict (K k),
      g (.inr ()) (.inl i) z = -z.2.1 i * zeroExtension q z := by
    apply CIVRawLimitCompatibility.curl_limit hBs hWs hQ (hK k) hfinalMono i
      (hstrong (K k) (hK k) (hKT k)).1 (hg k (.inr ()) (.inl i)) _
      (hgw k (.inr ()) (.inl i)) e he he0 (herror k i)
    simpa only [Function.comp_def, scalarObservation, pow_one] using
      ((hstrong (K k) (hK k) (hKT k)).2 1 (by decide)).comp (hσ.comp hκ).tendsto_atTop
  refine ⟨q, a, fun n => τ (σ (κ n)), hτ.comp (hσ.comp hκ), hfinalScalar,
    ?_, ham, ha, hab, hfinalWeak, hfinalProd, ?_, ?_, g, hgm, hg, hgb, hgw, hrow,
    hradial, htrace, hcurl, ?_⟩
  · intro S hS hST
    refine ⟨(hstrong S hS hST).1, ?_⟩
    intro m hm
    simpa only [Function.comp_def, scalarObservation] using
      ((hstrong S hS hST).2 m hm).comp (hσ.comp hκ).tendsto_atTop
  · intro k Φ hΦ hΦc hs
    have hprediv := CIVPrelimitWeakDivergence.weak_divergence_of_actual_extensions
      hu hdiv hdata hcover hℓ (fun n => Real.rpow_pos_of_pos (hℓ n) (2 * h))
    obtain ⟨L, hL⟩ := compact_cylinder (hK k) (hKT k)
    have hzero : ∀ᶠ n in atTop,
        (∫ z, CIVRawDriftWeakLimit.prelimitPairing (B n) (W n) Φ z) = 0 := by
      filter_upwards [hprediv L L (-T) (neg_pos.mpr hT)] with n hn
      exact (hn.2 Φ hΦ hΦc (fun z hz => hL z (hs hz))).2
    exact CIVRawDriftWeakLimit.integral_eq_zero_of_eventual_identity hB hW (hK k)
      (hτ.comp hσ) (ha k) (haw k) hΦ hΦc hs hzero
  · intro k Φ hΦ hΦc hs
    obtain ⟨L, hL⟩ := compact_cylinder (hK k) (hKT k)
    have hres := through_axis_residual_of_actual_extensions hu hp heq hE hε hbound
      hℓ hℓ0 hh hhhalf hmargin hc hC (neg_pos.mpr hT) hdiv hdata hcover
      hΦ hΦc (fun z hz => hL z (hs hz))
    exact CIVRawScalarWeakLimit.integral_eq_zero_of_residual hB hW hQ (hτ.comp hσ)
      hlim' (hK k) (hKT k) D ((hb k).mono (fun n hn z hz => (hn z hz).1))
      (ha k) (hprod k) hΦ hΦc hs hres.2
  · intro k
    exact CIVRawScalarAxisLimit.ae_abs_le_zeroExtension hτ hlim (hK k) (hKT k) D
      ((hb k).mono fun n hn z hz => (hn z hz).1)

end Mettapedia.FluidDynamics.NavierStokes.CIVActualDriftCompactness
