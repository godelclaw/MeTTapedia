import MettapediaNS.CIVOriginalAnnulus
import MettapediaNS.CIVImportedGradientIntegral
import Mathlib.MeasureTheory.Function.EssSup

/-!
# The weighted angular-defect criterion for the original fluid

The actual annular derivative estimate supplies the cutoff price. The
geometric enstrophy estimate then gives decay of the original gradient,
which is identified with the suitable weak gradient and fed to the local
CKN criterion. The absorption threshold precedes the fluid, annulus,
cutoff and anisotropic constants.

The defect below is the essential supremum of the exact weighted sum of
the fluctuation amplitude and its spatial operator derivative. The angular
mean is the vector-field average about the fixed third axis. The full
mean bounds include all three components, hence swirl, and both ordered
second meridional derivatives. The equations and imported suitability
are at viscosity one on the explicit unit cylinder.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRobustCriterion

open Set Filter Function MeasureTheory Metric
open CKN.Foundation.Parabolic
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVPartialDiffusion CIVComponentRescaling CIVAngularEquation
open CIVCoordinateMomentum CIVOriginalAnnulus CIVImportedGradientIntegral
open scoped Topology ContDiff ENNReal

/-- The complete component bounds used by the geometric argument, on the
actual mean and its first and both ordered second meridional derivatives. -/
def FullMeanCIVBounds (u : VelocityField) (r C h : ℝ) : Prop :=
  ∀ z : ProfilePoint,
    (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
    0 ≤ z.2.1 → ∀ i : Fin 3,
    |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2)))

/-- The literal nonnegative extended essential supremum of the physical
weighted C1 sum, on the backward open cylinder. -/
def defectEssSup (u : VelocityField) (r : ℝ) : ℝ≥0∞ :=
  essSup (fun z : SpaceTime => ENNReal.ofReal (weightedDefect u z))
    (volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))

theorem weightedDefect_nonneg_on_cylinder {u : VelocityField} {r : ℝ} {z : SpaceTime}
    (hz : z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r) : 0 ≤ weightedDefect u z := by
  exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (neg_nonneg.mpr hz.1.2.le) (norm_nonneg _))

theorem ae_weightedDefect_le_of_defectEssSup_le {u : VelocityField} {r ε : ℝ}
    (hε : 0 ≤ ε) (hE : defectEssSup u r ≤ ENNReal.ofReal ε) :
    ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε := by
  filter_upwards [ENNReal.ae_le_essSup (fun z : SpaceTime => ENNReal.ofReal (weightedDefect u z))]
    with z hz
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp (hz.trans hE)

theorem shrinking_cylinder_subset_unit {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ⊆ CIVLocalCutoff.cylinder (-1) 0 1 := by
  have hstart : -1 ≤ -(r ^ 2) := by nlinarith
  intro z hz
  exact ⟨⟨hstart.trans_lt hz.1.1, hz.1.2⟩, ball_subset_ball hr1 hz.2⟩

/-- The principal threshold is universal; the full-fluid annular constant
is constructed internally and appears only in the geometric cutoff bill. -/
theorem exists_universal_regular_scale :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {u : VelocityField} {p : PressureField} {D : ParabolicPoint → Fin 3 → Vec3}
        {C h r : ℝ},
      0 ≤ C → 0 < h → h < 1 / 2 → 0 < r → r < 1 →
      ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1) →
      (∀ t ∈ Ioo (-1 : ℝ) 0,
        ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) 1)) →
      (∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
        navierStokesResidual u p t x = 0) →
      (∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
        spatialDivergence u t x = 0) →
      CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) 3
        (nativeVelocity u) D (nativePressure p) 0 →
      CIV.GlobalEnergyClass (nativeVelocity u) D (nativePressure p) →
      FullMeanCIVBounds u r C h →
      (∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r),
        weightedDefect u z ≤ ε₀) → CIV.IsBoundedNear (nativeVelocity u) 0 := by
  obtain ⟨ε₀, hε₀, hcore⟩ := CIVInnerBallGradient.exists_universal_inner_ball_decay
  refine ⟨ε₀, hε₀, ?_⟩
  intro u p D C h r hC hh hhhalf hr hr1 hu hp heq hdiv hsol henergy hbound hE
  obtain ⟨ρ, R, a₁, K, hρ, hρR, hRr, ha₁, hK, hsource⟩ :=
    original_unforced_annulus_C1_bound hu hp heq hdiv hsol henergy hr hr1
  have hsub := shrinking_cylinder_subset_unit hr hr1.le
  have hstart : -1 ≤ -(r ^ 2) := by nlinarith
  have htime {t : ℝ} (ht : t ∈ Ioo (-(r ^ 2)) 0) : t ∈ Ioo (-1 : ℝ) 0 :=
    ⟨hstart.trans_lt ht.1, ht.2⟩
  have hur := hu.mono hsub
  have hpr : ∀ t ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r) :=
    fun t ht => (hp t (htime ht)).mono (ball_subset_ball hr1.le)
  have heqr : ∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ x ∈ ball (0 : Space) r,
      navierStokesResidual u p t x = 0 :=
    fun t ht x hx => heq t (htime ht) x (ball_subset_ball hr1.le hx)
  have hdivr : ∀ t ∈ Ioo (-(r ^ 2)) 0, ∀ x ∈ ball (0 : Space) r,
      spatialDivergence u t x = 0 :=
    fun t ht x hx => hdiv t (htime ht) x (ball_subset_ball hr1.le hx)
  obtain ⟨a, ha, _, hdecay, _⟩ := hcore hρ hρR hRr hh hhhalf hC hK ha₁.2
    hur hpr heqr hdivr hE hbound hsource
  exact original_suitable_bounded_of_ball_decay hur ha.1 (hstart.trans_lt ha.1) ha.2
    hρ (hρR.trans hRr) ((hρR.trans hRr).trans hr1) hsol henergy
    (nativeVelocity_contDiffOn hu).continuousOn hdecay

/-- The exact weighted essential-supremum defect tending to zero excludes
the candidate singular point of the actual unforced suitable fluid. -/
theorem regular_of_defectEssSup_vanishing
    {u : VelocityField} {p : PressureField} {D : ParabolicPoint → Fin 3 → Vec3} {C h : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hhhalf : h < 1 / 2)
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1))
    (hp : ∀ t ∈ Ioo (-1 : ℝ) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) 1))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      navierStokesResidual u p t x = 0)
    (hdiv : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      spatialDivergence u t x = 0)
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) 3
      (nativeVelocity u) D (nativePressure p) 0)
    (henergy : CIV.GlobalEnergyClass (nativeVelocity u) D (nativePressure p))
    (hbound : FullMeanCIVBounds u 1 C h)
    (hE : Tendsto (defectEssSup u) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    CIV.IsBoundedNear (nativeVelocity u) 0 := by
  obtain ⟨ε₀, hε₀, hcriterion⟩ := exists_universal_regular_scale
  have hevent := hE.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hε₀))
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < 1 ∧ defectEssSup u r < ENNReal.ofReal ε₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      hevent] with r hr hr1 hEr
    exact ⟨hr, hr1, hEr⟩
  obtain ⟨r, hr, hr1, hEr⟩ := hsmall.exists
  have hbr : FullMeanCIVBounds u r C h := by
    intro z hz hrad i
    exact hbound z (by simpa only [one_pow] using
      shrinking_cylinder_subset_unit hr hr1.le hz) hrad i
  exact hcriterion hC hh hhhalf hr hr1 hu hp heq hdiv hsol henergy hbr
    (ae_weightedDefect_le_of_defectEssSup_le hε₀.le hEr.le)

/-- The conclusion is a bound on the original physical velocity on an
actual backward cylinder, with no extension through time zero assumed. -/
theorem physical_bound_of_defectEssSup_vanishing
    {u : VelocityField} {p : PressureField} {D : ParabolicPoint → Fin 3 → Vec3} {C h : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hhhalf : h < 1 / 2)
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1))
    (hp : ∀ t ∈ Ioo (-1 : ℝ) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) 1))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      navierStokesResidual u p t x = 0)
    (hdiv : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      spatialDivergence u t x = 0)
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) 3
      (nativeVelocity u) D (nativePressure p) 0)
    (henergy : CIV.GlobalEnergyClass (nativeVelocity u) D (nativePressure p))
    (hbound : FullMeanCIVBounds u 1 C h)
    (hE : Tendsto (defectEssSup u) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ ℓ M : ℝ, 0 < ℓ ∧
      ∀ z ∈ CIVLocalCutoff.cylinder (-(ℓ ^ 2)) 0 ℓ, ‖u z‖ ≤ M := by
  exact physical_bound_of_coordinate_bound u
    (regular_of_defectEssSup_vanishing hC hh hhhalf hu hp heq hdiv hsol henergy hbound hE)

end Mettapedia.FluidDynamics.NavierStokes.CIVRobustCriterion
