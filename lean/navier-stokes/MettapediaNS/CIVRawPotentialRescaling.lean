import MettapediaNS.CIVActualPotentialEquation
import MettapediaNS.CIVRawScalarSources

/-!
# The actual scalar equation under raw anisotropic rescaling

The same raw velocity components, potential vorticity and swirl
coefficient yield radial diffusion with coefficient one and axial
diffusion with coefficient delta squared. Their equation retains the
actual Cartesian curl force, normalized by ell^5 delta and physical
radius. This local identity imposes no uniform force-derivative bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawPotentialRescaling

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.SpatialCurl
open CIVComponentRescaling CIVPartialDiffusion CIVActualCirculation CIVRawCirculationRescaling CIVCirculation
open CIVRawPotentialVorticity CIVActualMeridianMomentum CIVActualPotentialEquation
open CIVSwirlAxisBound
open scoped Topology ContDiff

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

/-- The actual cylindrical scalar operator before lifting the radial
coordinate into four dimensions. A is swirl divided by radius. -/
def potentialOperator (δ : ℝ) (V W A Q : Profile) : Profile := fun p =>
  directional dt Q p + V p * directional dr Q p + W p * directional dz Q p -
    directional dr (directional dr Q) p - 3 * directional dr Q p / p.2.1 -
    δ ^ 2 * directional dz (directional dz Q) p - directional dz (fun q => A q ^ 2) p

/-- Every term scales by ell^5 delta, including the swirl source and
the radial curvature diffusion. Axial diffusion keeps delta squared. -/
theorem potentialOperator_scaled {Q A : Profile}
    (hQ : ContDiff ℝ ∞ Q) (hA : ContDiff ℝ ∞ A) (V W : Profile)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    potentialOperator δ (scaled ℓ δ c ℓ V) (scaled ℓ δ c (ℓ * δ) W)
      (scaled ℓ δ c (ℓ ^ 2 * δ) A) (scaled ℓ δ c (ℓ ^ 3 * δ) Q) p =
        ℓ ^ 5 * δ * potentialOperator 1 V W A Q (sample ℓ δ c p) := by
  have hAsq : (fun q => scaled ℓ δ c (ℓ ^ 2 * δ) A q ^ 2) =
      scaled ℓ δ c ((ℓ ^ 2 * δ) ^ 2) (fun q => A q ^ 2) := by
    funext q
    simp only [scaled]
    ring
  unfold potentialOperator
  rw [second_directional_scaled ((hQ.of_le (by simp)).contDiffAt) 0 0,
    second_directional_scaled ((hQ.of_le (by simp)).contDiffAt) 1 1,
    directional_scaled (hQ.differentiable (by simp) _) 0,
    directional_scaled (hQ.differentiable (by simp) _) 1,
    directional_time_scaled hQ, hAsq,
    directional_scaled ((hA.pow 2).differentiable (by simp) _) 1]
  simp only [scaled, sample, spaceScale, show (1 : Fin 2) ≠ 0 by decide,
    ite_false, ite_true, one_pow, one_mul]
  field_simp

theorem normalizedAngularCoefficient_eq_scaled {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) :
    CIVRawScalarSources.swirlCoefficient v ℓ δ c =
      scaled ℓ δ c (ℓ ^ 2 * δ) (angularCoefficient v) := by
  funext p
  rw [CIVRawScalarSources.swirlCoefficient,
    axisQuotient_scaled (CIVMeridianProfiles.component_smooth hv 1) hℓ]
  simp only [scaled, angularCoefficient]
  ring

theorem potentialOperator_one_actual (v : VelocityField) (p : ProfilePoint) :
    potentialOperator 1 (component v 0) (component v 2) (angularCoefficient v) (actualPotential v) p =
      scalarResidual v p := by
  simp only [potentialOperator, scalarResidual, one_pow, one_mul]
  ring

/-- The normalized equation is obtained from actual momentum and
physical incompressibility at the SAME sampled point. -/
theorem potentialOperator_normalized {v F : VelocityField} {P : PressureField}
    (hv : ContDiff ℝ ∞ v) (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) {p : ProfilePoint} (hp : p.2.1 ≠ 0)
    (hdiv : spatialDivergence v (ℓ ^ 2 * p.1) (physicalSample ℓ δ c p.2) = 0)
    (hforce : (fun y => navierStokesResidual v P (ℓ ^ 2 * p.1) y)
      =ᶠ[𝓝 (physicalSample ℓ δ c p.2)] fun y => F (ℓ ^ 2 * p.1, y)) :
    potentialOperator δ (scaled ℓ δ c ℓ (component v 0))
      (scaled ℓ δ c (ℓ * δ) (component v 2)) (CIVRawScalarSources.swirlCoefficient v ℓ δ c)
      (normalizedPotential v ℓ δ c) p =
        ℓ ^ 5 * δ * spatialCurl F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) 1 / (ℓ * p.2.1) := by
  have hs : (sample ℓ δ c p).2.1 ≠ 0 := mul_ne_zero hℓ hp
  have he := scalarResidual_eq_force_curl hv hF hP hrot hs hdiv hforce
  rw [normalizedPotential_eq_scaled hv hℓ hδ, normalizedAngularCoefficient_eq_scaled hv hℓ,
    potentialOperator_scaled (actualPotential_smooth hv hrot) (angularCoefficient_smooth hv hrot)
      _ _ hℓ hδ hp, potentialOperator_one_actual, he]
  simp only [sample, CIVMeridianProfiles.meridianPoint, physicalSample]
  ring

/-- The normalized radial--axial divergence is the actual physical
divergence times ell squared. This is the constraint before radial lift. -/
theorem meridianDivergence_scaled {V W : Profile}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    meridianDivergence (scaled ℓ δ c ℓ V) (scaled ℓ δ c (ℓ * δ) W) p =
      ℓ ^ 2 * meridianDivergence V W (sample ℓ δ c p) := by
  unfold meridianDivergence
  rw [directional_scaled (hV.differentiable (by simp) _) 0,
    directional_scaled (hW.differentiable (by simp) _) 1]
  simp only [scaled, sample, spaceScale, show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true]
  field_simp

theorem normalized_meridianDivergence_eq_actual {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    meridianDivergence (scaled ℓ δ c ℓ (component v 0))
      (scaled ℓ δ c (ℓ * δ) (component v 2)) p =
        ℓ ^ 2 * spatialDivergence v (ℓ ^ 2 * p.1) (physicalSample ℓ δ c p.2) := by
  rw [meridianDivergence_scaled (CIVMeridianProfiles.component_smooth hv 0)
    (CIVMeridianProfiles.component_smooth hv 2) hℓ hδ hp]
  have hd := divergence_eq_actual hv (t := (sample ℓ δ c p).1) (x := (sample ℓ δ c p).2)
    (fun θ y => hrot ((sample ℓ δ c p).1, y) θ) (mul_ne_zero hℓ hp)
  exact congrArg (fun a : ℝ => ℓ ^ 2 * a) hd

/-- The same smooth representative supplies its angular mean,
canonical mean pressure and internally generated Reynolds force. Only
their actual local momentum germ and physical divergence are needed. -/
theorem potentialOperator_actual_mean {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) {p : ProfilePoint} (hp : p.2.1 ≠ 0)
    (hdiv : spatialDivergence (CIVAngularEquation.meanVelocity g)
      (ℓ ^ 2 * p.1) (physicalSample ℓ δ c p.2) = 0)
    (hforce : (fun y => navierStokesResidual (CIVAngularEquation.meanVelocity g)
      (CIVAngularEquation.meanPressure (CIVPressureGauge.canonicalPressure g)) (ℓ ^ 2 * p.1) y)
        =ᶠ[𝓝 (physicalSample ℓ δ c p.2)] fun y => CIVAngularSmooth.internalForce g (ℓ ^ 2 * p.1, y)) :
    potentialOperator δ (scaled ℓ δ c ℓ (component (CIVAngularEquation.meanVelocity g) 0))
      (scaled ℓ δ c (ℓ * δ) (component (CIVAngularEquation.meanVelocity g) 2))
      (CIVRawScalarSources.swirlCoefficient (CIVAngularEquation.meanVelocity g) ℓ δ c)
      (normalizedPotential (CIVAngularEquation.meanVelocity g) ℓ δ c) p =
        ℓ ^ 5 * δ * spatialCurl (CIVAngularSmooth.internalForce g)
          (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) 1 / (ℓ * p.2.1) := by
  have hF : ContDiff ℝ ∞ (CIVAngularSmooth.internalForce g) := by
    rw [← contDiffOn_univ]
    exact CIVAngularSmooth.internalForce_contDiffOn isOpen_univ
      (fun _ _ _ => mem_univ _) hg.contDiffOn
  have hrot : ∀ q : SpaceTime, ∀ θ, CIVAngularEquation.meanVelocity g
      (q.1, SwirlBudget.rot θ q.2) = SwirlBudget.rot θ (CIVAngularEquation.meanVelocity g q) := by
    intro q θ
    exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ q.2
  exact potentialOperator_normalized (CIVAngularSmooth.meanVelocity_contDiff hg) hF
    (CIVPressureGauge.meanPressure_smooth (CIVPressureGauge.canonicalPressure_smooth hg))
    hrot hℓ hδ hp hdiv hforce

end Mettapedia.FluidDynamics.NavierStokes.CIVRawPotentialRescaling
