import MettapediaNS.CIVRobustCriterion
import CIV.Statements.AnisotropicBounds
import CIV.Identities.VorticityEquation

/-!
# The published CIV bounds in the physical regularity criterion

The exact `CIV.AnisotropicBounds` predicate implies the component bounds
used by the geometric argument, with the same constant and exponent.
The two mixed orders agree because the same actual angular mean is smooth
on the open cylinder. No independently prescribed derivative array or
extra derivative bound is needed. The final consumer retains the original
fluid, pressure, suitable weak gradient and terminal energy class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVStandardMeanBounds

open Set Filter Function Metric MeasureTheory
open CKN.Foundation.Parabolic
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVPartialDiffusion CIVComponentRescaling CIVAngularEquation
open CIVCoordinateMomentum CIVRobustCriterion
open scoped Topology ContDiff

private def meridianChart (p : ProfilePoint) : Vec3 × ℝ :=
  (CIV.meridional p.2.1 p.2.2, p.1)

private def meridianLinear : ProfilePoint →L[ℝ] (Vec3 × ℝ) :=
  (ContinuousLinearMap.pi (fun i : Fin 3 =>
    if i = 0 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    else if i = 1 then 0
    else (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))

private theorem meridianLinear_apply (p : ProfilePoint) :
    meridianLinear p = meridianChart p := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [meridianLinear, meridianChart, CIV.meridional]
  · rfl

private def nativeDirection (j : Fin 2) : Fin 3 := if j = 0 then 0 else 2

private theorem meridianLinear_direction (j : Fin 2) :
    meridianLinear (spaceDirection j) = (CKN.basisVec (nativeDirection j), 0) := by
  fin_cases j <;> apply Prod.ext
  · funext i
    fin_cases i <;> simp [meridianLinear, spaceDirection, nativeDirection, CKN.basisVec]
  · rfl
  · funext i
    fin_cases i <;> simp [meridianLinear, spaceDirection, nativeDirection, CKN.basisVec]
  · rfl

private theorem directional_pullback {g : ParabolicPoint → ℝ} {p : ProfilePoint}
    (hg : DifferentiableAt ℝ (fun z : Vec3 × ℝ => g z) (meridianChart p)) (j : Fin 2) :
    directional (spaceDirection j) (fun q => g (meridianChart q)) p =
      CKN.spatialPartial g (nativeDirection j) (meridianChart p) := by
  have hm : HasFDerivAt meridianChart meridianLinear p :=
    meridianLinear.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q => (meridianLinear_apply q).symm)
  have hh := (hg.hasFDerivAt.comp p hm).fderiv
  simp only [Function.comp_def] at hh
  unfold directional
  rw [hh, CIV.spatialPartial_eq_jointFDeriv hg]
  simp only [ContinuousLinearMap.comp_apply, meridianLinear_direction]

private theorem second_pullback {g : ParabolicPoint → ℝ} {p : ProfilePoint}
    (hg : ContDiffOn ℝ ∞ (fun z : Vec3 × ℝ => g z) CIV.unitCylinder)
    (hp : meridianChart p ∈ CIV.unitCylinder) (j k : Fin 2) :
    directional (spaceDirection j)
      (directional (spaceDirection k) (fun q => g (meridianChart q))) p =
      CKN.spatialSecondPartial g (nativeDirection k) (nativeDirection j) (meridianChart p) := by
  have hmc : Continuous meridianChart :=
    meridianLinear.continuous.congr (fun q => meridianLinear_apply q)
  have he : directional (spaceDirection k) (fun q => g (meridianChart q)) =ᶠ[𝓝 p]
      (fun q => CKN.spatialPartial g (nativeDirection k) (meridianChart q)) := by
    filter_upwards [hmc.continuousAt.eventually (CIV.isOpen_unitCylinder_prod.mem_nhds hp)]
      with q hq
    exact directional_pullback
      ((hg.contDiffAt (CIV.isOpen_unitCylinder_prod.mem_nhds hq)).differentiableAt (by simp)) k
  change fderiv ℝ (directional (spaceDirection k) (fun q => g (meridianChart q))) p _ = _
  rw [he.fderiv_eq]
  exact directional_pullback
    (((CIV.contDiffOn_spatialPartial hg (nativeDirection k)).contDiffAt
      (CIV.isOpen_unitCylinder_prod.mem_nhds hp)).differentiableAt (by simp)) j

private theorem component_pullback (v : VelocityField) (i : Fin 3) :
    (fun q => nativeVelocity v (meridianChart q) i) = component v i := by
  funext p
  change v (p.1, WithLp.toLp 2 (CIV.meridional p.2.1 p.2.2)) i =
    v (p.1, pack p.2.1 0 p.2.2) i
  have he : (WithLp.toLp 2 (CIV.meridional p.2.1 p.2.2) : Space) = pack p.2.1 0 p.2.2 := by
    ext j
    fin_cases j <;> simp [CIV.meridional, pack, coordinateVector]
  rw [he]

private theorem meridian_mem_unit {p : ProfilePoint}
    (hp : (p.1, pack p.2.1 0 p.2.2) ∈ CIVLocalCutoff.cylinder (-1) 0 1) :
    meridianChart p ∈ CIV.unitCylinder := by
  refine ⟨?_, hp.1⟩
  have he : (WithLp.toLp 2 (CIV.meridional p.2.1 p.2.2) : Space) = pack p.2.1 0 p.2.2 := by
    ext j
    fin_cases j <;> simp [CIV.meridional, pack, coordinateVector]
  change CIV.meridional p.2.1 p.2.2 ∈ vec3Ball 0 1
  rw [mem_vec3Ball, sub_zero, vec3EuclideanNorm_eq_l2, he]
  exact mem_ball_zero_iff.mp hp.2

private theorem meridional_mean_bound {u : VelocityField} {C h : ℝ}
    (hb : CIV.AnisotropicBounds C h (nativeVelocity (meanVelocity u)))
    (p : ProfilePoint) (hp' : meridianChart p ∈ CIV.unitCylinder) (i : Fin 3)
    (a b : ℕ) (hab : a + b ≤ 2) :
    |CIV.meridionalPartial (fun z => nativeVelocity (meanVelocity u) z i) a b
      (meridianChart p)| ≤
    C * (-p.1) ^ (-componentWeight h i - a / 2 - (1 / 2 - h) * b) := by
  have hh := hb a b hab p.2.1 p.2.2 p.1 hp'
  fin_cases i
  · simpa [componentWeight, meridianChart] using hh.1
  · have hi := (le_add_of_nonneg_left (abs_nonneg
      (CIV.meridionalPartial (fun z => nativeVelocity (meanVelocity u) z 2) a b
        (meridianChart p)))).trans hh.2
    convert! hi using 1
    norm_num [componentWeight, meridianChart]
    ring_nf
    simp
  · have hi := (le_add_of_nonneg_right (abs_nonneg
      (CIV.meridionalPartial (fun z => nativeVelocity (meanVelocity u) z 1) a b
        (meridianChart p)))).trans hh.2
    convert! hi using 1
    norm_num [componentWeight, meridianChart]
    ring_nf
    simp

/-- The pinned published CIV predicate supplies all physical mean bounds,
including swirl and both mixed orders, with unchanged `C` and `h`. -/
theorem fullMeanCIVBounds_of_anisotropicBounds
    {u : VelocityField} {C h : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1))
    (hb : CIV.AnisotropicBounds C h (nativeVelocity (meanVelocity u))) :
    FullMeanCIVBounds u 1 C h := by
  have hv := nativeVelocity_contDiffOn (CIVAngularSmooth.meanVelocity_contDiffOn_cylinder hu)
  have hg (i : Fin 3) : ContDiffOn ℝ ∞
      (fun z : Vec3 × ℝ => nativeVelocity (meanVelocity u) z i) CIV.unitCylinder :=
    (contDiffOn_pi.mp hv) i
  intro p hp _ i
  have hp' : meridianChart p ∈ CIV.unitCylinder :=
    meridian_mem_unit (by simpa only [one_pow] using hp)
  have hbound := meridional_mean_bound hb p hp' i
  have hfirst (j : Fin 2) := directional_pullback
    (((hg i).contDiffAt (CIV.isOpen_unitCylinder_prod.mem_nhds hp')).differentiableAt (by simp)) j
  have hsecond (j k : Fin 2) := second_pullback (hg i) hp' j k
  rw [component_pullback] at hfirst hsecond
  refine ⟨?_, ?_, ?_⟩
  · have hz := hbound 0 0 (by norm_num)
    simp only [CIV.meridionalPartial, Function.iterate_zero_apply, Nat.cast_zero,
      zero_div, mul_zero, sub_zero] at hz
    exact (congrFun (component_pullback (meanVelocity u) i) p ▸ hz)
  · intro j
    rw [hfirst]
    fin_cases j
    · refine (hbound 1 0 (by norm_num)).trans (le_of_eq ?_)
      refine congrArg (fun t : ℝ => C * (-p.1) ^ t) ?_
      norm_num [spaceWeight]
      ring
    · refine (hbound 0 1 (by norm_num)).trans (le_of_eq ?_)
      refine congrArg (fun t : ℝ => C * (-p.1) ^ t) ?_
      norm_num [spaceWeight]
      ring
  · intro j k
    rw [hsecond]
    fin_cases j <;> fin_cases k
    · refine (hbound 2 0 (by norm_num)).trans (le_of_eq ?_)
      refine congrArg (fun t : ℝ => C * (-p.1) ^ t) ?_
      norm_num [spaceWeight]
      ring
    · refine (hbound 1 1 (by norm_num)).trans (le_of_eq ?_)
      refine congrArg (fun t : ℝ => C * (-p.1) ^ t) ?_
      norm_num [spaceWeight]
      ring
    · change |CKN.spatialSecondPartial (fun z => nativeVelocity (meanVelocity u) z i)
        0 2 (meridianChart p)| ≤ _
      refine (congrArg abs (CIV.spatialSecondPartial_comm (hg i) hp' 0 2)).le.trans ?_
      refine (hbound 1 1 (by norm_num)).trans (le_of_eq ?_)
      refine congrArg (fun t : ℝ => C * (-p.1) ^ t) ?_
      norm_num [spaceWeight]
      ring
    · refine (hbound 0 2 (by norm_num)).trans (le_of_eq ?_)
      refine congrArg (fun t : ℝ => C * (-p.1) ^ t) ?_
      norm_num [spaceWeight]
      ring

/-- The normalized regularity theorem accepts the exact published full CIV
anisotropic mean bounds. The angular defect is the unchanged physical
weighted essential supremum of amplitude plus operator derivative. -/
theorem regular_of_anisotropicBounds_and_defect_vanishing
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
    (hbound : CIV.AnisotropicBounds C h (nativeVelocity (meanVelocity u)))
    (hE : Tendsto (defectEssSup u) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    CIV.IsBoundedNear (nativeVelocity u) 0 := by
  exact regular_of_defectEssSup_vanishing hC hh hhhalf hu hp heq hdiv hsol henergy
    (fullMeanCIVBounds_of_anisotropicBounds hu hbound) hE

end Mettapedia.FluidDynamics.NavierStokes.CIVStandardMeanBounds
