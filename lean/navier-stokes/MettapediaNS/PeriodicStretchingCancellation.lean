import Mettapedia.Analysis.UnitTorusContinuousRate
import Mettapedia.FluidDynamics.NavierStokes.StochasticLagrangian.FullVorticityGradientTransport

/-!
# Mean-subtracted cancellation of actual periodic vortex stretching

The signed component `(curl u · grad) u_i` is tested against an ordinary
periodic function. Integration by parts moves its derivative to the test,
and divergence of curl permits subtracting any constant from `u_i`.
This is the local cancellation used in the CLMS Hardy-space argument.
It is not the endpoint Hardy maximal-function bound.
-/

set_option autoImplicit false
noncomputable section

namespace MettapediaNS.PeriodicStretchingCancellation

open scoped RealInnerProductSpace
open MeasureTheory Mettapedia.Analysis Mettapedia.FluidDynamics.NavierStokes
open PeriodicFourierTriad PancakeCurlOutputTail PancakeHigherDerivativeMoments
open PancakeBlockReality PancakeCoefficientLimitEquation PancakeInfiniteRealCurl
open PancakeFourierTranslationCurve PancakeHaarTransportRate
open LocalLowDiffusionBudget LocalSpatialVorticityJets LocalWeightedCurlCancellation
open LocalVorticitySeparation LocalAlignmentForcing LocalProjectionTransport
open FullLambVector FullVorticityGradientTransport

local notation "T3" => UnitAddTorus (Fin 3)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The full signed stretching component, without a Fourier cutoff. -/
def componentSource (u : FourierVelocity) (i : Fin 3) (x : T3) : ℝ :=
  ∑ j : Fin 3, fullVorticity u x j * velocityJet u j x i

theorem componentSource_eq_strain (u : FourierVelocity)
    (hu : Summable (fourierMoment 1 u)) (i : Fin 3) (x : T3) :
    componentSource u i x = fullStrainOperator u x (fullVorticity u x) i := by
  have h := congrArg (fun v => v i)
    (directional_velocityJet u hu x (fullVorticity u x))
  simpa [componentSource, gradient_vorticity, Finset.sum_apply] using h

theorem continuous_componentSource (u : FourierVelocity)
    (hu : Summable (fourierMoment 1 u)) (i : Fin 3) :
    Continuous (componentSource u i) := by
  apply continuous_finsetSum
  intro j _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp
    (continuous_fullVorticity u hu)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
        (continuous_velocityJet u j))

/-- The same source is the non-diffusive material source of actual curl.
The equation and its transport are supplied by the existing NS identity. -/
theorem componentSource_eq_material_inviscid (u : FourierVelocity)
    (hu : Summable (fourierMoment 3 u))
    (hd : ∀ q, modeDot q (u q) = 0)
    (hr : ∀ q, u (-q) = coefficientConjugate (u q)) (i : Fin 3) (x : T3) :
    componentSource u i x =
      fullVorticity (infiniteVelocityRHS 0 u) x i + transportVorticity u u x i := by
  have h := congrArg (fun v => v i) (SpatialVorticityInviscidRate.fullVorticity_inviscidRHS
    u hu hd hr x)
  rw [componentSource_eq_strain u
    (summable_fourierMoment_of_le u (by omega : 1 ≤ 3) hu)]
  simpa using h.symm

/-- Actual integration by parts, with the freely chosen local mean retained.
No derivative of vorticity occurs on the right. -/
theorem integral_test_component_eq (u : FourierVelocity)
    (hu : Summable (fourierMoment 3 u)) (i : Fin 3) (c : ℝ)
    (φ : T3 → ℝ) (dφ : Fin 3 → T3 → ℝ)
    (hφ : Continuous φ) (hdφ : ∀ j, Continuous (dφ j))
    (hderiv : ∀ j x h, HasDerivAt (fun t => φ (x + coordinateShift j t))
      (dφ j (x + coordinateShift j h)) h) :
    (∫ x : T3, φ x * componentSource u i x) =
      -(∫ x : T3, (realFullField u x i - c) *
        ∑ j : Fin 3, fullVorticity u x j * dφ j x) := by
  have hu1 := summable_fourierMoment_of_le u (by omega : 1 ≤ 3) hu
  have hw := continuous_fullVorticity u hu1
  have hf : Continuous (fun x : T3 => realFullField u x i - c) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      (continuous_realFullField u)).sub continuous_const
  have hwj (j : Fin 3) : Continuous (fun x : T3 => fullVorticity u x j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp hw
  have hdwj (j : Fin 3) : Continuous (fun x : T3 => fullCurlGradient u j x j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp
      (LocalSquaredGapGradient.continuous_fullCurlGradient u j)
  have hdu (j : Fin 3) : Continuous (fun x : T3 => velocityJet u j x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_velocityJet u j)
  have hibp (j : Fin 3) := UnitTorusContinuousRate.integral_rate_mul
    (fun x => realFullField u x i - c) (fun x => φ x * fullVorticity u x j)
    (fun x => velocityJet u j x i)
    (fun x => dφ j x * fullVorticity u x j + φ x * fullCurlGradient u j x j)
    (coordinateShift j) hf (hφ.mul (hwj j)) (hdu j)
    (((hdφ j).mul (hwj j)).add (hφ.mul (hdwj j)))
    (continuous_coordinateShift j) (coordinateShift_zero j)
    (fun x h =>
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt h
        (hasDerivAt_realFullField_shift u hu1 j x h)).sub_const c))
    (fun x h => (hderiv j x h).mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp_hasDerivAt h
        (hasDerivAt_fullVorticity_shift u hu j x h)))
  have hi₁ (j : Fin 3) : Integrable (fun x : T3 =>
      velocityJet u j x i * (φ x * fullVorticity u x j)) :=
    ((hdu j).mul (hφ.mul (hwj j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ (j : Fin 3) : Integrable (fun x : T3 => (realFullField u x i - c) *
      (dφ j x * fullVorticity u x j + φ x * fullCurlGradient u j x j)) :=
    (hf.mul (((hdφ j).mul (hwj j)).add (hφ.mul (hdwj j)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum := congrArg (fun f : Fin 3 → ℝ => ∑ j, f j) (funext hibp)
  rw [← integral_finsetSum _ (fun j _ => hi₁ j), Finset.sum_neg_distrib,
    ← integral_finsetSum _ (fun j _ => hi₂ j)] at hsum
  convert hsum using 1
  · congr 1
    funext x
    simp [componentSource, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · congr 2
    funext x
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [sum_fullCurlGradient_diagonal_eq_zero u hu x]
    simp [Finset.mul_sum, mul_comm, mul_assoc]

theorem integral_component_eq_zero (u : FourierVelocity)
    (hu : Summable (fourierMoment 3 u)) (i : Fin 3) :
    (∫ x : T3, componentSource u i x) = 0 := by
  simpa using integral_test_component_eq u hu i 0 (fun _ => 1) (fun _ _ => 0)
    continuous_const (fun _ => continuous_const) (fun _ _ h => hasDerivAt_const h 1)

end MettapediaNS.PeriodicStretchingCancellation
