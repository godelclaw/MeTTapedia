import MettapediaNS.PeriodicStretchingCancellation
import Mettapedia.FluidDynamics.NavierStokes.StochasticLagrangian.LocalWeightedDivCurl
import Mettapedia.FluidDynamics.NavierStokes.StochasticLagrangian.LocalAlignmentContinuity

/-!
# Original-energy payment of the actual periodic stretching source in L1

The source is the strain acting on the curl of the same full velocity.
Young's inequality and the integrated div--curl identity pay its L1 norm
from enstrophy. The actual unforced energy identity supplies the time
budget. This is an energy-level estimate, not the CLMS endpoint or a
bound on the BKM integrand.
-/

set_option autoImplicit false
noncomputable section

namespace MettapediaNS.PeriodicStretchingEnergy

open scoped RealInnerProductSpace
open MeasureTheory Mettapedia.FluidDynamics.NavierStokes
open PeriodicFourierTriad PancakeCurlOutputTail PancakeHigherDerivativeMoments
open PancakeBlockReality PancakeCoefficientLimitEquation PancakeInfiniteRealCurl
open PancakeInfiniteFourierDerivative PancakeIndexedFourierMoments PancakeInfiniteSpatialCurl
open PancakeDyadicDirectionEvolution PancakeTransverseEnergyFreezing
open PancakeGalerkinKineticEnergy PancakeLocalInfiniteVelocity PancakeInfiniteVelocityEnvelope
open LocalLowDiffusionBudget LocalSpatialVorticityJets LocalWeightedCurlCancellation
open LocalVorticitySeparation LocalAlignmentForcing LocalProjectionTransport
open FullLambVector HelicityAngularSource HelicityAngularBudget LocalKineticEnergy
open InfiniteConvectionEnergy

local notation "T3" => UnitAddTorus (Fin 3)
local notation "R3" => EuclideanSpace ℝ (Fin 3)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The actual full vector source, before taking absolute values. -/
def source (u : FourierVelocity) (x : T3) : R3 :=
  ∑ j : Fin 3, fullVorticity u x j • velocityJet u j x

theorem source_eq_strain (u : FourierVelocity)
    (hu : Summable (fourierMoment 1 u)) (x : T3) :
    source u x = fullStrainOperator u x (fullVorticity u x) := by
  rw [source, directional_velocityJet u hu, gradient_vorticity]

theorem continuous_source (u : FourierVelocity)
    (hu : Summable (fourierMoment 1 u)) : Continuous (source u) := by
  apply continuous_finsetSum
  intro j _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp
    (continuous_fullVorticity u hu)).smul (continuous_velocityJet u j)

theorem norm_sum_smul_le (w : R3) (V : Fin 3 → R3) :
    ‖∑ j : Fin 3, w j • V j‖ ≤ (‖w‖ ^ 2 + ∑ j : Fin 3, ‖V j‖ ^ 2) / 2 := by
  calc
    ‖∑ j : Fin 3, w j • V j‖ ≤ ∑ j : Fin 3, ‖w j • V j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ((w j) ^ 2 + ‖V j‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|w j| - ‖V j‖), sq_abs (w j)]
    _ = (‖w‖ ^ 2 + ∑ j : Fin 3, ‖V j‖ ^ 2) / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three]
      ring

theorem sum_velocityJet_norm_sq_eq (u : FourierVelocity)
    (hu : Summable (fourierMoment 1 u)) (x : T3) :
    (∑ j : Fin 3, ‖velocityJet u j x‖ ^ 2) = LocalWeightedDivCurl.gradientSquare u x := by
  have hm : Summable (indexedFirstMoment id u) := by
    simpa only [indexedFirstMoment_id] using hu
  simp only [velocityJet, LocalWeightedDivCurl.gradientSquare, realComponentGradient,
    componentGradient, coordinateDerivative_fullFourierField id u hm,
    EuclideanSpace.real_norm_sq_eq, complexRealPartEuclideanCLM_apply,
    complexRealPartEuclidean]
  exact Finset.sum_comm

theorem norm_source_le (u : FourierVelocity)
    (hu : Summable (fourierMoment 1 u)) (x : T3) :
    ‖source u x‖ ≤ (‖fullVorticity u x‖ ^ 2 + LocalWeightedDivCurl.gradientSquare u x) / 2 := by
  simpa only [source, sum_velocityJet_norm_sq_eq u hu x] using
    norm_sum_smul_le (fullVorticity u x) (fun j => velocityJet u j x)

theorem integral_norm_source_le_enstrophy (u : FourierVelocity)
    (hu : Summable (fourierMoment 3 u))
    (hd : ∀ q, modeDot q (u q) = 0)
    (hr : ∀ q, u (-q) = coefficientConjugate (u q)) :
    (∫ x : T3, ‖source u x‖) ≤ ∫ x : T3, ‖fullVorticity u x‖ ^ 2 := by
  have hu1 := summable_fourierMoment_of_le u (by omega : 1 ≤ 3) hu
  have hiw : Integrable (fun x : T3 => ‖fullVorticity u x‖ ^ 2) :=
    ((continuous_fullVorticity u hu1).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiG : Integrable (LocalWeightedDivCurl.gradientSquare u) :=
    (LocalWeightedDivCurl.continuous_gradientSquare u hu1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    (∫ x : T3, ‖source u x‖) ≤
        ∫ x : T3, (‖fullVorticity u x‖ ^ 2 + LocalWeightedDivCurl.gradientSquare u x) / 2 :=
      integral_mono ((continuous_source u hu1).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ((hiw.fun_add hiG).div_const 2)
        (norm_source_le u hu1)
    _ = ∫ x : T3, ‖fullVorticity u x‖ ^ 2 := by
      rw [integral_div, integral_add hiw hiG,
        LocalWeightedDivCurl.integral_gradientSquare_eq u hu hd hr]
      ring

variable {nu T B : ℝ} {u₀ : FourierVelocity}

theorem continuous_source_spaceTime (s : LocalInfiniteVelocitySolution nu u₀ T B)
    (g : Wavevector → ℝ) (hSum : Summable g)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q, fourierMoment 3 (s.coefficients t) q ≤ g q) :
    Continuous (fun z : Set.Icc (0 : ℝ) T × T3 => source (s.coefficients z.1) z.2) := by
  have hu2 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (q : Wavevector) :
      fourierMoment 2 (s.coefficients t) q ≤ g q :=
    (fourierMoment_mono _ (by omega : 2 ≤ 3) q).trans (hu t ht q)
  have hS := LocalAlignmentContinuity.continuous_fullStrainOperator_parametric
    (fun t : Set.Icc (0 : ℝ) T => s.coefficients t)
    (fun q i => (s.continuous q i).comp continuous_subtype_val) g hSum
    (fun t q => hu2 t t.2 q)
  have hw := continuous_fullVorticity_spaceTime s g hSum hu2
  convert! hS.clm_apply hw using 1
  funext z
  exact source_eq_strain _
    (summable_fourierMoment_of_le _ (by omega : 1 ≤ 3)
      (hSum.of_nonneg_of_le (fourierMoment_nonneg _ _) (hu z.1 z.1.2))) z.2

theorem continuousOn_integral_norm_source (s : LocalInfiniteVelocitySolution nu u₀ T B)
    (g : Wavevector → ℝ) (hSum : Summable g)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q, fourierMoment 3 (s.coefficients t) q ≤ g q) :
    ContinuousOn (fun t => ∫ x : T3, ‖source (s.coefficients t) x‖)
      (Set.Icc (0 : ℝ) T) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun t : Set.Icc (0 : ℝ) T => ∫ x : T3, ‖source (s.coefficients t) x‖)
  have hi := continuous_parametric_integral_of_continuous (μ := (volume : Measure T3))
    (f := fun t : Set.Icc (0 : ℝ) T => fun x => ‖source (s.coefficients t) x‖)
    (continuous_source_spaceTime s g hSum hu).norm isCompact_univ
  simpa only [Measure.restrict_univ] using hi

/-- The regular-prefix envelope justifies the integral; the payment uses
only original energy and viscosity, with no dependence on that envelope. -/
theorem energy_add_spacetime_norm_source_le_initial (s : LocalInfiniteVelocitySolution nu u₀ T B)
    (hnu : 0 < nu) (g : Wavevector → ℝ) (hg : ∀ q, 0 ≤ g q) (hSum : Summable g)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q, fourierMoment 3 (s.coefficients t) q ≤ g q)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IntervalIntegrable (fun τ => ∫ x : T3, ‖source (s.coefficients τ) x‖) volume 0 t ∧
      kineticEnergy (s.coefficients t) +
        2 * nu * (∫ τ in (0 : ℝ)..t, ∫ x : T3, ‖source (s.coefficients τ) x‖) ≤
        kineticEnergy u₀ := by
  have hu2 (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) T) (q : Wavevector) :
      fourierMoment 2 (s.coefficients τ) q ≤ g q :=
    (fourierMoment_mono _ (by omega : 2 ≤ 3) q).trans (hu τ hτ q)
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    fun _ hτ => ⟨hτ.1, hτ.2.trans ht.2⟩
  have hiN : IntervalIntegrable
      (fun τ => ∫ x : T3, ‖source (s.coefficients τ) x‖) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
    ((continuousOn_integral_norm_source s g hSum hu).mono hsub)
  have hiZ : IntervalIntegrable
      (fun τ => kineticEnergy (fourierCurl (s.coefficients τ))) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
    ((continuousOn_enstrophy s g hg hSum hu2).mono hsub)
  refine ⟨hiN, ?_⟩
  have hle : (∫ τ in (0 : ℝ)..t, ∫ x : T3, ‖source (s.coefficients τ) x‖) ≤
      ∫ τ in (0 : ℝ)..t, kineticEnergy (fourierCurl (s.coefficients τ)) := by
    apply intervalIntegral.integral_mono_on ht.1 hiN hiZ
    intro τ hτ
    have hm := hSum.of_nonneg_of_le (fourierMoment_nonneg _ _) (hu τ (hsub hτ))
    exact (integral_norm_source_le_enstrophy _ hm (s.transverse τ) (s.reality τ)).trans
      (integral_norm_fullVorticity_sq_le _
        (summable_fourierMoment_of_le _ (by omega : 1 ≤ 3) hm))
  have hpaid := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * nu)
  have hE := energy_identity s g hg hSum hu2 t ht
  linarith

theorem spacetime_norm_source_le_initial (s : LocalInfiniteVelocitySolution nu u₀ T B)
    (hnu : 0 < nu) (g : Wavevector → ℝ) (hg : ∀ q, 0 ≤ g q) (hSum : Summable g)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q, fourierMoment 3 (s.coefficients t) q ≤ g q)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IntervalIntegrable (fun τ => ∫ x : T3, ‖source (s.coefficients τ) x‖) volume 0 t ∧
      2 * nu * (∫ τ in (0 : ℝ)..t, ∫ x : T3, ‖source (s.coefficients τ) x‖) ≤
        kineticEnergy u₀ := by
  obtain ⟨hi, hpaid⟩ := energy_add_spacetime_norm_source_le_initial s hnu g hg hSum hu t ht
  exact ⟨hi, by linarith [kineticEnergy_nonneg (s.coefficients t)]⟩

end MettapediaNS.PeriodicStretchingEnergy
