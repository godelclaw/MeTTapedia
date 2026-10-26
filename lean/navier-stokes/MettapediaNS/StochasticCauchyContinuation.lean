import MettapediaNS.WholeSpaceNSBlowup
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expected stochastic deformation and actual Navier–Stokes continuation

The conditional input is the Cauchy expectation identity, with its full
joint sampling retained. At a point `x`, `J` denotes the forward deformation
evaluated at the inverse stochastic label, not the deformation at `x`.
Its expected operator norm is bounded by one time envelope, uniformly in
`x`. Thus the required order is `sup_x E ‖J(A(x))‖`; the stronger
`E sup_label ‖J‖` also qualifies. No exchange of supremum and expectation
is used, and no polynomial growth restriction is imposed on the envelope.

The norm inequality is proved for an arbitrary probability space. The
whole-space consumer concerns the actual smooth unforced `NSEvolution`
and gives existence through a prescribed horizon from one common
integrable envelope for all shorter prefixes. The Cauchy identity and
measurability are explicit hypotheses: this module does not construct
Brownian trajectories or prove that an arbitrary stochastic control
reconstructs a fluid. The arbitrary-data deformation estimate remains open.

Reference: P. Constantin and G. Iyer, *A stochastic Lagrangian
representation of the 3-dimensional incompressible Navier–Stokes
equations*, CPAM 61 (2008), Proposition 2.7, arXiv:math/0511067.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.StochasticCauchyContinuation

open MeasureTheory Set EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanCutoffCurl
  EulerOrdinarySobolev EulerContinuousTimeIntegral EulerVolterraConvolution
  WholeSpaceViscousFlow

/-- A genuine joint Cauchy expectation with an expected deformation bound.
The labels and the deformation use the same sample. The measure is a
probability law, and integrability is not inferred from a totalized integral. -/
def ExpectedCauchyBound {Ω X E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω)
    (ω₀ : X → E) (ω : E) (g : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ (J : Ω → E →L[ℝ] E) (A : Ω → X),
      AEStronglyMeasurable (fun z ↦ J z (ω₀ (A z))) μ ∧
      Integrable (fun z ↦ ‖J z‖) μ ∧
      ω = ∫ z, J z (ω₀ (A z)) ∂μ ∧ (∫ z, ‖J z‖ ∂μ) ≤ g

/-- Supremum of expected deformation at the observation points. For a flow,
the supplied operator field is already evaluated at the inverse label. -/
def expectedDeformationSup {Ω X E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω)
    (J : Ω → X → E →L[ℝ] E) : ℝ :=
  ⨆ x, ∫ z, ‖J z x‖ ∂μ

/-- An integrable samplewise envelope also bounds the supremum of the
expectations. Taking a samplewise spatial maximum is therefore a stronger
sufficient input, without exchanging it with expectation. -/
theorem expectedDeformationSup_le_integral_envelope {Ω X E : Type*}
    [MeasurableSpace Ω] [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} (J : Ω → X → E →L[ℝ] E) (G : Ω → ℝ)
    (hJ : ∀ x, Integrable (fun z ↦ ‖J z x‖) μ) (hG : Integrable G μ)
    (hbound : ∀ z x, ‖J z x‖ ≤ G z) :
    expectedDeformationSup μ J ≤ ∫ z, G z ∂μ :=
  ciSup_le fun x ↦ integral_mono (hJ x) hG (fun z ↦ hbound z x)

/-- The precise `sup_x E ‖J(A(x))‖` hypothesis instantiates the common
envelope. Boundedness is explicit, so a totalized real supremum cannot
hide an unbounded family. Both fields retain one joint probability law. -/
theorem expectedCauchyBound_of_joint_formula {Ω X E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} (hμ : IsProbabilityMeasure μ) (ω₀ ω : X → E)
    (J : Ω → X → E →L[ℝ] E) (A : Ω → X → X)
    (hm : ∀ x, AEStronglyMeasurable (fun z ↦ J z x (ω₀ (A z x))) μ)
    (hJ : ∀ x, Integrable (fun z ↦ ‖J z x‖) μ)
    (heq : ∀ x, ω x = ∫ z, J z x (ω₀ (A z x)) ∂μ)
    (hb : BddAbove (Set.range (fun x ↦ ∫ z, ‖J z x‖ ∂μ))) (x : X) :
    ExpectedCauchyBound μ ω₀ (ω x) (expectedDeformationSup μ J) :=
  ⟨hμ, (fun z ↦ J z x), (fun z ↦ A z x), hm x, hJ x, heq x, le_ciSup hb x⟩

/-- Bounded original vorticity and the actual joint expectation control the
vorticity at one point by the expected operator norm, before taking a supremum. -/
theorem norm_le_of_expectedCauchyBound {Ω X E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ω₀ : X → E} {ω : E} {g M : ℝ}
    (h : ExpectedCauchyBound μ ω₀ ω g) (hM : 0 ≤ M)
    (h₀ : ∀ a, ‖ω₀ a‖ ≤ M) : ‖ω‖ ≤ M * g := by
  obtain ⟨_, J, A, hm, hJ, heq, hg⟩ := h
  have hpoint (z : Ω) : ‖J z (ω₀ (A z))‖ ≤ ‖J z‖ * M :=
    ((J z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h₀ _) (norm_nonneg _))
  have hf : Integrable (fun z ↦ J z (ω₀ (A z))) μ :=
    (hJ.mul_const M).mono' hm (Filter.Eventually.of_forall hpoint)
  rw [heq]
  calc
    ‖∫ z, J z (ω₀ (A z)) ∂μ‖ ≤ ∫ z, ‖J z (ω₀ (A z))‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖J z‖ * M ∂μ := integral_mono hf.norm (hJ.mul_const M) hpoint
    _ = (∫ z, ‖J z‖ ∂μ) * M := integral_mul_const _ _
    _ ≤ g * M := mul_le_mul_of_nonneg_right hg hM
    _ = M * g := mul_comm _ _

/-- A uniform prefix BKM bound suffices at one prescribed horizon. The
constant is common to every prefix, including ones approaching a finite
maximal lifespan; finiteness separately on each prefix would not suffice. -/
theorem hasNSEvolution_of_vorticityIntegral_bound_on_horizon {ν H : ℝ}
    (hν : 0 ≤ ν) (hH : 0 < H) (A : SmoothL2Field Space)
    (hA : A.toLp ∈ solenoidalSpace) (G : ℝ)
    (hbound : ∀ S (hS : 0 < S), S ≤ H → ∀ U : NSEvolution ν S hS.le,
      U.velocity ⟨0, le_rfl, hS.le⟩ = A → ∀ t, U.vorticityIntegral t ≤ G) :
    HasNSEvolution ν A H := by
  rcases WholeSpaceViscousFlow.global_or_lifespan hν A hA with h | hne
  · exact h H hH
  · refine hne.elim fun L ↦ ?_
    by_cases hHL : H < L.duration
    · exact L.shorter H hH hHL
    · obtain ⟨S, hS, hSL, t, ht⟩ := L.vorticityIntegral_unbounded hν G
      exact False.elim ((not_le_of_gt ht)
        (hbound S hS (hSL.le.trans (le_of_not_gt hHL))
          (L.evolution S hS hSL) (L.evolution_initial S hS hSL) t))

/-- The actual spatial vorticity supremum, not a fixed-point time integral,
is bounded by the supplied expectation envelope. -/
theorem vorticityNormPath_le_of_expectedCauchyBound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {ν S : ℝ} {hS : 0 ≤ S}
    (U : NSEvolution ν S hS) (A : SmoothL2Field Space) (g : ℝ → ℝ)
    (hrep : ∀ t x, ExpectedCauchyBound μ (vectorCurl A.field)
      (vectorCurl (U.velocity t).field x) (g t)) (t : Icc (0 : ℝ) S) :
    U.vorticityNormPath t ≤ vorticityNorm A * g t := by
  apply (vorticityNorm_le_iff (U.velocity t) _).mpr
  intro x
  exact norm_le_of_expectedCauchyBound (hrep t x) (vorticityNorm_nonneg A)
    ((vorticityNorm_le_iff A _).mp le_rfl)

/-- Quantitative BKM payment from one nonnegative integrable envelope on the
prescribed horizon. No bound on an unknown future spatial derivative is added. -/
theorem vorticityIntegral_le_of_expectedCauchyBound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {ν S H : ℝ} {hS : 0 ≤ S}
    (U : NSEvolution ν S hS) (A : SmoothL2Field Space) (g : ℝ → ℝ)
    (hSH : S ≤ H) (hg₀ : ∀ r, 0 ≤ g r)
    (hg : IntervalIntegrable g volume 0 H)
    (hrep : ∀ t x, ExpectedCauchyBound μ (vectorCurl A.field)
      (vectorCurl (U.velocity t).field x) (g t)) (t : Icc (0 : ℝ) S) :
    U.vorticityIntegral t ≤ vorticityNorm A * ∫ r in (0 : ℝ)..H, g r := by
  have htH : (t : ℝ) ≤ H := t.property.2.trans hSH
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) H := by
    rw [uIcc_of_le t.property.1, uIcc_of_le (hS.trans hSH)]
    exact Icc_subset_Icc le_rfl htH
  have hgt := hg.mono_set hsub
  change (∫ r in (0 : ℝ)..(t : ℝ),
    U.vorticityNormPath (projIcc 0 S hS r)) ≤ _
  calc
    (∫ r in (0 : ℝ)..(t : ℝ), U.vorticityNormPath (projIcc 0 S hS r))
        ≤ ∫ r in (0 : ℝ)..(t : ℝ), vorticityNorm A * g r := by
      apply intervalIntegral.integral_mono_on t.property.1
        ((extendPath_continuous S hS U.vorticityNormPath).intervalIntegrable 0 t)
        (hgt.const_mul _)
      intro r hr
      have hrS : r ∈ Icc (0 : ℝ) S := ⟨hr.1, hr.2.trans t.property.2⟩
      simpa only [extendPath, projIcc_of_mem hS hrS] using
        vorticityNormPath_le_of_expectedCauchyBound μ U A g hrep ⟨r, hrS⟩
    _ = vorticityNorm A * ∫ r in (0 : ℝ)..(t : ℝ), g r :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ vorticityNorm A * ∫ r in (0 : ℝ)..H, g r :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl t.property.1 htH
          (Filter.Eventually.of_forall hg₀) hg) (vorticityNorm_nonneg A)

/-- **Stochastic Cauchy formula plus BKM, on R3.** A single expected
deformation envelope for every available prefix yields an actual unforced
smooth evolution through `H`. The common original bound can grow exponentially. -/
theorem hasNSEvolution_of_expectedCauchyBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {ν H : ℝ} (hν : 0 ≤ ν) (hH : 0 < H)
    (A : SmoothL2Field Space) (hA : A.toLp ∈ solenoidalSpace)
    (g : ℝ → ℝ) (hg₀ : ∀ r, 0 ≤ g r) (hg : IntervalIntegrable g volume 0 H)
    (hrep : ∀ S (hS : 0 < S), S ≤ H → ∀ U : NSEvolution ν S hS.le,
      U.velocity ⟨0, le_rfl, hS.le⟩ = A → ∀ t x,
        ExpectedCauchyBound μ (vectorCurl A.field)
          (vectorCurl (U.velocity t).field x) (g t)) :
    HasNSEvolution ν A H := by
  apply hasNSEvolution_of_vorticityIntegral_bound_on_horizon hν hH A hA
    (vorticityNorm A * ∫ r in (0 : ℝ)..H, g r)
  intro S hS hSH U hU t
  exact vorticityIntegral_le_of_expectedCauchyBound μ U A g hSH hg₀ hg
    (hrep S hS hSH U hU) t

/-- Exponential deformation growth is admissible on every finite horizon.
There is no polynomial-in-data restriction hidden in the continuation gate. -/
theorem hasNSEvolution_of_exponentialCauchyBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {ν H : ℝ} (hν : 0 ≤ ν) (hH : 0 < H)
    (A : SmoothL2Field Space) (hA : A.toLp ∈ solenoidalSpace)
    (C β : ℝ) (hC : 0 ≤ C)
    (hrep : ∀ S (hS : 0 < S), S ≤ H → ∀ U : NSEvolution ν S hS.le,
      U.velocity ⟨0, le_rfl, hS.le⟩ = A → ∀ t x,
        ExpectedCauchyBound μ (vectorCurl A.field)
          (vectorCurl (U.velocity t).field x) (C * Real.exp (β * t))) :
    HasNSEvolution ν A H := by
  apply hasNSEvolution_of_expectedCauchyBound μ hν hH A hA
    (fun t ↦ C * Real.exp (β * t)) (fun t ↦ mul_nonneg hC (Real.exp_pos _).le)
  · exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 H
  · exact hrep

end Mettapedia.FluidDynamics.NavierStokes.StochasticCauchyContinuation
