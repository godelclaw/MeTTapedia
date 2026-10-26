import MettapediaNS.NewtonianRieszRecovery
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Principal-value strain of an actual noncompact fluid

The coefficients here are components of the actual curl. Their smooth
L2 jets suffice for the near/far kernel representation, with no compact
support assumption on evolved vorticity. Harmonic uniqueness identifies
the weak formulas, and uniqueness of locally integrable distributions
gives the almost-everywhere physical strain entries.

This static reconstruction does not establish persistence of vorticity
direction coherence or an original-data bound on stretching histories.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.WholeSpaceNoncompactStrain

open MeasureTheory Set EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev EulerMeanVectorIdentities
open NavierStokesR3 Comparison PressureRecovery
open WholeSpaceBiotSavart WholeSpaceStrainRecovery NewtonianRieszRecovery
open Mettapedia.Analysis.QuadraticSingularIntegral
  (coordinateProduct coordinateSquareDifference exists_angularPart_coordinateProduct
    exists_angularPart_coordinateSquareDifference)
open scoped ContDiff ENNReal

abbrev curlComponent (A : SmoothL2Field Space) (k : Fin 3) : Space → ℝ :=
  (componentField (vorticityField A) k).field

abbrev productPV (A : SmoothL2Field Space) (i j k : Fin 3) : Space → ℂ :=
  NS.Lit.CZ.pvOp (coordinateProduct i j) (fun x ↦ (curlComponent A k x : ℂ))

abbrev squareDifferencePV (A : SmoothL2Field Space) (i j k : Fin 3) : Space → ℂ :=
  NS.Lit.CZ.pvOp (coordinateSquareDifference i j) (fun x ↦ (curlComponent A k x : ℂ))

theorem memLp_productPV (A : SmoothL2Field Space) (i j k : Fin 3) (hij : i ≠ j) :
    MemLp (productPV A i j k) 2 volume := by
  obtain ⟨L, hL, hΩ⟩ := exists_angularPart_coordinateProduct i j hij
  have hf := (componentField (vorticityField A) k).smooth
  have hf₂ := (componentField (vorticityField A) k).memLp
  have hφ : ContDiff ℝ ∞ (fun x ↦ (curlComponent A k x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hf
  have hφ₂ : MemLp (fun x ↦ (curlComponent A k x : ℂ)) 2 volume := hf₂.ofReal
  simpa only [ENNReal.ofReal_ofNat] using
    Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.memLp_pvOp_of_memLp hΩ hL
      hφ hφ₂ 2 (by norm_num) (by simpa only [ENNReal.ofReal_ofNat] using hφ₂)

theorem memLp_squareDifferencePV (A : SmoothL2Field Space) (i j k : Fin 3) :
    MemLp (squareDifferencePV A i j k) 2 volume := by
  obtain ⟨L, hL, hΩ⟩ := exists_angularPart_coordinateSquareDifference i j
  have hf := (componentField (vorticityField A) k).smooth
  have hf₂ := (componentField (vorticityField A) k).memLp
  have hφ : ContDiff ℝ ∞ (fun x ↦ (curlComponent A k x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hf
  have hφ₂ : MemLp (fun x ↦ (curlComponent A k x : ℂ)) 2 volume := hf₂.ofReal
  simpa only [ENNReal.ofReal_ofNat] using
    Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.memLp_pvOp_of_memLp hΩ hL
      hφ hφ₂ 2 (by norm_num) (by simpa only [ENNReal.ofReal_ofNat] using hφ₂)

def diagonalKernel (A : SmoothL2Field Space) (i : Fin 3) : Space → ℂ :=
  fun x ↦ kernelScale * (productPV A i (i + 1) (i + 2) x - productPV A i (i + 2) (i + 1) x)

def cyclicKernel (A : SmoothL2Field Space) (i : Fin 3) : Space → ℂ :=
  fun x ↦ -(kernelScale / 2) *
    (squareDifferencePV A i (i + 1) (i + 2) x + productPV A (i + 1) (i + 2) (i + 1) x -
      productPV A i (i + 2) i x)

theorem memLp_diagonalKernel (A : SmoothL2Field Space) (i : Fin 3) :
    MemLp (diagonalKernel A i) 2 volume :=
  ((memLp_productPV A i (i + 1) (i + 2) (by fin_cases i <;> decide)).sub
    (memLp_productPV A i (i + 2) (i + 1) (by fin_cases i <;> decide))).const_mul kernelScale

theorem memLp_cyclicKernel (A : SmoothL2Field Space) (i : Fin 3) :
    MemLp (cyclicKernel A i) 2 volume :=
  (((memLp_squareDifferencePV A i (i + 1) (i + 2)).add
    (memLp_productPV A (i + 1) (i + 2) (i + 1) (by fin_cases i <;> decide))).sub
    (memLp_productPV A i (i + 2) i (by fin_cases i <;> decide))).const_mul (-(kernelScale / 2))

theorem integral_diagonalKernel_mul (A : SmoothL2Field Space) (i : Fin 3) (ψ : ComplexTest) :
    (∫ x : Space, diagonalKernel A i x * ψ x) =
      pressurePair i (i + 1) (curlComponent A (i + 2)) ψ -
        pressurePair i (i + 2) (curlComponent A (i + 1)) ψ := by
  have h₁ := memLp_productPV A i (i + 1) (i + 2) (by fin_cases i <;> decide)
  have h₂ := memLp_productPV A i (i + 2) (i + 1) (by fin_cases i <;> decide)
  have hI₁ : Integrable (fun x : Space ↦ productPV A i (i + 1) (i + 2) x * ψ x) :=
    h₁.integrable_mul (ψ.memLp 2)
  have hI₂ : Integrable (fun x : Space ↦ productPV A i (i + 2) (i + 1) x * ψ x) :=
    h₂.integrable_mul (ψ.memLp 2)
  simp only [diagonalKernel, mul_assoc]
  rw [integral_const_mul]
  simp_rw [sub_mul]
  rw [integral_sub hI₁ hI₂, mul_sub]
  rw [integral_pv_coordinateProduct (componentField (vorticityField A) (i + 2)).smooth
    (componentField (vorticityField A) (i + 2)).memLp i (i + 1) (by fin_cases i <;> decide),
    integral_pv_coordinateProduct (componentField (vorticityField A) (i + 1)).smooth
      (componentField (vorticityField A) (i + 1)).memLp i (i + 2) (by fin_cases i <;> decide)]

theorem integral_cyclicKernel_mul (A : SmoothL2Field Space) (i : Fin 3) (ψ : ComplexTest) :
    (∫ x : Space, cyclicKernel A i x * ψ x) =
      ((pressurePair (i + 1) (i + 1) (curlComponent A (i + 2)) ψ -
          pressurePair i i (curlComponent A (i + 2)) ψ) -
        pressurePair (i + 1) (i + 2) (curlComponent A (i + 1)) ψ +
        pressurePair i (i + 2) (curlComponent A i) ψ) / 2 := by
  have h₀ := memLp_squareDifferencePV A i (i + 1) (i + 2)
  have h₁ := memLp_productPV A (i + 1) (i + 2) (i + 1) (by fin_cases i <;> decide)
  have h₂ := memLp_productPV A i (i + 2) i (by fin_cases i <;> decide)
  have hI₀ : Integrable (fun x : Space ↦ squareDifferencePV A i (i + 1) (i + 2) x * ψ x) :=
    h₀.integrable_mul (ψ.memLp 2)
  have hI₁ : Integrable (fun x : Space ↦ productPV A (i + 1) (i + 2) (i + 1) x * ψ x) :=
    h₁.integrable_mul (ψ.memLp 2)
  have hI₂ : Integrable (fun x : Space ↦ productPV A i (i + 2) i x * ψ x) :=
    h₂.integrable_mul (ψ.memLp 2)
  have hI₀₁ : Integrable (fun x : Space ↦ squareDifferencePV A i (i + 1) (i + 2) x * ψ x +
      productPV A (i + 1) (i + 2) (i + 1) x * ψ x) := hI₀.add hI₁
  simp only [cyclicKernel, mul_assoc]
  rw [integral_const_mul]
  simp_rw [sub_mul, add_mul]
  rw [integral_sub hI₀₁ hI₂, integral_add hI₀ hI₁]
  have h₀' := integral_pv_coordinateSquareDifference
    (componentField (vorticityField A) (i + 2)).smooth
    (componentField (vorticityField A) (i + 2)).memLp i (i + 1) ψ
  have h₁' := integral_pv_coordinateProduct (componentField (vorticityField A) (i + 1)).smooth
    (componentField (vorticityField A) (i + 1)).memLp (i + 1) (i + 2)
    (by fin_cases i <;> decide) ψ
  have h₂' := integral_pv_coordinateProduct (componentField (vorticityField A) i).smooth
    (componentField (vorticityField A) i).memLp i (i + 2) (by fin_cases i <;> decide) ψ
  linear_combination -(h₀' + h₁' - h₂') / 2

theorem ae_eq_of_schwartz_pair {f g : Space → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hpair : ∀ ψ : ComplexTest, (∫ x : Space, f x * ψ x) = ∫ x : Space, g x * ψ x) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro ψ hψ hcψ
  simpa only [realTest_apply, Complex.real_smul, mul_comm] using
    hpair (realTest ψ hψ hcψ)

theorem locallyIntegrable_strainEntry (A : SmoothL2Field Space) (i j : Fin 3) :
    LocallyIntegrable (fun x : Space ↦ (strainRateApply A.field x (axis j) i : ℂ)) volume := by
  have hS := continuous_strainOperator A.smooth
  have hc : Continuous (fun x : Space ↦ strainRateApply A.field x (axis j) i) := by
    simp_rw [← strainOperator_apply]
    fun_prop
  exact (Complex.continuous_ofReal.comp hc).locallyIntegrable

/-- The actual noncompact diagonal strain is the canonical principal value
of the actual curl, without a compact-vorticity hypothesis. -/
theorem strain_diagonal_eq_principalValue_ae (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i : Fin 3) :
    (fun x : Space ↦ (strainRateApply A.field x (axis i) i : ℂ)) =ᵐ[volume] diagonalKernel A i := by
  apply ae_eq_of_schwartz_pair (locallyIntegrable_strainEntry A i i)
    ((memLp_diagonalKernel A i).locallyIntegrable (by norm_num))
  intro ψ
  rw [integral_strain_diagonal_mul_eq_riesz A hdiv, integral_diagonalKernel_mul]

/-- Off-diagonal strain retains the difference of the diagonal kernels;
the local isotropic terms cancel before the spatial cutoff is removed. -/
theorem strain_cyclic_eq_principalValue_ae (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i : Fin 3) :
    (fun x : Space ↦ (strainRateApply A.field x (axis (i + 1)) i : ℂ)) =ᵐ[volume] cyclicKernel A i := by
  apply ae_eq_of_schwartz_pair (locallyIntegrable_strainEntry A i (i + 1))
    ((memLp_cyclicKernel A i).locallyIntegrable (by norm_num))
  intro ψ
  rw [integral_strain_cyclic_mul_eq_riesz A hdiv, integral_cyclicKernel_mul]

theorem strain_evolution_diagonal_eq_principalValue_ae {ν T : ℝ} {hT : 0 ≤ T}
    (U : WholeSpaceViscousFlow.NSEvolution ν T hT) (t : Icc (0 : ℝ) T) (i : Fin 3) :
    (fun x : Space ↦ (strainRateApply (U.velocity t).field x (axis i) i : ℂ)) =ᵐ[volume]
      diagonalKernel (U.velocity t) i :=
  strain_diagonal_eq_principalValue_ae (U.velocity t)
    (EulerMeanClassical.solenoidal_representative_divergence _ (U.solenoidal t) _
      (U.velocity t).smooth (U.velocity t).toLp_ae) i

theorem strain_evolution_cyclic_eq_principalValue_ae {ν T : ℝ} {hT : 0 ≤ T}
    (U : WholeSpaceViscousFlow.NSEvolution ν T hT) (t : Icc (0 : ℝ) T) (i : Fin 3) :
    (fun x : Space ↦ (strainRateApply (U.velocity t).field x (axis (i + 1)) i : ℂ)) =ᵐ[volume]
      cyclicKernel (U.velocity t) i :=
  strain_cyclic_eq_principalValue_ae (U.velocity t)
    (EulerMeanClassical.solenoidal_representative_divergence _ (U.solenoidal t) _
      (U.velocity t).smooth (U.velocity t).toLp_ae) i

end Mettapedia.FluidDynamics.NavierStokes.WholeSpaceNoncompactStrain
