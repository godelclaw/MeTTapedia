import MettapediaNS.NoncompactQuadraticSingularIntegral
import MettapediaNS.WholeSpaceStrainRecovery

/-!
# Newtonian and Riesz normalizations for the strain kernels

The potential, its Poisson equation and the compact-source kernel are
the Alpöge--Buckmaster construction. The Riesz tests and harmonic
uniqueness are OpenAI's whole-space construction. Their normalizations
are identified before passing to a smooth noncompact L2 source.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.NewtonianRieszRecovery

open MeasureTheory Set Filter EulerSmoothLimit EulerBlowup Ring3D
open NavierStokesR3 Comparison PressureFunctionals PressureTestBounds
  HarmonicTestFunctionals ConservativeDifference PressureRecovery
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (spatial_partial_contDiff)
open WholeSpaceBiotSavart WholeSpaceStrainRecovery
open scoped ContDiff Topology ENNReal

open Mettapedia.Analysis.QuadraticSingularIntegral
  (coordinateProduct coordinateSquareDifference exists_angularPart_coordinateProduct
    exists_angularPart_coordinateSquareDifference)

abbrev kernelScale : ℂ := ((3 / (4 * Real.pi) : ℝ) : ℂ)

abbrev hessian (f : Space → ℝ) (i j : Fin 3) : Space → ℝ :=
  pd3 i (pd3 j (newton3 f))

theorem contDiff_hessian {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) : ContDiff ℝ ∞ (hessian f i j) :=
  Lit3.newton3_poisson_aux_pdSmooth _
    (Lit3.newton3_poisson_aux_pdSmooth _ (Lit3.newton3_smooth f hf hc).1 j) i

theorem memLp_hessian_diagonal_sub {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) :
    MemLp (fun x ↦ hessian f i i x - hessian f j j x) 2 volume := by
  obtain ⟨C, _, hb⟩ := exists_eLpNorm_newtonianHessian_sub_le i j 2 (by norm_num)
  have h := hb f hf hc
  norm_num only [ENNReal.ofReal_ofNat] at h
  exact ⟨((contDiff_hessian hf hc i i).sub (contDiff_hessian hf hc j j)).continuous.aestronglyMeasurable,
    h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hf.continuous.memLp_of_hasCompactSupport hc).eLpNorm_lt_top)⟩

/-- The trace is the source, so the trace-free kernel bounds also give
the complete diagonal Hessian in L2, including its local term. -/
theorem memLp_hessian_diagonal {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i : Fin 3) : MemLp (hessian f i i) 2 volume := by
  have hd (j : Fin 3) : MemLp (fun x ↦ hessian f i i x - hessian f j j x) 2 volume :=
    memLp_hessian_diagonal_sub hf hc i j
  have hsum := (hf.continuous.memLp_of_hasCompactSupport (p := 2) hc).add
    (((hd 0).add (hd 1)).add (hd 2))
  refine MemLp.ae_eq ?_ (hsum.const_mul (3 : ℝ)⁻¹)
  exact Filter.Eventually.of_forall fun x ↦ by
    have hP := Lit3.newton3_poisson f hf hc x
    rw [Lit3.newton3_poisson_aux_lap _ (Lit3.newton3_smooth f hf hc).1,
      Fin.sum_univ_three] at hP
    change (3 : ℝ)⁻¹ * (f x + ((hessian f i i x - hessian f 0 0 x) +
      (hessian f i i x - hessian f 1 1 x) + (hessian f i i x - hessian f 2 2 x))) =
        hessian f i i x
    dsimp only [hessian] at *
    linarith

theorem memLp_hessian {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) : MemLp (hessian f i j) 2 volume := by
  by_cases hij : i = j
  · subst j
    exact memLp_hessian_diagonal hf hc i
  · obtain ⟨C, _, hb⟩ := exists_eLpNorm_newtonianHessian_le i j hij 2 (by norm_num)
    have h := hb f hf hc
    norm_num only [ENNReal.ofReal_ofNat] at h
    exact ⟨(contDiff_hessian hf hc i j).continuous.aestronglyMeasurable,
      h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hf.continuous.memLp_of_hasCompactSupport hc).eLpNorm_lt_top)⟩

/-- The weak Poisson identity for the actual Hessian. Compact support
belongs to the source and test at this stage; no kernel identity is assumed. -/
theorem integral_hessian_mul_laplacian {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) {ψ : Space → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, hessian f i j x * scalarLaplacian ψ x) =
      ∫ x, f x * spatialPartial i (spatialPartial j ψ) x := by
  have hN := (Lit3.newton3_smooth f hf hc).1
  have hψ' := spatial_partial_contDiff (spatial_partial_contDiff hψ i) j
  have hcψ' := CompactEnergy.compact_partial (CompactEnergy.compact_partial hcψ i) j
  calc
    (∫ x, hessian f i j x * scalarLaplacian ψ x) =
        ∫ x, newton3 f x * spatialPartial j (spatialPartial i (scalarLaplacian ψ)) x :=
      (integral_mul_partial_partial_eq (scalarLaplacian_contDiff hψ)
        (compact_scalarLaplacian hcψ) hN j i).symm
    _ = ∫ x, newton3 f x * scalarLaplacian (spatialPartial j (spatialPartial i ψ)) x := by
      have hi : spatialPartial i (scalarLaplacian ψ) =
          scalarLaplacian (spatialPartial i ψ) := funext (partial_scalarLaplacian hψ i)
      have hj : spatialPartial j (scalarLaplacian (spatialPartial i ψ)) =
          scalarLaplacian (spatialPartial j (spatialPartial i ψ)) :=
        funext (partial_scalarLaplacian (spatial_partial_contDiff hψ i) j)
      have he := (congrArg (spatialPartial j) hi).trans hj
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦
        congrArg (fun r : ℝ ↦ newton3 f x * r) (congrFun he x)
    _ = ∫ x, scalarLaplacian (newton3 f) x * spatialPartial j (spatialPartial i ψ) x :=
      integral_mul_scalarLaplacian_eq hN hψ' hcψ'
    _ = ∫ x, f x * spatialPartial j (spatialPartial i ψ) x := by
      have hP : scalarLaplacian (newton3 f) = f := by
        rw [← laplacian_eq_scalarLaplacian hN]
        exact funext (Lit3.newton3_poisson f hf hc)
      rw [hP]
    _ = _ := by simp_rw [partial_comm hψ j i]

def hessianDifference (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) : ComplexTest →ₗ[ℂ] ℂ :=
  l2PairLinear (hessian f i j) (memLp_hessian hf hc i j) +
    l2RieszPairLinear f (hf.continuous.memLp_of_hasCompactSupport hc) i j

@[simp] theorem hessianDifference_apply (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) (ψ : ComplexTest) :
    hessianDifference f hf hc i j ψ =
      (∫ x : Space, (hessian f i j x : ℂ) * ψ x) + pressurePair i j f ψ := rfl

theorem hessianDifference_bound (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : ComplexTest,
      ‖hessianDifference f hf hc i j ψ‖ ≤ C * Real.sqrt (fourierHNormSq 3 ψ) := by
  let C := Real.sqrt (l2Sq (hessian f i j)) + Real.sqrt (l2Sq f)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ψ
  have hH := norm_l2_pair_le (memLp_hessian hf hc i j) ψ
  have hR := norm_l2_riesz_pair_le (hf.continuous.memLp_of_hasCompactSupport hc) i j ψ
  calc
    ‖hessianDifference f hf hc i j ψ‖ ≤
        ‖∫ x : Space, (hessian f i j x : ℂ) * ψ x‖ + ‖pressurePair i j f ψ‖ :=
      norm_add_le _ _
    _ ≤ Real.sqrt (l2Sq (hessian f i j)) * Real.sqrt (l2Sq (ψ : Space → ℂ)) +
        Real.sqrt (l2Sq f) * Real.sqrt (l2Sq (ψ : Space → ℂ)) := add_le_add hH hR
    _ = C * Real.sqrt (l2Sq (ψ : Space → ℂ)) := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_l2Sq_test_le ψ) (by dsimp [C]; positivity)

set_option backward.isDefEq.respectTransparency.types false in
theorem hessianDifference_laplacian_realTest (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) (ψ : Space → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    hessianDifference f hf hc i j (laplacianCLM (realTest ψ hψ hcψ)) = 0 := by
  rw [hessianDifference_apply, RieszTestOperators.pressurePair_laplacianCLM]
  simp only [laplacianCLM_realTest, partialCLM_realTest, realTest_apply,
    ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [integral_hessian_mul_laplacian hf hc i j hψ hcψ]
  ring

theorem hessianDifference_eq_zero (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) : hessianDifference f hf hc i j = 0 := by
  obtain ⟨C, hC, hb⟩ := hessianDifference_bound f hf hc i j
  apply HarmonicTestFunctionals.eq_zero_of_compact_harmonic (hessianDifference f hf hc i j) hC hb
  apply compact_harmonic_of_real
  intro ψ hψ hcψ
  exact hessianDifference_laplacian_realTest f hf hc i j ψ hψ hcψ

/-- The potential's Hessian and the Fourier Riesz operator have opposite
sign, including the full diagonal entries. -/
theorem integral_hessian_mul_eq_riesz (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) (ψ : ComplexTest) :
    (∫ x : Space, (hessian f i j x : ℂ) * ψ x) = -pressurePair i j f ψ := by
  have h := congrArg (fun F : ComplexTest →ₗ[ℂ] ℂ ↦ F ψ)
    (hessianDifference_eq_zero f hf hc i j)
  simp only [hessianDifference_apply, LinearMap.zero_apply] at h
  linear_combination h

theorem integral_pv_coordinateProduct_compact {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i j : Fin 3) (hij : i ≠ j) (ψ : ComplexTest) :
    kernelScale * (∫ x : Space, NS.Lit.CZ.pvOp (coordinateProduct i j)
      (fun y ↦ (f y : ℂ)) x * ψ x) = pressurePair i j f ψ := by
  have h := integral_hessian_mul_eq_riesz f hf hc i j ψ
  have hpoint (x : Space) : (hessian f i j x : ℂ) =
      -kernelScale * NS.Lit.CZ.pvOp (coordinateProduct i j) (fun y ↦ (f y : ℂ)) x := by
    simpa only [hessian, kernelScale, Complex.ofReal_neg] using
      newtonianHessian_eq_principalValue hf hc i j hij x
  simp_rw [hpoint, mul_assoc] at h
  rw [integral_const_mul] at h
  linear_combination -h

theorem integral_pv_coordinateSquareDifference_compact {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i j : Fin 3) (ψ : ComplexTest) :
    kernelScale * (∫ x : Space, NS.Lit.CZ.pvOp (coordinateSquareDifference i j)
      (fun y ↦ (f y : ℂ)) x * ψ x) =
        pressurePair i i f ψ - pressurePair j j f ψ := by
  have hi := integral_hessian_mul_eq_riesz f hf hc i i ψ
  have hj := integral_hessian_mul_eq_riesz f hf hc j j ψ
  have h : (∫ x : Space, ((hessian f i i x - hessian f j j x : ℝ) : ℂ) * ψ x) =
      -(pressurePair i i f ψ - pressurePair j j f ψ) := by
    simp_rw [Complex.ofReal_sub, sub_mul]
    rw [integral_sub (integrable_l2_pair (memLp_hessian hf hc i i) ψ)
      (integrable_l2_pair (memLp_hessian hf hc j j) ψ), hi, hj]
    ring
  have hpoint (x : Space) : ((hessian f i i x - hessian f j j x : ℝ) : ℂ) =
      -kernelScale * NS.Lit.CZ.pvOp (coordinateSquareDifference i j)
        (fun y ↦ (f y : ℂ)) x := by
    simpa only [hessian, kernelScale, Complex.ofReal_neg, Complex.ofReal_sub] using
      newtonianHessian_sub_eq_principalValue hf hc i j x
  simp_rw [hpoint, mul_assoc] at h
  rw [integral_const_mul] at h
  linear_combination -h

abbrev realCutoffSource (n : ℕ) (f : Space → ℝ) : Space → ℝ :=
  fun x ↦ Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.sourceCutoff n x * f x

theorem realCutoffSource_complex (n : ℕ) (f : Space → ℝ) :
    (fun x ↦ (realCutoffSource n f x : ℂ)) =
      Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.cutoffSource n
        (fun x ↦ (f x : ℂ)) := by
  ext x
  simp only [realCutoffSource,
    Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.cutoffSource,
    Complex.ofReal_mul, Complex.real_smul]

/-- The physical normalization survives removal of the spatial source
cutoff. The entire exterior is retained, with only a source L2 hypothesis. -/
theorem integral_pv_coordinateProduct {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 volume)
    (i j : Fin 3) (hij : i ≠ j) (ψ : ComplexTest) :
    kernelScale * (∫ x : Space, NS.Lit.CZ.pvOp (coordinateProduct i j)
      (fun y ↦ (f y : ℂ)) x * ψ x) = pressurePair i j f ψ := by
  obtain ⟨L, hL, hΩ⟩ := exists_angularPart_coordinateProduct i j hij
  have hφ : ContDiff ℝ ∞ (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hφ₂ : MemLp (fun x ↦ (f x : ℂ)) 2 volume := hf₂.ofReal
  have hleft := (Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.tendsto_pvOp_cutoff_pair
    hΩ hL hφ hφ₂ (ψ.memLp 2)).const_mul kernelScale
  have hright := Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.tendsto_cutoffSource_pair
    hφ₂ (RieszTestOperators.memLp_rieszTest i j ψ)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    have hcut := integral_pv_coordinateProduct_compact
      ((Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.sourceCutoff n).contDiff.mul hf)
      (Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.sourceCutoff n).hasCompactSupport.mul_right
      i j hij ψ
    rw [realCutoffSource_complex] at hcut
    simpa only [pressurePair, realCutoffSource,
      Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.cutoffSource,
      Complex.ofReal_mul, Complex.real_smul] using hcut.symm

theorem integral_pv_coordinateSquareDifference {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 volume)
    (i j : Fin 3) (ψ : ComplexTest) :
    kernelScale * (∫ x : Space, NS.Lit.CZ.pvOp (coordinateSquareDifference i j)
      (fun y ↦ (f y : ℂ)) x * ψ x) =
        pressurePair i i f ψ - pressurePair j j f ψ := by
  obtain ⟨L, hL, hΩ⟩ := exists_angularPart_coordinateSquareDifference i j
  have hφ : ContDiff ℝ ∞ (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hφ₂ : MemLp (fun x ↦ (f x : ℂ)) 2 volume := hf₂.ofReal
  have hleft := (Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.tendsto_pvOp_cutoff_pair
    hΩ hL hφ hφ₂ (ψ.memLp 2)).const_mul kernelScale
  have hright :=
    (Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.tendsto_cutoffSource_pair
      hφ₂ (RieszTestOperators.memLp_rieszTest i i ψ)).sub
    (Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.tendsto_cutoffSource_pair
      hφ₂ (RieszTestOperators.memLp_rieszTest j j ψ))
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    have hcut := integral_pv_coordinateSquareDifference_compact
      ((Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.sourceCutoff n).contDiff.mul hf)
      (Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.sourceCutoff n).hasCompactSupport.mul_right
      i j ψ
    rw [realCutoffSource_complex] at hcut
    simpa only [pressurePair, realCutoffSource,
      Mettapedia.Analysis.NoncompactQuadraticSingularIntegral.cutoffSource,
      Complex.ofReal_mul, Complex.real_smul] using hcut.symm

end Mettapedia.FluidDynamics.NavierStokes.NewtonianRieszRecovery
