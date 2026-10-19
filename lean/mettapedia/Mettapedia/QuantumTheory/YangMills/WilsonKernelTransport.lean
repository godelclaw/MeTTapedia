import Mettapedia.QuantumTheory.YangMills.WilsonProjectionComposition

/-!
# Exact transport under positive normalized blocking kernels

The fine field and the stochastic coarse field have the joint density
`W(x) K(y,x)`. Normalization in the coarse variable preserves the original
fine law. Conditional integration retains the generated density and every
conditional covariance, including fluctuations due to the stochastic block.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelTransport
open WilsonBlockElimination CompactTransferGap WilsonEliminationRoutes

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]

/-- The normalization is in the retained variable, for each original field. -/
structure Kernel (ν : Measure Y) where
  density : C(Y × X, ℝ)
  positive : ∀ p, 0 < density p
  normalized : ∀ x, (∫ y, density (y,x) ∂ν) = 1

variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def fineMark (F : C(X, ℝ)) : C(Y × X, ℝ) := ⟨fun p => F p.2, by fun_prop⟩

def fineMarkLinear : C(X, ℝ) →ₗ[ℝ] C(Y × X, ℝ) where
  toFun := fineMark
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def joint (K : Kernel (X := X) ν) (W : C(X, ℝ)) : C(Y × X, ℝ) :=
  fineMark W * K.density

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [IsProbabilityMeasure ν] in
theorem joint_pos (K : Kernel (X := X) ν) (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    ∀ p, 0 < joint ν K W p := fun p => mul_pos (hW p.2) (K.positive p)

def generated (K : Kernel (X := X) ν) (W : C(X, ℝ)) : C(Y, ℝ) := marginal μ (joint ν K W)

theorem generated_pos (K : Kernel (X := X) ν) (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    ∀ y, 0 < generated μ ν K W y := marginal_pos μ _ (joint_pos ν K W hW)

def projectLinear (K : Kernel (X := X) ν) (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) :=
  (WilsonBlockElimination.projectLinear μ (joint ν K W) (joint_pos ν K W hW)).comp fineMarkLinear

def remainder (K : Kernel (X := X) ν) (W : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    (F G : C(X, ℝ)) : C(Y, ℝ) :=
  projectLinear μ ν K W hW (F*G) - projectLinear μ ν K W hW F * projectLinear μ ν K W hW G

/-- Exact Fubini identity for the original fine marginal. -/
theorem integral_joint_mark (K : Kernel (X := X) ν) (W F : C(X, ℝ)) :
    (∫ p, joint ν K W p * fineMark F p ∂ν.prod μ) = ∫ x, W x * F x ∂μ := by
  rw [integral_prod_symm (fun p : Y × X => joint ν K W p * fineMark F p)
    (IntegralKernel.integrable_continuous_fun (ν.prod μ)
    ((joint ν K W).continuous.mul (fineMark F).continuous))]
  apply integral_congr_ae
  exact ae_of_all μ fun x => by
    change (∫ y, W x * K.density (y,x) * F x ∂ν) = _
    simp_rw [mul_right_comm (W x) _ (F x)]
    rw [integral_const_mul, K.normalized, mul_one]

theorem partition_joint (K : Kernel (X := X) ν) (W : C(X, ℝ)) :
    (∫ p, joint ν K W p ∂ν.prod μ) = ∫ x, W x ∂μ := by
  simpa only [fineMark, ContinuousMap.coe_mk, ContinuousMap.one_apply, mul_one] using
    integral_joint_mark μ ν K W 1

theorem partition_generated (K : Kernel (X := X) ν) (W : C(X, ℝ)) :
    (∫ y, generated μ ν K W y ∂ν) = ∫ x, W x ∂μ := by
  rw [generated, integral_marginal, partition_joint]

theorem expectation_joint (K : Kernel (X := X) ν) (W F : C(X, ℝ)) :
    expectation (ν.prod μ) (joint ν K W) (fineMark F) = expectation μ W F := by
  unfold expectation
  rw [integral_joint_mark, partition_joint]

theorem expectation_project (K : Kernel (X := X) ν) (W : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    (F : C(X, ℝ)) :
    expectation ν (generated μ ν K W) (projectLinear μ ν K W hW F) = expectation μ W F := by
  exact (WilsonBlockElimination.expectation_project ν μ (joint ν K W) (joint_pos ν K W hW)
    (fineMark F)).trans (expectation_joint μ ν K W F)

theorem covariance_joint (K : Kernel (X := X) ν) (W F G : C(X, ℝ)) :
    covariance (ν.prod μ) (joint ν K W) (fineMark F) (fineMark G) = covariance μ W F G := by
  change expectation (ν.prod μ) (joint ν K W) (fineMark (F*G)) -
    expectation (ν.prod μ) (joint ν K W) (fineMark F) *
      expectation (ν.prod μ) (joint ν K W) (fineMark G) = _
  simp only [expectation_joint, covariance]

/-- The stochastic block retains the whole discarded covariance. -/
theorem covariance_tower (K : Kernel (X := X) ν) (W : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    (F G : C(X, ℝ)) :
    covariance μ W F G =
      covariance ν (generated μ ν K W) (projectLinear μ ν K W hW F) (projectLinear μ ν K W hW G) +
        expectation ν (generated μ ν K W) (remainder μ ν K W hW F G) := by
  rw [← covariance_joint μ ν K W F G]
  exact covariance_decomposition ν μ (joint ν K W) (joint_pos ν K W hW) (fineMark F) (fineMark G)

theorem abs_project_le (K : Kernel (X := X) ν) (W : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    (F : C(X, ℝ)) {C : ℝ} (hF : ∀ x, |F x| ≤ C) :
    ∀ y, |projectLinear μ ν K W hW F y| ≤ C :=
  WilsonBlockElimination.abs_project_le μ (joint ν K W) (joint_pos ν K W hW)
    (fineMark F) (fun p => hF p.2)

abbrev state (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) : State :=
  ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, μ, inferInstance, W, hW⟩

/-- An actual normalized kernel defines a step in the existing route semantics. -/
def step (K : Kernel (X := X) ν) (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    Step (state μ W hW) (state ν (generated μ ν K W) (generated_pos μ ν K W hW)) where
  project := projectLinear μ ν K W hW
  expectation := expectation_project μ ν K W hW
  contract := fun F _ hF => abs_project_le μ ν K W hW F hF

/-- The reverse normalization is an explicit generated reference density. -/
def referenceDensity (K : Kernel (X := X) ν) : C(Y, ℝ) := generated μ ν K 1

def referenceInteraction (K : Kernel (X := X) ν) : C(Y, ℝ) :=
  ⟨fun y => -Real.log (referenceDensity μ ν K y),
    ((referenceDensity μ ν K).continuous.log (fun y =>
      (generated_pos μ ν K 1 (fun _ => by simp) y).ne')).neg⟩

theorem averaged_abs_remainder_le_variances (K : Kernel (X := X) ν) (W : C(X, ℝ))
    (hW : ∀ x, 0 < W x) (F G : C(X, ℝ)) :
    expectation ν (generated μ ν K W) |remainder μ ν K W hW F G| ≤
      (expectation ν (generated μ ν K W) (remainder μ ν K W hW F F) +
        expectation ν (generated μ ν K W) (remainder μ ν K W hW G G))/2 := by
  have hpoint (y : Y) : |remainder μ ν K W hW F G y| ≤
      (remainder μ ν K W hW F F y + remainder μ ν K W hW G G y)/2 :=
    abs_covariance_le_variances μ ((joint ν K W).curry y) ((fineMark F).curry y)
      ((fineMark G).curry y) (fun x => joint_pos ν K W hW (y,x))
  have h := expectation_mono ν (generated μ ν K W) |remainder μ ν K W hW F G|
    ((1/2:ℝ) • (remainder μ ν K W hW F F + remainder μ ν K W hW G G))
    (generated_pos μ ν K W hW) (fun y => by
      simpa only [ContinuousMap.abs_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
        smul_eq_mul, one_div, inv_mul_eq_div] using hpoint y)
  change _ ≤ expectation ν (generated μ ν K W)
    (ContinuousMap.const Y (1/2:ℝ) * (remainder μ ν K W hW F F + remainder μ ν K W hW G G)) at h
  rw [expectation_const_mul, expectation_add] at h
  simpa only [smul_eq_mul, one_div, inv_mul_eq_div] using h

end Mettapedia.QuantumTheory.YangMills.WilsonKernelTransport
