import MettapediaNS.CIVRecedingJointLimits
import MettapediaNS.CIVSobolevRepresentative
import Mathlib.LinearAlgebra.Trace

/-!
# Reconstructing the receding drift from its joint observations

The two velocity components and four derivative entries determine one
vector field and one continuous linear derivative on the meridional
plane. Coordinate identities retain their bounds and true trace. Actual
weak row identities reconstruct the vector weak derivative; no separate
matrix or independently chosen drift is introduced.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingDriftReconstruction

open Set Filter Function MeasureTheory
open CIVCirculation CIVPartialDiffusion CIVRecedingDriftCompactness
open scoped Topology NNReal ContDiff

def coordinate (i : Fin 2) : Plane →L[ℝ] ℝ :=
  if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

def basisVector (i : Fin 2) : Plane := if i = 0 then (1, 0) else (0, 1)

def vector (a : Fin 2 → ℝ) : Plane := ∑ i, a i • basisVector i

theorem coordinate_basisVector (i j : Fin 2) :
    coordinate i (basisVector j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coordinate, basisVector]

theorem coordinate_vector (a : Fin 2 → ℝ) (i : Fin 2) : coordinate i (vector a) = a i := by
  fin_cases i <;> simp [vector, map_smul, coordinate_basisVector, smul_eq_mul]

theorem ext_coordinate {x y : Plane} (h : ∀ i, coordinate i x = coordinate i y) : x = y :=
  Prod.ext (by simpa [coordinate] using h 0) (by simpa [coordinate] using h 1)

theorem vector_coordinate (x : Plane) : vector (fun i => coordinate i x) = x := by
  apply ext_coordinate
  exact coordinate_vector _

theorem measurable_vector {X : Type*} [MeasurableSpace X]
    {a : Fin 2 → X → ℝ} (ha : ∀ i, Measurable (a i)) :
    Measurable (fun x => vector (fun i => a i x)) :=
  Finset.measurable_sum _ fun i _ => (ha i).smul measurable_const

theorem norm_basisVector (i : Fin 2) : ‖basisVector i‖ = 1 := by
  fin_cases i <;> simp [basisVector, Prod.norm_def]

theorem coordinate_abs_le (i : Fin 2) (x : Plane) : |coordinate i x| ≤ ‖x‖ := by
  fin_cases i
  · simpa [coordinate, Real.norm_eq_abs] using norm_fst_le x
  · simpa [coordinate, Real.norm_eq_abs] using norm_snd_le x

theorem norm_vector_le (a : Fin 2 → ℝ) : ‖vector a‖ ≤ ∑ i, |a i| := by
  calc
    _ ≤ ∑ i, ‖a i • basisVector i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, norm_basisVector, Real.norm_eq_abs]

def derivative (a : Fin 2 → Fin 2 → ℝ) : Plane →L[ℝ] Plane :=
  ∑ j, (coordinate j).smulRight (vector (fun i => a i j))

theorem derivative_apply (a : Fin 2 → Fin 2 → ℝ) (x : Plane) :
    derivative a x = ∑ j, coordinate j x • vector (fun i => a i j) := by
  simp [derivative]

theorem coordinate_derivative (a : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (x : Plane) :
    coordinate i (derivative a x) = ∑ j, coordinate j x * a i j := by
  simp [derivative_apply, map_smul, coordinate_vector, smul_eq_mul]

theorem measurable_derivative {X : Type*} [MeasurableSpace X]
    {a : Fin 2 → Fin 2 → X → ℝ} (ha : ∀ i j, Measurable (a i j)) :
    Measurable (fun x => derivative (fun i j => a i j x)) := by
  apply Finset.measurable_sum
  intro j _
  exact ((ContinuousLinearMap.smulRightL ℝ Plane Plane (coordinate j)).continuous.measurable).comp
    (measurable_vector (fun i => ha i j))

theorem trace_derivative (a : Fin 2 → Fin 2 → ℝ) :
    LinearMap.trace ℝ Plane (derivative a).toLinearMap = ∑ i, a i i := by
  have he : (derivative a).toLinearMap =
      ∑ j, (coordinate j).toLinearMap.smulRight (vector (fun i => a i j)) := by
    apply LinearMap.ext
    intro x
    change derivative a x = (∑ j, (coordinate j).toLinearMap.smulRight (vector (fun i => a i j))) x
    rw [derivative_apply, LinearMap.sum_apply]
    rfl
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.trace_smulRight]
  exact coordinate_vector _ _

theorem norm_derivative_le (a : Fin 2 → Fin 2 → ℝ) :
    ‖derivative a‖ ≤ ∑ j, ∑ i, |a i j| := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  intro x
  rw [derivative_apply]
  calc
    _ ≤ ∑ j, ‖coordinate j x • vector (fun i => a i j)‖ := norm_sum_le _ _
    _ = ∑ j, |coordinate j x| * ‖vector (fun i => a i j)‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, ‖x‖ * (∑ i, |a i j|) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul (coordinate_abs_le j x) (norm_vector_le _)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem directional_decomposition (φ : Plane → ℝ) (x w : Plane) :
    directional w φ x = ∑ j, coordinate j w * directional (basisVector j) φ x := by
  unfold directional
  conv_lhs => rw [← vector_coordinate w]
  simp [vector, map_smul, smul_eq_mul]

theorem spaceDirection_eq_basisVector (j : Fin 2) :
    CIVComponentRescaling.spaceDirection j = (0, basisVector j) := by
  fin_cases j <;> simp [CIVComponentRescaling.spaceDirection, basisVector]

theorem integral_vector {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : Fin 2 → X → ℝ) (ha : ∀ i, Integrable (a i) μ) :
    (∫ x, vector (fun i => a i x) ∂μ) = vector (fun i => ∫ x, a i x ∂μ) := by
  change (∫ x, ∑ i, a i x • basisVector i ∂μ) = ∑ i, (∫ x, a i x ∂μ) • basisVector i
  rw [integral_finsetSum _ (fun i _ => (ha i).smul_const (basisVector i))]
  simp only [integral_smul_const]

/-- Scalar row tests for the SAME observations identify the vector weak
derivative against every spatial direction on this compact region. -/
theorem weak_vector_identity_on {μ : Measure Plane} [μ.IsAddHaarMeasure]
    {K : Set Plane} (a : Observation → Plane → ℝ)
    (ha : ∀ i, MemLp (a i) 2 (μ.restrict K))
    (hw : ∀ i j (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ K →
        (∫ x in K, a (i, none) x * directional (basisVector j) φ x ∂μ) +
          (∫ x in K, a (i, some j) x * φ x ∂μ) = 0)
    (w : Plane) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hφK : tsupport φ ⊆ K) :
    (∫ x in K,
      directional w φ x • vector (fun i => a (i, none) x) +
        φ x • derivative (fun i j => a (i, some j) x) w ∂μ) = 0 := by
  have hφ2 : MemLp φ 2 (μ.restrict K) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict K
  have hdφ (j : Fin 2) : MemLp (directional (basisVector j) φ) 2 (μ.restrict K) :=
    ((directional_smooth hφ _).continuous.memLp_of_hasCompactSupport
      (directional_compact hc _)).restrict K
  have hia (i j : Fin 2) :
      Integrable (fun x => a (i, none) x * directional (basisVector j) φ x) (μ.restrict K) := by
    convert (ha (i, none)).integrable_mul (hdφ j) using 1
    rfl
  have hib (i j : Fin 2) :
      Integrable (fun x => a (i, some j) x * φ x) (μ.restrict K) := by
    convert (ha (i, some j)).integrable_mul hφ2 using 1
    rfl
  let term (i j : Fin 2) (x : Plane) : ℝ :=
    a (i, none) x * directional (basisVector j) φ x + a (i, some j) x * φ x
  have hit (i j : Fin 2) : Integrable (term i j) (μ.restrict K) := (hia i j).add (hib i j)
  have htz (i j : Fin 2) : (∫ x in K, term i j x ∂μ) = 0 := by
    dsimp only [term]
    rw [integral_add (hia i j) (hib i j)]
    exact hw i j φ hφ hc hφK
  let z (i : Fin 2) (x : Plane) : ℝ := ∑ j, coordinate j w * term i j x
  have hiz (i : Fin 2) : Integrable (z i) (μ.restrict K) :=
    integrable_finsetSum _ (fun j _ => (hit i j).const_mul (coordinate j w))
  have hzi (i : Fin 2) : (∫ x in K, z i x ∂μ) = 0 := by
    change (∫ x in K, ∑ j, coordinate j w * term i j x ∂μ) = 0
    rw [integral_finsetSum _ (fun j _ => (hit i j).const_mul (coordinate j w))]
    simp only [integral_const_mul, htz, mul_zero, Finset.sum_const_zero]
  have he (x : Plane) :
      directional w φ x • vector (fun i => a (i, none) x) +
        φ x • derivative (fun i j => a (i, some j) x) w = vector (fun i => z i x) := by
    apply ext_coordinate
    intro i
    simp only [map_add, map_smul, coordinate_vector, coordinate_derivative, smul_eq_mul]
    dsimp only [z, term]
    rw [directional_decomposition φ x w]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_vector z hiz]
  simp only [hzi, vector, zero_smul, Finset.sum_const_zero]

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingDriftReconstruction
