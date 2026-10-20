import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
/-!
# Ratios of positive Hermitian Gaussian integrals

For two positive-definite complex matrices on the same finite coordinate
space, the integrals of `exp (-re (z* M z) / 2)` have ratio
`det N.re / det M.re`. Integration uses the actual product Lebesgue measure
on complex coordinates, including the empty-coordinate case.

The proof factors a positive matrix as `C* C`, restricts the complex linear
map to real scalars, and transports additive Haar measure by its real
determinant `normSq (det C)`. The isotropic integral is proved positive and
integrable and cancels from the ratio. No Euclidean structure on the sup
normed function space, matrix Gaussian density hypothesis, or extra
Jacobian premise is introduced.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Mettapedia.ProbabilityTheory.GaussianMatrixIntegral
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def density (M : Matrix ι ι ℂ) (z : ι → ℂ) : ℝ:=
  Real.exp (-(star z ⬝ᵥ (M *ᵥ z)).re/2)

def standardDensity (z : ι → ℂ) : ℝ:=Real.exp (-(∑i,‖z i‖^2)/2)

def partition (M : Matrix ι ι ℂ) : ℝ:=∫ z : (ι → ℂ), density M z

lemma real_det_complex (C : Matrix ι ι ℂ) :
    ((Matrix.toLin' C).restrictScalars ℝ).det=Complex.normSq C.det := by
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply]
  congr 1
  exact (LinearMap.det_toMatrix' (Matrix.toLin' C)).symm.trans (by rw [LinearMap.toMatrix'_toLin'])

omit [DecidableEq ι] in
lemma density_factor (C : Matrix ι ι ℂ) (z : ι → ℂ) :
    density (C.conjTranspose*C) z=standardDensity (C *ᵥ z) := by
  have he : star z ⬝ᵥ ((C.conjTranspose*C) *ᵥ z)=((∑i,‖(C *ᵥ z) i‖^2 : ℝ):ℂ) := by
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
    simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
  rw [density,he,Complex.ofReal_re]
  rfl

lemma posDef_factor (M : Matrix ι ι ℂ) (hM : M.PosDef) :
    ∃ C : Matrix ι ι ℂ,M=C.conjTranspose*C ∧ C.det≠0 := by
  obtain ⟨C,hC⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
  refine ⟨C,?_,?_⟩
  · simpa only [star_eq_conjTranspose] using hC
  · have hd : M.det≠0:=ne_of_gt hM.det_pos
    intro hc
    apply hd
    rw [hC,det_mul,hc,mul_zero]

omit [DecidableEq ι] in
lemma continuous_standardDensity : Continuous (standardDensity : (ι → ℂ) → ℝ) := by
  unfold standardDensity
  fun_prop

lemma gram_det_re (C : Matrix ι ι ℂ) :
    (C.conjTranspose*C).det.re=Complex.normSq C.det := by
  have he : (C.conjTranspose*C).det=((Complex.normSq C.det:ℝ):ℂ) := by
    rw [det_mul,det_conjTranspose,Complex.normSq_eq_conj_mul_self]
    rfl
  simpa only [Complex.ofReal_re] using congrArg Complex.re he

/-- The common isotropic integral cancels without choosing Euclidean coordinates. -/
theorem partition_eq_standard_div_det (M : Matrix ι ι ℂ) (hM : M.PosDef) :
    partition M=(∫ z : (ι → ℂ),standardDensity z)/M.det.re := by
  obtain ⟨C,rfl,hC⟩:=posDef_factor M hM
  let f : (ι → ℂ) →ₗ[ℝ] (ι → ℂ):=(Matrix.toLin' C).restrictScalars ℝ
  have hn : 0<Complex.normSq C.det:=Complex.normSq_pos.mpr hC
  have hd : f.det=Complex.normSq C.det:=real_det_complex C
  have hm:=Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ι → ℂ))
    (f:=f) (by rw [hd];exact ne_of_gt hn)
  have hc : Continuous f:=f.continuous_of_finiteDimensional
  calc
    partition (C.conjTranspose*C) = ∫ z : (ι → ℂ),standardDensity (f z) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (density_factor C)
    _ = ∫ z : (ι → ℂ),standardDensity z ∂Measure.map f volume :=
      (integral_map hc.measurable.aemeasurable continuous_standardDensity.aestronglyMeasurable).symm
    _ = (∫ z : (ι → ℂ),standardDensity z)/(C.conjTranspose*C).det.re := by
      rw [hm,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),hd,
        abs_inv,abs_of_pos hn,gram_det_re,smul_eq_mul]
      ring

lemma integrable_scalar_standard :
    Integrable (fun z : ℂ=>Real.exp (-(1/2:ℝ)*‖z‖^2)) := by
  have hi:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b:=((1/2:ℝ):ℂ)) (by norm_num) (0:ℂ) (0:ℂ)
  convert hi.re using 1
  funext z
  simp only [zero_mul,add_zero,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_neg]
  change Real.exp (-(1/2:ℝ)*‖z‖^2)=(Complex.exp ((-(1/2:ℝ)*‖z‖^2:ℝ):ℂ)).re
  rw [Complex.exp_ofReal_re]

omit [DecidableEq ι] in
lemma standardDensity_prod (z : ι → ℂ) :
    standardDensity z=∏i,Real.exp (-(1/2:ℝ)*‖z i‖^2) := by
  rw [standardDensity,←Real.exp_sum,←Finset.mul_sum]
  congr 1
  ring

lemma integrable_standardDensity : Integrable (standardDensity : (ι → ℂ) → ℝ) := by
  have hi:=Integrable.fintype_prod (fun _ : ι=>integrable_scalar_standard)
  exact hi.congr (Filter.Eventually.of_forall (fun z=>(standardDensity_prod z).symm))

lemma standard_integral_pos : 0<∫ z : (ι → ℂ),standardDensity z := by
  exact integral_exp_pos integrable_standardDensity

lemma partition_pos (M : Matrix ι ι ℂ) (hM : M.PosDef) : 0<partition M := by
  rw [partition_eq_standard_div_det M hM]
  exact div_pos standard_integral_pos (Complex.pos_iff.mp hM.det_pos).1

/-- The isotropic normalizing constant cancels for the same finite coordinate space. -/
theorem partition_ratio (M N : Matrix ι ι ℂ) (hM : M.PosDef) (hN : N.PosDef) :
    partition M/partition N=N.det.re/M.det.re := by
  rw [partition_eq_standard_div_det M hM,partition_eq_standard_div_det N hN]
  have h0:=standard_integral_pos (ι:=ι)
  have hm:0<M.det.re:=(Complex.pos_iff.mp hM.det_pos).1
  have hn:0<N.det.re:=(Complex.pos_iff.mp hN.det_pos).1
  field_simp

lemma integrable_density (M : Matrix ι ι ℂ) (hM : M.PosDef) :
    Integrable (density M) := by
  by_contra hi
  have hp:=partition_pos M hM
  rw [partition,integral_undef hi] at hp
  exact lt_irrefl 0 hp

end Mettapedia.ProbabilityTheory.GaussianMatrixIntegral
