/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockIntegration
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Logarithmic coordinates for the SU(2) Wilson field

The quaternion representation is identified with the existing two-by-two
special unitary matrix group. Its exponential gives exact logarithmic
coordinates on the ball of radius pi, with the antipode excluded from the
image. The differential at zero fixes the normalization of the Pauli tangent.

These coordinates apply to each independent link of the rooted Wilson
integration section. Coordinate identities alone do not identify a Haar
Jacobian or give a nonlinear fluctuation estimate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Quaternion BigOperators Matrix.Norms.Elementwise ContDiff
open MeasureTheory
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
open SU2WilsonBlockPilot
abbrev Vector := EuclideanSpace ℝ (Fin 3)

def matrix (q : ℍ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.re:ℂ)+Complex.I*q.imI, (q.imJ:ℂ)+Complex.I*q.imK;
     -(q.imJ:ℂ)+Complex.I*q.imK, (q.re:ℂ)-Complex.I*q.imI]

@[simp] theorem matrix_one : matrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

@[simp] theorem matrix_add (q r : ℍ) : matrix (q+r) = matrix q+matrix r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix] <;> ring

@[simp] theorem matrix_mul (q r : ℍ) : matrix (q*r) = matrix q*matrix r := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] theorem matrix_smul (a : ℝ) (q : ℍ) : matrix (a • q) = a • matrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix, Complex.real_smul] <;> ring

@[simp] theorem matrix_star (q : ℍ) : matrix (star q) = star (matrix q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix]

def matrixAlgHom : ℍ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := matrix
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrix]
  map_one' := matrix_one
  map_add' := matrix_add
  map_mul' := matrix_mul
  commutes' := by intro r; ext i j; fin_cases i <;> fin_cases j <;> simp [matrix, Algebra.algebraMap_eq_smul_one]

@[fun_prop] theorem continuous_matrix : Continuous matrix := matrixAlgHom.toLinearMap.continuous_of_finiteDimensional

@[simp] theorem det_matrix (q : ℍ) : Matrix.det (matrix q) = ((Quaternion.normSq q : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [matrix, Matrix.det_fin_two, Quaternion.normSq_def',-Complex.ofReal_pow] <;> ring

theorem matrix_mem (q : ℍ) (hq : ‖q‖=1) : matrix q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hqs : Quaternion.normSq q=1 := by rw [Quaternion.normSq_eq_norm_mul_self,hq];norm_num
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, ←matrix_star, ←matrix_mul]
    rw [Quaternion.self_mul_star, hqs]
    exact matrix_one
  · simp [hqs]

def quaternion (U : SU2) : ℍ := ⟨(U.val 0 0).re,(U.val 0 0).im,(U.val 0 1).re,(U.val 0 1).im⟩

@[simp] theorem matrix_quaternion (U : SU2) : matrix (quaternion U)=U.val := by
  have h := SU2WilsonBlockIntegration.Thermal.matrix_entries U
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matrix,quaternion,h.1,h.2]

theorem matrix_injective : Function.Injective matrix := by
  intro q r h
  have h00 := congrArg (fun m => m 0 0) h
  have h01 := congrArg (fun m => m 0 1) h
  apply Quaternion.ext
  · simpa [matrix] using congrArg Complex.re h00
  · simpa [matrix] using congrArg Complex.im h00
  · simpa [matrix] using congrArg Complex.re h01
  · simpa [matrix] using congrArg Complex.im h01

@[simp] theorem norm_quaternion (U : SU2) : ‖quaternion U‖=1 := by
  have h := SU2WilsonBlockIntegration.Thermal.coordinates_sq U
  have hs : Quaternion.normSq (quaternion U)=1 := by
    rw [Quaternion.normSq_def']
    exact h
  rw [Quaternion.normSq_eq_norm_mul_self] at hs
  nlinarith [norm_nonneg (quaternion U)]

def imaginary : Vector →ₗ[ℝ] ℍ where
  toFun a := ⟨0,a 2,a 1,a 0⟩
  map_add' a b := by
    change (⟨0,a 2+b 2,a 1+b 1,a 0+b 0⟩ : ℍ) = _
    change (⟨0,a 2+b 2,a 1+b 1,a 0+b 0⟩ : ℍ) = ⟨0+0,a 2+b 2,a 1+b 1,a 0+b 0⟩
    rw [zero_add]
  map_smul' r a := by
    change (⟨0,r*a 2,r*a 1,r*a 0⟩ : ℍ) = _
    change (⟨0,r*a 2,r*a 1,r*a 0⟩ : ℍ) = ⟨r*0,r*a 2,r*a 1,r*a 0⟩
    rw [mul_zero]

@[simp] theorem imaginary_re (a : Vector) : (imaginary a).re=0 := rfl

theorem norm_imaginary (a : Vector) : ‖imaginary a‖=‖a‖ := by
  have h : ‖imaginary a‖^2=‖a‖^2 := by
    rw [pow_two,←Quaternion.normSq_eq_norm_mul_self,EuclideanSpace.real_norm_sq_eq]
    change Quaternion.normSq (⟨0,a 2,a 1,a 0⟩ : ℍ)=_
    simp only [Quaternion.normSq_def',Fin.sum_univ_three]
    ring
  nlinarith [norm_nonneg (imaginary a),norm_nonneg a]

def imaginaryL : Vector →L[ℝ] ℍ := imaginary.toContinuousLinearMap

@[simp] theorem imaginaryL_apply (a : Vector) : imaginaryL a=imaginary a := rfl

def expChart (a : Vector) : SU2 :=
  ⟨matrix (NormedSpace.exp (imaginary a)),matrix_mem _ (by simp [Quaternion.norm_exp])⟩

@[simp] theorem expChart_zero : expChart 0 = 1 := by
  apply Subtype.ext
  simp [expChart]

@[fun_prop] theorem continuous_expChart : Continuous expChart := by
  apply continuous_induced_rng.mpr
  have he : Continuous (NormedSpace.exp : ℍ → ℍ) :=
    continuous_iff_continuousAt.mpr fun q => (NormedSpace.exp_analytic (𝕂:=ℝ) q).continuousAt
  exact continuous_matrix.comp (he.comp imaginaryL.continuous)

@[simp] theorem scalar_expChart (a : Vector) :
    SU2WilsonBlockIntegration.Thermal.scalar (expChart a)=Real.cos ‖a‖ := by
  rw [SU2WilsonBlockIntegration.Thermal.scalar_entry]
  change (matrix (NormedSpace.exp (imaginary a)) 0 0).re = _
  simp [matrix,Quaternion.exp_of_re_eq_zero _ (imaginary_re a),norm_imaginary,-Complex.ofReal_cos,-Complex.ofReal_sin]


def vectorL : ℍ →ₗ[ℝ] Vector where
  toFun q := WithLp.toLp 2 ![q.imK,q.imJ,q.imI]
  map_add' q r := by ext i; fin_cases i <;> simp
  map_smul' r q := by ext i; fin_cases i <;> simp

def vectorCLM : ℍ →L[ℝ] Vector := vectorL.toContinuousLinearMap

@[simp] theorem vectorL_imaginary (a : Vector) : vectorL (imaginary a)=a := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem vectorL_real (r : ℝ) : vectorL (r:ℍ)=0 := by
  ext i
  fin_cases i <;> simp [vectorL]

@[simp] theorem imaginary_vectorL (q : ℍ) : imaginary (vectorL q)=q.im := by
  apply Quaternion.ext <;> rfl

def vector (U : SU2) : Vector := vectorL (quaternion U)

@[simp] theorem quaternion_expChart (a : Vector) :
    quaternion (expChart a)=NormedSpace.exp (imaginary a) :=
  matrix_injective (matrix_quaternion (expChart a))

@[simp] theorem vector_expChart (a : Vector) : vector (expChart a)=Real.sinc ‖a‖ • a := by
  unfold vector
  rw [quaternion_expChart,Quaternion.exp_of_re_eq_zero _ (imaginary_re a),
    map_add, map_smul, vectorL_real,vectorL_imaginary,zero_add,norm_imaginary]
  by_cases ha : a=0
  · simp [ha]
  · rw [Real.sinc_of_ne_zero (norm_ne_zero_iff.mpr ha)]

theorem norm_vector_sq (U : SU2) : ‖vector U‖^2=1-SU2WilsonBlockIntegration.Thermal.scalar U^2 := by
  have h := SU2WilsonBlockIntegration.Thermal.coordinates_sq U
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [vector,vectorL,quaternion,LinearMap.coe_mk,AddHom.coe_mk,
    WithLp.ofLp_toLp,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    SU2WilsonBlockIntegration.Thermal.scalar_entry]
  norm_num
  nlinarith

theorem scalar_vector_injective {U V : SU2}
    (hs : SU2WilsonBlockIntegration.Thermal.scalar U=SU2WilsonBlockIntegration.Thermal.scalar V)
    (hv : vector U=vector V) : U=V := by
  apply Subtype.ext
  rw [←matrix_quaternion U,←matrix_quaternion V]
  congr 1
  apply Quaternion.ext
  · simpa only [quaternion,SU2WilsonBlockIntegration.Thermal.scalar_entry] using hs
  · exact congrArg (fun a : Vector => a 2) hv
  · exact congrArg (fun a : Vector => a 1) hv
  · exact congrArg (fun a : Vector => a 0) hv

@[simp] theorem scalar_one : SU2WilsonBlockIntegration.Thermal.scalar (1:SU2)=1 := by
  simp [SU2WilsonBlockIntegration.Thermal.scalar_entry]

@[simp] theorem vector_one : vector (1:SU2)=0 := by
  ext i
  fin_cases i <;> simp [vector,vectorL,quaternion]

def logChart (U : SU2) : Vector :=
  (Real.arccos (SU2WilsonBlockIntegration.Thermal.scalar U)/‖vector U‖) • vector U

@[simp] theorem logChart_one : logChart 1=0 := by simp [logChart]

theorem sinc_pos {r : ℝ} (hr : 0≤r) (hpi : r<Real.pi) : 0<Real.sinc r := by
  rcases eq_or_lt_of_le hr with h|h
  · simp [←h]
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h hpi) h

theorem logChart_expChart {a : Vector} (ha : ‖a‖<Real.pi) : logChart (expChart a)=a := by
  by_cases hzero : a=0
  · simp [hzero]
  have hs := sinc_pos (norm_nonneg a) ha
  have hn := norm_ne_zero_iff.mpr hzero
  unfold logChart
  rw [scalar_expChart,vector_expChart,Real.arccos_cos (norm_nonneg _) ha.le,
    norm_smul,Real.norm_eq_abs,abs_of_pos hs,smul_smul]
  have he : ‖a‖/(Real.sinc ‖a‖*‖a‖)*Real.sinc ‖a‖=1 := by field_simp
  rw [he,one_smul]

theorem norm_vector_eq_sin_arccos (U : SU2) :
    ‖vector U‖=Real.sin (Real.arccos (SU2WilsonBlockIntegration.Thermal.scalar U)) := by
  rw [Real.sin_arccos,←norm_vector_sq,Real.sqrt_sq (norm_nonneg _)]

theorem norm_logChart (U : SU2) (hU : -1<SU2WilsonBlockIntegration.Thermal.scalar U) :
    ‖logChart U‖=Real.arccos (SU2WilsonBlockIntegration.Thermal.scalar U) := by
  have ha := Real.arccos_nonneg (SU2WilsonBlockIntegration.Thermal.scalar U)
  have hp := Real.arccos_lt_pi.mpr hU
  by_cases h : SU2WilsonBlockIntegration.Thermal.scalar U=1
  · simp [logChart,h]
  · have hh : SU2WilsonBlockIntegration.Thermal.scalar U<1 :=
      lt_of_le_of_ne (SU2WilsonBlockIntegration.Thermal.scalar_bounds U).2 h
    have hn : 0<‖vector U‖ := by
      rw [norm_vector_eq_sin_arccos]
      exact Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hh) hp
    rw [logChart,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ha hn.le)]
    field_simp

theorem expChart_logChart (U : SU2) (hU : -1<SU2WilsonBlockIntegration.Thermal.scalar U) :
    expChart (logChart U)=U := by
  have hb := SU2WilsonBlockIntegration.Thermal.scalar_bounds U
  apply scalar_vector_injective
  · rw [scalar_expChart,norm_logChart U hU,Real.cos_arccos hb.1 hb.2]
  · rw [vector_expChart,norm_logChart U hU]
    by_cases h : SU2WilsonBlockIntegration.Thermal.scalar U=1
    · have hz : vector U=0 := by
        have hn := norm_vector_sq U
        rw [h] at hn
        apply norm_eq_zero.mp
        nlinarith [norm_nonneg (vector U)]
      simp [logChart,h,hz]
    · have hh : SU2WilsonBlockIntegration.Thermal.scalar U<1 := lt_of_le_of_ne hb.2 h
      have ha := Real.arccos_pos.mpr hh
      have hn : 0<‖vector U‖ := by
        rw [norm_vector_eq_sin_arccos]
        exact Real.sin_pos_of_pos_of_lt_pi ha (Real.arccos_lt_pi.mpr hU)
      rw [Real.sinc_of_ne_zero ha.ne',logChart,smul_smul,←norm_vector_eq_sin_arccos]
      have he : ‖vector U‖/Real.arccos (SU2WilsonBlockIntegration.Thermal.scalar U)*
          (Real.arccos (SU2WilsonBlockIntegration.Thermal.scalar U)/‖vector U‖)=1 := by field_simp
      rw [he,one_smul]


@[fun_prop] theorem continuous_quaternion : Continuous quaternion := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℍ :=
    { toFun := fun U => ⟨(U 0 0).re,(U 0 0).im,(U 0 1).re,(U 0 1).im⟩
      map_add' := by intro a b;apply Quaternion.ext <;> simp
      map_smul' := by intro r a;apply Quaternion.ext <;> simp }
  exact L.continuous_of_finiteDimensional.comp continuous_subtype_val

@[fun_prop] theorem continuous_vector : Continuous vector :=
  vectorCLM.continuous.comp continuous_quaternion

/-- The unit-quaternion realization of the actual special unitary matrix group. -/
def sphereHomeomorph : SU2 ≃ₜ Metric.sphere (0:ℍ) 1 where
  toFun U := ⟨quaternion U,by simp⟩
  invFun q := ⟨matrix q.val,matrix_mem q.val (by simpa only [mem_sphere_zero_iff_norm] using q.property)⟩
  left_inv U := Subtype.ext (matrix_quaternion U)
  right_inv q := by apply Subtype.ext;exact matrix_injective (matrix_quaternion _)
  continuous_toFun := continuous_quaternion.subtype_mk (fun U => by simp)
  continuous_invFun := (continuous_matrix.comp continuous_subtype_val).subtype_mk _

theorem norm_logChart_le (U : SU2) :
    ‖logChart U‖≤Real.arccos (SU2WilsonBlockIntegration.Thermal.scalar U) := by
  by_cases h : vector U=0
  · simp [logChart,h,Real.arccos_nonneg]
  · have hn := norm_pos_iff.mpr h
    rw [logChart,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.arccos_nonneg _) hn.le),div_mul_cancel₀ _ hn.ne']

/-- The logarithm's size is controlled globally, including its totalized value
at the excluded point -I. No measure-zero claim is used in this inequality. -/
theorem norm_logChart_sq_le_potential (U : SU2) :
    ‖logChart U‖^2≤8*SU2WilsonBlockIntegration.potential U := by
  let t := Real.arccos (SU2WilsonBlockIntegration.Thermal.scalar U)
  have ht : 0≤t := Real.arccos_nonneg _
  have hp : t≤Real.pi := Real.arccos_le_pi _
  have h := Real.cos_le_one_sub_mul_cos_sq (x:=t) (by rwa [abs_of_nonneg ht])
  have hc : Real.cos t=SU2WilsonBlockIntegration.Thermal.scalar U :=
    Real.cos_arccos (SU2WilsonBlockIntegration.Thermal.scalar_bounds U).1
      (SU2WilsonBlockIntegration.Thermal.scalar_bounds U).2
  rw [hc] at h
  have hp2 : Real.pi^2≤16 := by nlinarith [Real.pi_le_four,Real.pi_pos]
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg Real.pi)
  have hn : ‖logChart U‖^2≤t^2 := sq_le_sq₀ (norm_nonneg _) ht |>.mpr (norm_logChart_le U)
  have hpv := mul_le_mul_of_nonneg_right hp2
    (sub_nonneg.mpr (SU2WilsonBlockIntegration.Thermal.scalar_bounds U).2)
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq]
  have hcancel : Real.pi^2*(2/Real.pi^2*t^2)=2*t^2 := by field_simp
  rw [mul_sub,mul_one,hcancel] at hmul
  nlinarith

open scoped Matrix.Norms.Operator in
/-- The matrix-valued chart is the ordinary exponential of its Pauli tangent. -/
theorem expChart_eq_matrix_exp (a : Vector) :
    (expChart a).val=NormedSpace.exp (matrix (imaginary a)) := by
  exact NormedSpace.map_exp_of_mem_ball (𝕂:=ℝ) matrixAlgHom continuous_matrix (imaginary a)
    (by rw [NormedSpace.expSeries_radius_eq_top];exact edist_lt_top _ _)

theorem analyticAt_expChart (a : Vector) :
    AnalyticAt ℝ (fun a => (expChart a).val) a := by
  exact (matrixAlgHom.toLinearMap.toContinuousLinearMap.analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂:=ℝ) (imaginary a)).comp (imaginaryL.analyticAt a))

@[fun_prop] theorem contDiff_expChart : ContDiff ℝ ω (fun a => (expChart a).val) :=
  (show AnalyticOnNhd ℝ (fun a => (expChart a).val) Set.univ from fun a _ => analyticAt_expChart a).contDiff

@[simp] theorem potential_expChart (a : Vector) :
    SU2WilsonBlockIntegration.potential (expChart a)=1-Real.cos ‖a‖ := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_expChart]


@[fun_prop] theorem measurable_logChart : Measurable logChart := by
  exact (Real.continuous_arccos.measurable.comp
    SU2WilsonBlockIntegration.Thermal.continuous_scalar.measurable).div
      continuous_vector.norm.measurable |>.smul continuous_vector.measurable

theorem scalar_expChart_gt_neg_one {a : Vector} (ha : ‖a‖ < Real.pi) :
    -1 < SU2WilsonBlockIntegration.Thermal.scalar (expChart a) := by
  rw [scalar_expChart]
  have h := Real.arccos_cos (norm_nonneg a) ha.le
  apply Real.arccos_lt_pi.mp
  rwa [h]

/-- Exact measurable logarithmic coordinates away from the antipode. -/
def logMeasurableEquiv : Metric.ball (0 : Vector) Real.pi ≃ᵐ
    {U : SU2 | -1 < SU2WilsonBlockIntegration.Thermal.scalar U} where
  toFun a := ⟨expChart a, scalar_expChart_gt_neg_one (by simpa only [Metric.mem_ball, dist_zero_right] using a.property)⟩
  invFun U := ⟨logChart U, by
    simpa [norm_logChart U U.property] using Real.arccos_lt_pi.mpr U.property⟩
  left_inv a := Subtype.ext (logChart_expChart (by simpa only [Metric.mem_ball, dist_zero_right] using a.property))
  right_inv U := Subtype.ext (expChart_logChart U U.property)
  measurable_toFun := (continuous_expChart.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (measurable_logChart.comp measurable_subtype_coe).subtype_mk
    (h := fun U => by simpa [norm_logChart U U.property] using Real.arccos_lt_pi.mpr U.property)


/-- The differential of the matrix chart at zero retains the Pauli normalization. -/
theorem hasFDerivAt_expChart_zero :
    HasFDerivAt (fun a : Vector => (expChart a).val)
      (matrixAlgHom.toLinearMap.toContinuousLinearMap.comp imaginaryL) 0 := by
  have he : HasFDerivAt NormedSpace.exp (1 : ℍ →L[ℝ] ℍ) (imaginaryL 0) := by
    simpa using (hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=ℍ))
  have h := he.comp 0 imaginaryL.hasFDerivAt
  convert! matrixAlgHom.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp 0 h using 1

end Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
