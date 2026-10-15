/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.LogConcave
import Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockIntegration
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Fintype.Powerset

/-!
# Logarithmic coordinates for the SU(2) Wilson field

The quaternion representation is identified with the existing two-by-two
special unitary matrix group. Its exponential gives exact logarithmic
coordinates on the ball of radius pi, with the antipode excluded from the
image. The differential at zero fixes the normalization of the Pauli tangent.

These coordinates apply to each independent link of the rooted Wilson
integration section. Quaternion surface area agrees with Haar measure up to
the explicit normalization 2 pi squared. The radial determinant gives the
normalized logarithmic Haar density sinc squared divided by 2 pi squared.
The excluded antipode has zero Haar measure. Nonlinear fluctuation estimates
require further results.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Quaternion BigOperators Matrix.Norms.Elementwise ContDiff Pointwise ENNReal
open MeasureTheory Set Module intervalIntegral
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

/-! ### Proper rotations of logarithmic coordinates -/

def axisSign (i j : Fin 3) : ℝ := if j=i then 1 else -1

@[simp] lemma axisSign_sq (i j : Fin 3) : axisSign i j ^ 2=1 := by
  unfold axisSign
  split_ifs <;> norm_num

/-- Rotation by pi about a coordinate axis in the logarithmic SU(2) chart. -/
def halfTurn (i : Fin 3) : Vector ≃ₗᵢ[ℝ] Vector where
  toFun a := WithLp.toLp 2 (fun j => axisSign i j*a j)
  invFun a := WithLp.toLp 2 (fun j => axisSign i j*a j)
  left_inv a := by ext j; change axisSign i j*(axisSign i j*a j)=a j; rw [←mul_assoc,←pow_two,axisSign_sq,one_mul]
  right_inv a := by ext j; change axisSign i j*(axisSign i j*a j)=a j; rw [←mul_assoc,←pow_two,axisSign_sq,one_mul]
  map_add' a b := by ext j; change axisSign i j*(a j+b j)=_;simp only [mul_add];rfl
  map_smul' r a := by ext j; change axisSign i j*(r*a j)=r*(axisSign i j*a j);ring
  norm_map' a := by
    change ‖(WithLp.toLp 2 (fun j => axisSign i j*a j) : Vector)‖=‖a‖
    have hh : ‖(WithLp.toLp 2 (fun j => axisSign i j*a j) : Vector)‖^2=‖a‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq,mul_pow,axisSign_sq,one_mul]
    nlinarith [norm_nonneg a,norm_nonneg (WithLp.toLp 2 (fun j => axisSign i j*a j) : Vector)]

@[simp] lemma halfTurn_apply (i j : Fin 3) (a : Vector) : halfTurn i a j=axisSign i j*a j := rfl

section FiniteHalfTurns
variable {ι : Type*} [Fintype ι]
/-- The simultaneous coordinate half-turn on an arbitrary finite family. -/
def piHalfTurn (i : Fin 3) : (ι → Vector) ≃L[ℝ] (ι → Vector) :=
  ContinuousLinearEquiv.piCongrRight (fun _ : ι => (halfTurn i).toContinuousLinearEquiv)
omit [Fintype ι] in
@[simp] lemma piHalfTurn_apply (i : Fin 3) (A : ι → Vector) (l : ι) :
    piHalfTurn i A l=halfTurn i (A l) := rfl
lemma norm_piHalfTurn (i : Fin 3) (A : ι → Vector) : ‖piHalfTurn i A‖=‖A‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
    intro l
    rw [piHalfTurn_apply,LinearIsometryEquiv.norm_map]
    exact norm_le_pi_norm A l
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro l
    simpa only [piHalfTurn_apply,LinearIsometryEquiv.norm_map] using norm_le_pi_norm (piHalfTurn i A) l
lemma measurePreserving_piHalfTurn (i : Fin 3) : MeasurePreserving (piHalfTurn (ι := ι) i) :=
  volume_preserving_pi (fun _ : ι => (halfTurn i).measurePreserving)
lemma measurePreserving_piHalfTurn_ball (i : Fin 3) (r : ℝ) :
    MeasurePreserving (piHalfTurn (ι := ι) i)
      (volume.restrict (Metric.ball 0 r)) (volume.restrict (Metric.ball 0 r)) := by
  have h := (measurePreserving_piHalfTurn (ι := ι) i).restrict_preimage_emb
    (piHalfTurn i).toHomeomorph.measurableEmbedding (Metric.ball 0 r)
  have he : (piHalfTurn (ι := ι) i) ⁻¹' Metric.ball 0 r=Metric.ball 0 r := by
    ext A
    simp only [mem_preimage,Metric.mem_ball,dist_zero_right,norm_piHalfTurn]
  rwa [he] at h

end FiniteHalfTurns

def quaternionHalfTurn (i : Fin 3) : ℍ ≃ₐ[ℝ] ℍ where
  toFun q := ⟨q.re,axisSign i 2*q.imI,axisSign i 1*q.imJ,axisSign i 0*q.imK⟩
  invFun q := ⟨q.re,axisSign i 2*q.imI,axisSign i 1*q.imJ,axisSign i 0*q.imK⟩
  left_inv q := by fin_cases i <;> apply Quaternion.ext <;> simp [axisSign]
  right_inv q := by fin_cases i <;> apply Quaternion.ext <;> simp [axisSign]
  map_mul' q r := by fin_cases i <;> apply Quaternion.ext <;>
    simp [axisSign,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring
  map_add' q r := by fin_cases i <;> apply Quaternion.ext <;> simp [axisSign,add_comm]
  commutes' r := by fin_cases i <;> apply Quaternion.ext <;> simp [axisSign,Algebra.algebraMap_eq_smul_one]

@[simp] lemma quaternionHalfTurn_re (i : Fin 3) (q : ℍ) : (quaternionHalfTurn i q).re=q.re := rfl

@[simp] lemma imaginary_halfTurn (i : Fin 3) (a : Vector) :
    imaginary (halfTurn i a)=quaternionHalfTurn i (imaginary a) := rfl

lemma quaternionHalfTurn_exp (i : Fin 3) (q : ℍ) :
    quaternionHalfTurn i (NormedSpace.exp q)=NormedSpace.exp (quaternionHalfTurn i q) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (quaternionHalfTurn i)
    (quaternionHalfTurn i).toLinearEquiv.continuous_of_finiteDimensional q
    (by simp [NormedSpace.expSeries_radius_eq_top])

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

/-- The totalized logarithm is always inside the open chart; recovering the
original group element still requires excluding the antipode. -/
lemma norm_logChart_lt_pi (U : SU2) : ‖logChart U‖<Real.pi := by
  by_cases h : -1<SU2WilsonBlockIntegration.Thermal.scalar U
  · rw [norm_logChart U h]
    exact Real.arccos_lt_pi.mpr h
  · have he : SU2WilsonBlockIntegration.Thermal.scalar U=-1 :=
      le_antisymm (le_of_not_gt h) (SU2WilsonBlockIntegration.Thermal.scalar_bounds U).1
    have hz : vector U=0 := by
      have hn := norm_vector_sq U
      rw [he] at hn
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (vector U)]
    simpa only [logChart,hz,smul_zero,norm_zero] using Real.pi_pos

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

/-! ## Haar measure and quaternion surface area -/

section GeneralSphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def isometrySphere (e : E ≃ₗᵢ[ℝ] E) : Metric.sphere (0:E) 1 ≃ₜ Metric.sphere (0:E) 1 where
  toFun x := ⟨e x, by simpa only [mem_sphere_zero_iff_norm,Function.comp_apply,e.norm_map] using x.property⟩
  invFun x := ⟨e.symm x, by simpa only [mem_sphere_zero_iff_norm,Function.comp_apply,e.symm.norm_map] using x.property⟩
  left_inv x := by apply Subtype.ext;exact e.symm_apply_apply x
  right_inv x := by apply Subtype.ext;exact e.apply_symm_apply x
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk
    (fun x => by simpa only [mem_sphere_zero_iff_norm,Function.comp_apply,e.norm_map] using x.property)
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
    (fun x => by simpa only [mem_sphere_zero_iff_norm,Function.comp_apply,e.symm.norm_map] using x.property)

theorem sphere_cone_preimage (e : E ≃ₗᵢ[ℝ] E) (s : Set (Metric.sphere (0:E) 1)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' ((isometrySphere e) ⁻¹' s)) =
      e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨r,hr,e z,⟨isometrySphere e z,hz,rfl⟩,by simp⟩
  · rintro ⟨r,hr,y,⟨z,hz,rfl⟩,he⟩
    refine ⟨r,hr,e.symm z,⟨(isometrySphere e).symm z,?_,rfl⟩,?_⟩
    · simpa using hz
    · apply e.injective
      simpa using he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurePreserving_isometrySphere (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (isometrySphere e) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  refine ⟨(isometrySphere e).measurable,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (isometrySphere e).measurable hs,
    Measure.toSphere_apply' _ ((isometrySphere e).measurable hs),
    Measure.toSphere_apply' _ hs,sphere_cone_preimage]
  congr 1
  change volume (e.toHomeomorph ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s))) = _
  rw [←e.toHomeomorph.measurableEmbedding.map_apply]
  exact congrArg (fun μ : Measure E => μ (Ioo (0:ℝ) 1 • (Subtype.val '' s))) e.measurePreserving.map_eq

end GeneralSphere


open SU2WilsonBlockPilot

instance quaternionMeasurableSpace : MeasurableSpace ℍ := borel ℍ
instance quaternionBorelSpace : BorelSpace ℍ where measurable_eq := rfl

@[simp] theorem quaternion_mul (U V : SU2) : quaternion (U*V)=quaternion U*quaternion V := by
  apply matrix_injective
  rw [matrix_mul,matrix_quaternion,matrix_quaternion,matrix_quaternion]
  rfl

@[simp] theorem normSq_quaternion (U : SU2) : Quaternion.normSq (quaternion U)=1 := by
  rw [Quaternion.normSq_eq_norm_mul_self,norm_quaternion,one_mul]

def quaternionLeft (U : SU2) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun q := quaternion U*q
  invFun q := star (quaternion U)*q
  left_inv q := by dsimp only;rw [←mul_assoc,Quaternion.star_mul_self,normSq_quaternion];simp
  right_inv q := by dsimp only;rw [←mul_assoc,Quaternion.self_mul_star,normSq_quaternion];simp
  map_add' x y := mul_add _ _ _
  map_smul' r x := mul_smul_comm _ _ _
  norm_map' q := by change ‖quaternion U*q‖=‖q‖;rw [norm_mul,norm_quaternion,one_mul]

@[simp] theorem quaternionLeft_apply (U : SU2) (q : ℍ) : quaternionLeft U q=quaternion U*q := rfl

/-- The sphere action is exactly multiplication in the matrix group. -/
theorem sphere_left_action (U : SU2) (q : Metric.sphere (0:ℍ) 1) :
    sphereHomeomorph.symm (isometrySphere (quaternionLeft U) q)=U*sphereHomeomorph.symm q := by
  apply sphereHomeomorph.injective
  apply Subtype.ext
  simp only [Homeomorph.apply_symm_apply]
  change quaternion U*q.val=quaternion (U*sphereHomeomorph.symm q)
  rw [quaternion_mul]
  congr 1
  exact (congrArg Subtype.val (sphereHomeomorph.apply_symm_apply q)).symm

def spherePush : Measure SU2 := (volume : Measure ℍ).toSphere.map sphereHomeomorph.symm

instance spherePush_finite : IsFiniteMeasure spherePush := by unfold spherePush;infer_instance

instance spherePush_leftInvariant : Measure.IsMulLeftInvariant spherePush where
  map_mul_left_eq_self U := by
    unfold spherePush
    have hm : Measurable (fun x : SU2 => U*x) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hm sphereHomeomorph.symm.measurable]
    have he : (fun x : SU2 => U*x) ∘ sphereHomeomorph.symm =
        sphereHomeomorph.symm ∘ isometrySphere (quaternionLeft U) := by
      funext q
      exact (sphere_left_action U q).symm
    rw [he,←Measure.map_map sphereHomeomorph.symm.measurable (isometrySphere (quaternionLeft U)).measurable,
      (measurePreserving_isometrySphere (quaternionLeft U)).map_eq]

theorem sphere_mass : (volume : Measure ℍ).toSphere Set.univ=ENNReal.ofReal (2*Real.pi^2) := by
  rw [Measure.toSphere_apply_univ,
    InnerProductSpace.volume_ball_of_dim_even (k:=2) (by simp [Quaternion.finrank_eq_four])]
  simp only [Quaternion.finrank_eq_four,ENNReal.ofReal_one,one_pow,one_mul]
  change (4:ℝ≥0∞)*ENNReal.ofReal (Real.pi^2/2)=ENNReal.ofReal (2*Real.pi^2)
  calc
    _ = ENNReal.ofReal (4*(Real.pi^2/2)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    _ = _ := by congr 1;ring

theorem spherePush_mass : spherePush Set.univ=ENNReal.ofReal (2*Real.pi^2) := by
  rw [spherePush,Measure.map_apply sphereHomeomorph.symm.measurable MeasurableSet.univ,
    Set.preimage_univ,sphere_mass]

/-- Surface area on unit quaternions corresponds to Haar measure with total mass 2 pi^2. -/
theorem spherePush_eq_haar : spherePush=ENNReal.ofReal (2*Real.pi^2) • su2Haar := by
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace spherePush su2Haar
  have hu := congrArg (fun μ : Measure SU2 => μ Set.univ) h
  simp only [spherePush_mass,Measure.smul_apply,measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one] at hu
  rw [h]
  ext s hs
  simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
  rw [hu]


/-! ## The exact radial Jacobian -/

def realCLM : ℍ →L[ℝ] ℝ :=
  (show ℍ →ₗ[ℝ] ℝ from QuaternionAlgebra.reₗ _ _ _).toContinuousLinearMap

@[simp] theorem realCLM_apply (q : ℍ) : realCLM q=q.re := rfl

@[simp] theorem vectorCLM_apply (q : ℍ) : vectorCLM q=vectorL q := rfl

def realVector : ℍ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Vector) where
  toFun q := WithLp.toLp 2 (q.re,vectorL q)
  invFun x := (WithLp.ofLp x).1 + imaginary (WithLp.ofLp x).2
  map_add' q r := by apply (WithLp.ofLp_injective 2);apply Prod.ext <;> simp
  map_smul' r q := by apply (WithLp.ofLp_injective 2);apply Prod.ext <;> simp
  left_inv q := by apply Quaternion.ext <;> simp [imaginary,vectorL]
  right_inv x := by apply (WithLp.ofLp_injective 2);apply Prod.ext <;> simp
  norm_map' q := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖q.re‖^2 + ‖vectorL q‖^2=‖q‖^2
    conv_rhs => rw [pow_two, ←Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    rw [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs]
    simp [vectorL,Fin.sum_univ_three]
    ring

def realVectorEquiv : ℍ ≃ᵐ ℝ × Vector :=
  realVector.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (ℝ × Vector)).symm

theorem measurePreserving_realVector : MeasurePreserving realVectorEquiv :=
  realVector.measurePreserving.trans (WithLp.volume_preserving_ofLp ℝ Vector)

@[simp] theorem realVectorEquiv_apply (q : ℍ) : realVectorEquiv q=(q.re,vectorL q) := rfl

@[simp] theorem realVectorEquiv_symm_apply (x : ℝ × Vector) :
    realVectorEquiv.symm x=(x.1 : ℍ)+imaginary x.2 := rfl

/-- Radial extension of the logarithmic coordinate map. -/
def polarExp (q : ℍ) : ℍ := q.re • NormedSpace.exp (imaginary (vectorL q))

def radialLinear (t c s w : ℝ) (a : Vector) : ℍ →L[ℝ] ℍ :=
  (algebraMapCLM ℝ ℍ).comp
      (c • realCLM - (t*s) • ((innerSL ℝ a).comp vectorCLM)) +
    imaginaryL.comp (realCLM.smulRight (s • a) + (t*s) • vectorCLM +
      (t*w) • ((innerSL ℝ a).comp vectorCLM).smulRight a)

theorem radialLinear_apply (t c s w : ℝ) (a : Vector) (q : ℍ) :
    radialLinear t c s w a q =
      ((c*q.re-t*s*inner ℝ a (vectorL q) : ℝ) : ℍ)+
      imaginary ((s*q.re) • a + (t*s) • vectorL q +
        (t*w*inner ℝ a (vectorL q)) • a) := by
  simp only [radialLinear, add_apply,ContinuousLinearMap.comp_apply,
    sub_apply, smul_apply, realCLM_apply,
    imaginaryL_apply, vectorCLM,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,algebraMapCLM_apply,
     smul_eq_mul, smul_smul]
  congr 2
  rw [mul_comm q.re s]
  rfl


theorem polarExp_eq (q : ℍ) : polarExp q =
    ((q.re*Real.cos ‖vectorL q‖ : ℝ) : ℍ) +
      imaginary ((q.re*(Real.sin ‖vectorL q‖/‖vectorL q‖)) • vectorL q) := by
  rw [polarExp,Quaternion.exp_of_re_eq_zero _ (imaginary_re _),norm_imaginary,smul_add,
    smul_smul,←map_smul]
  congr 1
  simp [Quaternion.coe_mul_eq_smul]

theorem hasFDerivAt_vectorNorm (q : ℍ) (hq : vectorL q≠0) :
    HasFDerivAt (fun q => ‖vectorL q‖)
      (‖vectorL q‖⁻¹ • ((innerSL ℝ (vectorL q)).comp vectorCLM)) q := by
  have hn : ‖vectorL q‖≠0 := norm_ne_zero_iff.mpr hq
  have h := (vectorCLM.hasFDerivAt (x:=q)).norm_sq.sqrt (by simpa using pow_ne_zero 2 hn)
  simp only [vectorCLM_apply,Real.sqrt_sq (norm_nonneg _)] at h
  convert! h using 1
  ext v
  simp only [smul_apply, smul_eq_mul,ContinuousLinearMap.comp_apply,vectorCLM_apply,
    innerSL_apply_apply, nsmul_eq_mul]
  field_simp
  ring

/-- The full differential, including radial and mixed terms. -/
theorem hasFDerivAt_polarExp_of_ne_zero (q : ℍ) (hq : vectorL q≠0) :
    HasFDerivAt polarExp
      (radialLinear q.re (Real.cos ‖vectorL q‖) (Real.sin ‖vectorL q‖/‖vectorL q‖)
        ((‖vectorL q‖*Real.cos ‖vectorL q‖-Real.sin ‖vectorL q‖)/‖vectorL q‖^3)
        (vectorL q)) q := by
  have hn : ‖vectorL q‖≠0 := norm_ne_zero_iff.mpr hq
  have hr := realCLM.hasFDerivAt (x:=q)
  have hv := vectorCLM.hasFDerivAt (x:=q)
  have hd := hasFDerivAt_vectorNorm q hq
  have hc := (Real.hasDerivAt_cos _).comp_hasFDerivAt q hd
  have hs := ((Real.hasDerivAt_sin _).div (hasDerivAt_id _) hn).comp_hasFDerivAt q hd
  have hz := (algebraMapCLM ℝ ℍ).hasFDerivAt.comp q (hr.mul hc)
  have hi := imaginaryL.hasFDerivAt.comp q ((hr.mul hs).smul hv)
  have h := hz.add hi
  convert! h using 1
  · funext x
    exact polarExp_eq x
  · apply ContinuousLinearMap.ext
    intro v
    rw [radialLinear_apply]
    apply Quaternion.ext <;>
      simp [realCLM, vectorCLM, imaginaryL, imaginary, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply,QuaternionAlgebra.reₗ,-Quaternion.coe_div,-Quaternion.coe_inv] <;>
      field_simp <;> ring


/-- The radial derivative extends through the center of the logarithmic chart. -/
def polarDerivative (q : ℍ) : ℍ →L[ℝ] ℍ :=
  radialLinear q.re (Real.cos ‖vectorL q‖) (Real.sinc ‖vectorL q‖)
    ((‖vectorL q‖*Real.cos ‖vectorL q‖-Real.sin ‖vectorL q‖)/‖vectorL q‖^3) (vectorL q)

theorem hasFDerivAt_polarExp (q : ℍ) : HasFDerivAt polarExp (polarDerivative q) q := by
  by_cases hq : vectorL q=0
  · have hv : (imaginaryL.comp vectorCLM) q=0 := by simp [hq]
    have he : HasFDerivAt NormedSpace.exp (1 : ℍ →L[ℝ] ℍ) ((imaginaryL.comp vectorCLM) q) := by
      rw [hv]
      exact hasFDerivAt_exp_zero
    have hi := he.comp q (imaginaryL.comp vectorCLM).hasFDerivAt
    have h := (realCLM.hasFDerivAt (x:=q)).smul hi
    have hz : (⟨0,0,0,0⟩:ℍ)=(0:ℍ) := rfl
    convert! h using 1
    · apply ContinuousLinearMap.ext
      intro v
      simp only [polarDerivative,hq,norm_zero,Real.cos_zero,Real.sinc_zero,Real.sin_zero,
        zero_mul,sub_zero,zero_pow (by decide : 3≠0),div_zero]
      rw [radialLinear_apply]
      apply Quaternion.ext <;>
        simp [realCLM, vectorCLM, imaginaryL, imaginary, ContinuousLinearMap.comp_apply,
          QuaternionAlgebra.reₗ, hq, hz]
  · simpa only [polarDerivative,Real.sinc_of_ne_zero (norm_ne_zero_iff.mpr hq)] using
      hasFDerivAt_polarExp_of_ne_zero q hq

@[simp] theorem norm_polarExp (q : ℍ) : ‖polarExp q‖=|q.re| := by
  simp [polarExp,norm_smul,Quaternion.norm_exp]

theorem polarExp_injOn : Set.InjOn polarExp {q : ℍ | 0<q.re ∧ ‖vectorL q‖<Real.pi} := by
  intro q hq r hr h
  have ht : q.re=r.re := by
    have hn := congrArg norm h
    simpa only [norm_polarExp,abs_of_pos hq.1,abs_of_pos hr.1] using hn
  have he : NormedSpace.exp (imaginary (vectorL q))=NormedSpace.exp (imaginary (vectorL r)) := by
    unfold polarExp at h
    rw [←ht] at h
    exact (smul_right_injective ℍ hq.1.ne') h
  have hc : expChart (vectorL q)=expChart (vectorL r) := by
    apply Subtype.ext
    exact congrArg matrix he
  have ha : vectorL q=vectorL r := by
    have hl := congrArg logChart hc
    simpa only [logChart_expChart hq.2,logChart_expChart hr.2] using hl
  apply realVectorEquiv.injective
  simp [ht,ha]

def quaternionBasis : Basis (Fin 4) ℝ ℍ := QuaternionAlgebra.basisOneIJK _ _ _


@[simp] theorem quaternionBasis_repr (q : ℍ) (i : Fin 4) :
    quaternionBasis.repr q i=![q.re,q.imI,q.imJ,q.imK] i := rfl

@[simp] theorem quaternionBasis_apply (j : Fin 4) : quaternionBasis j =
    ⟨if j=0 then 1 else 0,if j=1 then 1 else 0,if j=2 then 1 else 0,if j=3 then 1 else 0⟩ := by
  change (QuaternionAlgebra.basisOneIJK (-1) 0 (-1)) j=_
  rw [QuaternionAlgebra.basisOneIJK,Basis.coe_ofEquivFun]
  fin_cases j <;> rfl

def radialMatrix (t c s w : ℝ) (a : Vector) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, -t*s*a 2, -t*s*a 1, -t*s*a 0;
    s*a 2,t*s+t*w*a 2*a 2,t*w*a 2*a 1,t*w*a 2*a 0;
    s*a 1,t*w*a 1*a 2,t*s+t*w*a 1*a 1,t*w*a 1*a 0;
    s*a 0,t*w*a 0*a 2,t*w*a 0*a 1,t*s+t*w*a 0*a 0]

theorem radialLinear_toMatrix (t c s w : ℝ) (a : Vector) :
    LinearMap.toMatrix quaternionBasis quaternionBasis (radialLinear t c s w a).toLinearMap =
      radialMatrix t c s w a := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change quaternionBasis.repr (radialLinear t c s w a (quaternionBasis j)) i=_
  rw [quaternionBasis_apply,quaternionBasis_repr,radialLinear_apply]
  fin_cases i <;> fin_cases j <;>
    simp [radialMatrix, imaginary, vectorL, PiLp.inner_apply,Fin.sum_univ_three] <;> ring

theorem det_radialMatrix (t c s w : ℝ) (a : Vector) :
    (radialMatrix t c s w a).det =
      t^3*s^2*(c*(s+w*‖a‖^2)+s^2*‖a‖^2) := by
  have hs : ∀ (i : Fin 4) (j : Fin 3), i.succAbove j =
      (!![1,2,3;0,2,3;0,1,3;0,1,2] : Matrix (Fin 4) (Fin 3) (Fin 4)) i j := by decide
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,hs,
    radialMatrix,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  ring

theorem det_radialLinear (t c s w : ℝ) (a : Vector) :
    (radialLinear t c s w a).det =
      t^3*s^2*(c*(s+w*‖a‖^2)+s^2*‖a‖^2) := by
  change (radialLinear t c s w a).toLinearMap.det = _
  rw [←LinearMap.det_toMatrix quaternionBasis,radialLinear_toMatrix,det_radialMatrix]


theorem det_polarDerivative (q : ℍ) :
    (polarDerivative q).det = q.re^3*Real.sinc ‖vectorL q‖^2 := by
  rw [polarDerivative,det_radialLinear]
  by_cases hq : vectorL q=0
  · simp [hq]
  · have hr := norm_ne_zero_iff.mpr hq
    rw [Real.sinc_of_ne_zero hr]
    have he : Real.sin ‖vectorL q‖/‖vectorL q‖ +
        ((‖vectorL q‖*Real.cos ‖vectorL q‖-Real.sin ‖vectorL q‖)/‖vectorL q‖^3)*‖vectorL q‖^2=
        Real.cos ‖vectorL q‖ := by field_simp;ring
    have hs : (Real.sin ‖vectorL q‖/‖vectorL q‖)^2*‖vectorL q‖^2=Real.sin ‖vectorL q‖^2 := by field_simp
    rw [he,hs]
    have ht : Real.cos ‖vectorL q‖*Real.cos ‖vectorL q‖+Real.sin ‖vectorL q‖^2=1 := by
      nlinarith [Real.sin_sq_add_cos_sq ‖vectorL q‖]
    rw [ht,mul_one]

theorem det_fderiv_polarExp (q : ℍ) :
    (fderiv ℝ polarExp q).det=q.re^3*Real.sinc ‖vectorL q‖^2 := by
  rw [(hasFDerivAt_polarExp q).fderiv,det_polarDerivative]


/-! ## Normalized Haar measure in the logarithmic chart -/

def expSphere (a : Vector) : Metric.sphere (0:ℍ) 1 := sphereHomeomorph (expChart a)

@[simp] theorem expSphere_val (a : Vector) :
    (expSphere a).val=NormedSpace.exp (imaginary a) := by
  apply matrix_injective
  change matrix (quaternion (expChart a))=_
  rw [matrix_quaternion]
  rfl

@[fun_prop] theorem continuous_expSphere : Continuous expSphere :=
  sphereHomeomorph.continuous.comp continuous_expChart

theorem expSphere_injOn : Set.InjOn expSphere (Metric.ball 0 Real.pi) := by
  intro a ha b hb hab
  have h := sphereHomeomorph.injective hab
  have h' := congrArg logChart h
  simpa only [logChart_expChart (by simpa using ha),
    logChart_expChart (by simpa using hb)] using h'

def logCylinder (s : Set Vector) : Set ℍ := realVectorEquiv ⁻¹' (Ioo (0:ℝ) 1 ×ˢ s)

theorem polarExp_cylinder_image (s : Set Vector) :
    polarExp '' logCylinder s = Ioo (0:ℝ) 1 • (Subtype.val '' (expSphere '' s)) := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.re,hx.1,NormedSpace.exp (imaginary (vectorL x)),
      ⟨expSphere (vectorL x),⟨vectorL x,hx.2,rfl⟩,expSphere_val _⟩,rfl⟩
  · rintro ⟨t,ht,y,⟨z,⟨a,ha,rfl⟩,rfl⟩,rfl⟩
    refine ⟨realVectorEquiv.symm (t,a),?_,?_⟩
    · change realVectorEquiv (realVectorEquiv.symm (t,a))∈Ioo (0:ℝ) 1 ×ˢ s
      simpa using And.intro ht ha
    · simp [polarExp]

theorem lintegral_cube_unitInterval :
    (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t^3))=ENNReal.ofReal (1/4:ℝ) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ←ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_pow 3).1,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  · norm_num [integral_pow]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg ht.1.le _

theorem volume_polarExp_cylinder {s : Set Vector} (hs : MeasurableSet s)
    (hball : s⊆Metric.ball 0 Real.pi) :
    volume (polarExp '' logCylinder s)=
      ENNReal.ofReal (1/4:ℝ)*(∫⁻ a in s,ENNReal.ofReal (Real.sinc ‖a‖^2)) := by
  have hc : MeasurableSet (logCylinder s) := realVectorEquiv.measurable (measurableSet_Ioo.prod hs)
  have hsub : logCylinder s⊆{q : ℍ | 0<q.re ∧ ‖vectorL q‖<Real.pi} := by
    intro q hq
    exact ⟨hq.1.1,by simpa using hball hq.2⟩
  rw [←lintegral_abs_det_fderiv_eq_addHaar_image volume hc
    (fun q _ => (hasFDerivAt_polarExp q).hasFDerivWithinAt) (polarExp_injOn.mono hsub)]
  simp_rw [det_polarDerivative]
  have habs : (∫⁻ q in logCylinder s,ENNReal.ofReal |q.re^3*Real.sinc ‖vectorL q‖^2|)=
      ∫⁻ q in logCylinder s,ENNReal.ofReal (q.re^3*Real.sinc ‖vectorL q‖^2) := by
    apply setLIntegral_congr_fun hc
    intro q hq
    change q.re∈Ioo (0:ℝ) 1 ∧ vectorL q∈s at hq
    simp only [abs_of_nonneg (mul_nonneg (pow_nonneg hq.1.1.le 3) (sq_nonneg (Real.sinc ‖vectorL q‖)))]
  rw [habs]
  change (∫⁻ q in realVectorEquiv ⁻¹' (Ioo (0:ℝ) 1 ×ˢ s),
    (fun x : ℝ×Vector => ENNReal.ofReal (x.1^3*Real.sinc ‖x.2‖^2)) (realVectorEquiv q))=_
  have hm := measurePreserving_realVector.setLIntegral_comp_preimage_emb
    realVectorEquiv.measurableEmbedding
    (fun x : ℝ×Vector => ENNReal.ofReal (x.1^3*Real.sinc ‖x.2‖^2)) (Ioo (0:ℝ) 1 ×ˢ s)
  rw [hm]
  change (∫⁻ b in Ioo (0:ℝ) 1 ×ˢ s, ENNReal.ofReal (b.1^3*Real.sinc ‖b.2‖^2)
    ∂((volume : Measure ℝ).prod (volume : Measure Vector)))=_
  rw [setLIntegral_prod _ (by fun_prop)]
  calc
    _ = ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t^3)*
        (∫⁻ a in s, ENNReal.ofReal (Real.sinc ‖a‖^2)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp_rw [ENNReal.ofReal_mul (pow_nonneg ht.1.le 3)]
      rw [lintegral_const_mul _ (by fun_prop)]
    _ = _ := by rw [lintegral_mul_const _ (by fun_prop),lintegral_cube_unitInterval]

theorem sphere_expSphere_image {s : Set Vector} (hs : MeasurableSet s)
    (hball : s⊆Metric.ball 0 Real.pi) :
    (volume : Measure ℍ).toSphere (expSphere '' s)=
      ∫⁻ a in s,ENNReal.ofReal (Real.sinc ‖a‖^2) := by
  rw [Measure.toSphere_apply' _
    (hs.image_of_continuousOn_injOn continuous_expSphere.continuousOn (expSphere_injOn.mono hball)),
    ←polarExp_cylinder_image,volume_polarExp_cylinder hs hball,Quaternion.finrank_eq_four]
  rw [←mul_assoc]
  have hn : (4:ℝ≥0∞)*ENNReal.ofReal (1/4:ℝ)=1 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by finiteness)
  change (4:ℝ≥0∞)*ENNReal.ofReal (1/4:ℝ)*_=_
  rw [hn,one_mul]

instance sphere_nullSingleton : NullSingletonClass (volume : Measure ℍ).toSphere where
  measure_singleton q := by
    have hq : (q : ℍ)≠0 := by
      have h := q.property
      rw [mem_sphere_zero_iff_norm] at h
      intro hz
      simp [hz] at h
    have hp : (ℝ ∙ (q : ℍ))≠⊤ := by
      intro h
      have hh := finrank_span_singleton (K:=ℝ) hq
      rw [h,finrank_top,Quaternion.finrank_eq_four] at hh
      norm_num at hh
    have hs : Ioo (0:ℝ) 1 • (Subtype.val '' ({q} : Set (Metric.sphere (0:ℍ) 1))) ⊆
        (ℝ ∙ (q : ℍ)) := by
      rintro x ⟨r,hr,y,⟨z,hz,rfl⟩,rfl⟩
      simp only [mem_singleton_iff] at hz
      subst z
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
    rw [Measure.toSphere_apply' _ (measurableSet_singleton q),
      measure_mono_null hs (MeasureTheory.Measure.addHaar_submodule volume _ hp),mul_zero]

instance haar_nullSingleton : NullSingletonClass su2Haar where
  measure_singleton U := by
    have hp : sphereHomeomorph.symm ⁻¹' ({U} : Set SU2)={sphereHomeomorph U} := by
      ext q
      exact sphereHomeomorph.symm_apply_eq
    have h0 : spherePush {U}=0 := by
      rw [spherePush,Measure.map_apply sphereHomeomorph.symm.measurable (measurableSet_singleton U),hp]
      exact measure_singleton _
    rw [spherePush_eq_haar,Measure.smul_apply,smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)

theorem scalar_compl_chart_singleton :
    {U : SU2 | ¬ -1<SU2WilsonBlockIntegration.Thermal.scalar U}=
      {expChart (WithLp.toLp 2 ![Real.pi,0,0])} := by
  let a : Vector := WithLp.toLp 2 ![Real.pi,0,0]
  have ha : ‖a‖=Real.pi := by
    apply (sq_eq_sq₀ (norm_nonneg _) Real.pi_pos.le).mp
    simp [a,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have hs : SU2WilsonBlockIntegration.Thermal.scalar (expChart a)= -1 := by
    rw [scalar_expChart,ha,Real.cos_pi]
  ext U
  simp only [mem_ofPred_eq,mem_singleton_iff]
  constructor
  · intro hU
    have he : SU2WilsonBlockIntegration.Thermal.scalar U= -1 :=
      le_antisymm (le_of_not_gt hU) (SU2WilsonBlockIntegration.Thermal.scalar_bounds U).1
    change U=expChart a
    apply scalar_vector_injective
    · exact he.trans hs.symm
    · have h0 : vector U=0 := by
        have h := norm_vector_sq U
        rw [he] at h
        have : ‖vector U‖=0 := by nlinarith [norm_nonneg (vector U)]
        exact norm_eq_zero.mp this
      rw [h0,vector_expChart,ha]
      rw [Real.sinc_of_ne_zero Real.pi_ne_zero,Real.sin_pi,zero_div,zero_smul]
  · intro h
    subst U
    rw [hs]
    simp

theorem ae_mem_log_chart : ∀ᵐ U ∂su2Haar,-1<SU2WilsonBlockIntegration.Thermal.scalar U := by
  rw [ae_iff,scalar_compl_chart_singleton]
  exact measure_singleton _


/-- The normalized Haar density in the Pauli-normalized logarithmic coordinates. -/
def haarJacobian (a : Vector) : ℝ := Real.sinc ‖a‖^2/(2*Real.pi^2)

/-- Logarithmic Haar measure is supported on the open ball of radius pi. -/
def logHaar : Measure Vector := (volume.restrict (Metric.ball 0 Real.pi)).withDensity
  (fun a => ENNReal.ofReal (haarJacobian a))

theorem haar_expChart_image {s : Set Vector} (hs : MeasurableSet s)
    (hball : s⊆Metric.ball 0 Real.pi) :
    su2Haar (expChart '' s)=∫⁻ a in s,ENNReal.ofReal (haarJacobian a) := by
  have hm : MeasurableSet (expChart '' s) := hs.image_of_continuousOn_injOn
    continuous_expChart.continuousOn (by
      intro a ha b hb h
      have he := congrArg logChart h
      simpa only [logChart_expChart (by simpa using hball ha),
        logChart_expChart (by simpa using hball hb)] using he)
  have hp : sphereHomeomorph.symm ⁻¹' (expChart '' s)=expSphere '' s := by
    ext q
    constructor
    · rintro ⟨a,ha,he⟩
      refine ⟨a,ha,?_⟩
      exact (congrArg sphereHomeomorph he).trans (sphereHomeomorph.apply_symm_apply q)
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,ha,(sphereHomeomorph.symm_apply_apply (expChart a)).symm⟩
  have he := congrArg (fun μ : Measure SU2 => μ (expChart '' s)) spherePush_eq_haar
  rw [spherePush,Measure.map_apply sphereHomeomorph.symm.measurable hm,hp,
    sphere_expSphere_image hs hball,Measure.smul_apply,smul_eq_mul] at he
  simp_rw [haarJacobian,ENNReal.ofReal_div_of_pos (by positivity : 0<2*Real.pi^2),div_eq_mul_inv]
  rw [lintegral_mul_const _ (by fun_prop),he,mul_comm,ENNReal.inv_mul_cancel_left
    (by positivity) ENNReal.ofReal_ne_top]

/-- Exact change of variables, including the normalization and excluded antipode. -/
theorem map_expChart_logHaar : logHaar.map expChart=su2Haar := by
  apply Measure.ext
  intro t ht
  let s := expChart ⁻¹' t ∩ Metric.ball (0:Vector) Real.pi
  have hs : MeasurableSet s := (continuous_expChart.measurable ht).inter measurableSet_ball
  have hb : s⊆Metric.ball 0 Real.pi := Set.inter_subset_right
  have hμ : su2Haar (expChart '' s)=su2Haar t := by
    apply measure_congr
    filter_upwards [ae_mem_log_chart] with U hU
    apply propext
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha.1
    · intro hUt
      refine ⟨logChart U,⟨?_,?_⟩,expChart_logChart U hU⟩
      · change expChart (logChart U)∈t
        rw [expChart_logChart U hU]
        exact hUt
      · simpa only [Metric.mem_ball,dist_zero_right,norm_logChart U hU] using
          Real.arccos_lt_pi.mpr hU
  rw [Measure.map_apply continuous_expChart.measurable ht,logHaar,
    withDensity_apply _ (continuous_expChart.measurable ht),
    Measure.restrict_restrict (continuous_expChart.measurable ht)]
  exact (haar_expChart_image hs hb).symm.trans hμ

instance logHaar_probability : IsProbabilityMeasure logHaar where
  measure_univ := by
    have h := congrArg (fun μ : Measure SU2 => μ Set.univ) map_expChart_logHaar
    simpa only [Measure.map_apply continuous_expChart.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ] using h

@[simp] theorem haarJacobian_nonneg (a : Vector) : 0≤haarJacobian a := by
  unfold haarJacobian
  positivity

theorem haarJacobian_pos {a : Vector} (ha : ‖a‖<Real.pi) : 0<haarJacobian a := by
  unfold haarJacobian
  exact div_pos (sq_pos_of_pos (sinc_pos (norm_nonneg a) ha)) (by positivity)

@[fun_prop] theorem continuous_haarJacobian : Continuous haarJacobian := by
  unfold haarJacobian
  fun_prop

/-! ## Finite products of logarithmic coordinates -/

def productJacobian {ι : Type*} [Fintype ι] (A : ι → Vector) : ℝ := ∏ i,haarJacobian (A i)

def logDomain (ι : Type*) : Set (ι → Vector) := Set.univ.pi (fun _ => Metric.ball 0 Real.pi)

theorem integrable_haarJacobian_restrict (s : Set Vector) :
    Integrable haarJacobian (volume.restrict (s∩Metric.ball 0 Real.pi)) := by
  exact (continuous_haarJacobian.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Vector) Real.pi)).mono_set
      (Set.inter_subset_right.trans Metric.ball_subset_closedBall)

theorem pi_logHaar_eq (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι => logHaar)=
      (volume.restrict (logDomain ι)).withDensity (fun A => ENNReal.ofReal (productJacobian A)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    Measure.restrict_restrict (MeasurableSet.univ_pi hs)]
  change (∫⁻ A in Set.univ.pi s ∩ Set.univ.pi (fun _ : ι => Metric.ball (0:Vector) Real.pi),
    ENNReal.ofReal (∏ i,haarJacobian (A i)))=_
  rw [←Set.pi_inter_distrib,volume_pi,Measure.restrict_pi_pi]
  rw [←ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun i => integrable_haarJacobian_restrict (s i)))
    (ae_of_all _ (fun A => Finset.prod_nonneg (fun i _ => haarJacobian_nonneg (A i))))]
  rw [integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (fun a => haarJacobian_nonneg a))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [logHaar,withDensity_apply _ (hs i),Measure.restrict_restrict (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_haarJacobian_restrict (s i))
    (ae_of_all _ haarJacobian_nonneg)

theorem measurePreserving_expChart : MeasurePreserving expChart logHaar su2Haar :=
  ⟨continuous_expChart.measurable,map_expChart_logHaar⟩

theorem measurePreserving_pi_expChart (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun A : ι → Vector => fun i => expChart (A i))
      (Measure.pi (fun _ => logHaar)) (volume : Measure (ι → SU2)) :=
  measurePreserving_pi (fun _ => logHaar) (fun _ => su2Haar) (fun _ => measurePreserving_expChart)

theorem productJacobian_pos {ι : Type*} [Fintype ι] {A : ι → Vector}
    (hA : A∈logDomain ι) : 0<productJacobian A := by
  apply Finset.prod_pos
  intro i hi
  exact haarJacobian_pos (by simpa using hA i (Set.mem_univ i))

theorem log_productJacobian {ι : Type*} [Fintype ι] {A : ι → Vector}
    (hA : A∈logDomain ι) : Real.log (productJacobian A)=∑ i,Real.log (haarJacobian (A i)) := by
  unfold productJacobian
  exact Real.log_prod (fun i hi => (haarJacobian_pos (by simpa using hA i (Set.mem_univ i))).ne')

@[simp] theorem quaternion_one : quaternion (1:SU2WilsonBlockPilot.SU2)=1 := by
  apply Quaternion.ext <;> simp [quaternion]

@[simp] theorem quaternion_inv (U : SU2WilsonBlockPilot.SU2) : quaternion U⁻¹=(quaternion U)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [←quaternion_mul,mul_inv_cancel,quaternion_one]

theorem scalar_eq_quaternion_re (U : SU2WilsonBlockPilot.SU2) :
    SU2WilsonBlockIntegration.Thermal.scalar U=(quaternion U).re := by
  rw [SU2WilsonBlockIntegration.Thermal.scalar_entry]
  rfl

/-! ## Quantitative derivatives of the noncommutative exponential -/

theorem norm_expSeries (n : ℕ) : ‖NormedSpace.expSeries ℝ ℍ n‖=(n.factorial:ℝ)⁻¹ := by
  apply le_antisymm
  · have h := (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℍ).opNorm_smul_le
      ((n.factorial:ℝ)⁻¹)
    have he : ‖(n.factorial:ℝ)⁻¹‖*‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℍ‖=(n.factorial:ℝ)⁻¹ := by
      rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin,mul_one,norm_inv,Real.norm_natCast]
    exact h.trans_eq he
  · have h := (NormedSpace.expSeries ℝ ℍ n).le_opNorm (fun _ => (1:ℍ))
    simpa [NormedSpace.expSeries,smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply] using h

theorem norm_exp_changeOrigin (x : ℍ) (k : ℕ) :
    ‖(NormedSpace.expSeries ℝ ℍ).changeOrigin x k‖ ≤ Real.exp ‖x‖/(k.factorial:ℝ) := by
  let p := NormedSpace.expSeries ℝ ℍ
  have hr : (‖x‖₊:ℝ≥0∞)<p.radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact ENNReal.coe_lt_top
  have hs := p.changeOriginSeries_summable_aux₂ hr k
  have h := p.nnnorm_changeOrigin_le k hr
  have h' := NNReal.coe_le_coe.mpr h
  simp only [NNReal.coe_tsum,NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm] at h'
  have hs' := NNReal.summable_coe.mpr hs
  simp only [NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm] at hs'
  rw [hs'.tsum_sigma' (fun _ => (hasSum_fintype _).summable)] at h'
  have hsum (l : ℕ) : (∑' c : {s : Finset (Fin (k+l)) // s.card=l}, ‖p (k+l)‖*‖x‖^l)=
      ((k+l).choose l:ℝ)*(‖p (k+l)‖*‖x‖^l) := by
    rw [tsum_fintype]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_finset_len,Fintype.card_fin]
  simp_rw [hsum] at h'
  have he (l : ℕ) : ((k+l).choose l:ℝ)*‖p (k+l)‖*‖x‖^l=
      (k.factorial:ℝ)⁻¹*((l.factorial:ℝ)⁻¹*‖x‖^l) := by
    rw [norm_expSeries]
    have hf := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l k)
    simp only [Nat.add_sub_cancel_right] at hf
    have hf' : ((k+l).choose l:ℝ)*(l.factorial:ℝ)*(k.factorial:ℝ)=((k+l).factorial:ℝ) := by
      exact_mod_cast hf
    have hk : (k.factorial:ℝ)≠0 := by positivity
    have hl : (l.factorial:ℝ)≠0 := by positivity
    have hkl : ((k+l).factorial:ℝ)≠0 := by positivity
    field_simp
    calc
      _ = (((k+l).choose l:ℝ)*(l.factorial:ℝ)*(k.factorial:ℝ))*‖x‖^l := by ring
      _ = _ := by rw [hf']
  simp only [mul_assoc] at he
  simp_rw [he] at h'
  rw [tsum_mul_left] at h'
  have ht : (∑' l : ℕ, (l.factorial:ℝ)⁻¹*‖x‖^l)=Real.exp ‖x‖ := by
    simpa only [smul_eq_mul,←Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) ‖x‖).tsum_eq
  rw [ht] at h'
  simpa only [div_eq_mul_inv,mul_comm] using h'

theorem norm_iteratedFDeriv_exp_le (x : ℍ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (NormedSpace.exp : ℍ → ℍ) x‖ ≤ Real.exp ‖x‖ := by
  have hp := (NormedSpace.exp_hasFPowerSeriesOnBall (𝕂:=ℝ) (𝔸:=ℍ)).changeOrigin
    (y:=x) (by exact ENNReal.coe_lt_top)
  simp only [zero_add] at hp
  apply ContinuousMultilinearMap.opNorm_le_bound (Real.exp_pos _).le
  intro v
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    ‖∑ σ : Equiv.Perm (Fin n), (NormedSpace.expSeries ℝ ℍ).changeOrigin x n (fun i => v (σ i))‖ ≤
        ∑ σ : Equiv.Perm (Fin n), ‖(NormedSpace.expSeries ℝ ℍ).changeOrigin x n (fun i => v (σ i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (Real.exp ‖x‖/(n.factorial:ℝ))*(∏ i,‖v i‖) := by
      apply Finset.sum_le_sum
      intro σ hσ
      calc
        _ ≤ ‖(NormedSpace.expSeries ℝ ℍ).changeOrigin x n‖*(∏ i,‖v (σ i)‖) :=
          ((NormedSpace.expSeries ℝ ℍ).changeOrigin x n).le_opNorm _
        _ = ‖(NormedSpace.expSeries ℝ ℍ).changeOrigin x n‖*(∏ i,‖v i‖) := by
          rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (norm_exp_changeOrigin x n)
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      field_simp

open scoped ContDiff

theorem contDiff_quaternion_exp : ContDiff ℝ ω (NormedSpace.exp : ℍ → ℍ) :=
  contDiff_iff_contDiffAt.mpr (fun x => (NormedSpace.exp_analytic (𝕂:=ℝ) x).contDiffAt)

theorem norm_iteratedFDeriv_exp_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℍ) (hL : ‖L‖≤1) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => NormedSpace.exp (L y)) x‖ ≤ Real.exp ‖L x‖ := by
  change ‖iteratedFDeriv ℝ n ((NormedSpace.exp : ℍ → ℍ) ∘ L) x‖≤_
  rw [L.iteratedFDeriv_comp_right contDiff_quaternion_exp x (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (NormedSpace.exp : ℍ → ℍ) (L x)‖*(∏ _i : Fin n,‖L‖) :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ Real.exp ‖L x‖*1 := by
      apply mul_le_mul (norm_iteratedFDeriv_exp_le (L x) n)
      · exact Finset.prod_le_one (fun _ _ => norm_nonneg L) (fun _ _ => hL)
      · exact Finset.prod_nonneg (fun _ _ => norm_nonneg L)
      · exact (Real.exp_pos _).le
    _ = _ := mul_one _

theorem norm_iteratedFDeriv_mul_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℍ} (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g)
    {a b C D : ℝ} (ha : 0≤a) (_hb : 0≤b) (hC : 0≤C) (_hD : 0≤D) (x : E)
    (hfb : ∀ n,‖iteratedFDeriv ℝ n f x‖≤a^n*C)
    (hgb : ∀ n,‖iteratedFDeriv ℝ n g x‖≤b^n*D) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y*g y) x‖≤(a+b)^n*(C*D) := by
  apply (norm_iteratedFDeriv_mul_le hf hg x (by simp : (n:ℕ∞ω)≤ω)).trans
  calc
    _ ≤ ∑ i∈Finset.range (n+1), (n.choose i:ℝ)*(a^i*C)*(b^(n-i)*D) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i) (by positivity)) (hgb (n-i))
        (norm_nonneg _) (by positivity)
    _ = (∑ i∈Finset.range (n+1), a^i*b^(n-i)*(n.choose i:ℝ))*(C*D) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [←add_pow]

/-! ## Curvature of the normalized logarithmic Haar density

The radial sinc factor is recovered from a trace of the derivative of the
quaternion exponential. This proves smoothness and derivative bounds at
the center without differentiating the norm there.
-/

open scoped Topology

theorem norm_imaginaryL_le : ‖imaginaryL‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  simp only [imaginaryL_apply,norm_imaginary,one_mul]
  exact le_rfl

theorem norm_realCLM_le : ‖realCLM‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [realCLM_apply,one_mul,Real.norm_eq_abs]
  have hq : q.re^2+q.imI^2+q.imJ^2+q.imK^2=‖q‖^2 := by
    rw [pow_two (‖q‖),←Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  have : q.re^2≤‖q‖^2 := by nlinarith [sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK]
  nlinarith [sq_abs q.re,abs_nonneg q.re,norm_nonneg q]

/-- Trace of a real three-dimensional tangent endomorphism. -/
def vectorTrace : (Vector →L[ℝ] Vector) →L[ℝ] ℝ :=
  (show (Vector →L[ℝ] Vector) →ₗ[ℝ] ℝ from
    {toFun := fun L => ∑ i : Fin 3,(L (EuclideanSpace.basisFun _ ℝ i)) i
     map_add' := by intro L M;simp [Finset.sum_add_distrib]
     map_smul' := by intro c L;simp [Finset.mul_sum]}).toContinuousLinearMap

@[simp] theorem vectorTrace_apply (L : Vector →L[ℝ] Vector) :
    vectorTrace L=∑ i : Fin 3,(L (EuclideanSpace.basisFun _ ℝ i)) i := rfl

theorem norm_vectorTrace_le : ‖vectorTrace‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro L
  rw [Real.norm_eq_abs,vectorTrace_apply]
  calc
    _ ≤ ∑ i : Fin 3,|(L (EuclideanSpace.basisFun _ ℝ i)) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3,‖L‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖L (EuclideanSpace.basisFun _ ℝ i)‖ := by
          rw [←Real.norm_eq_abs]
          exact PiLp.norm_apply_le (L (EuclideanSpace.basisFun _ ℝ i)) i
        _ ≤ ‖L‖*‖EuclideanSpace.basisFun _ ℝ i‖ := L.le_opNorm _
        _ = _ := by rw [(EuclideanSpace.basisFun _ ℝ).norm_eq_one,mul_one]
    _ = _ := by simp

theorem norm_vectorCLM_le : ‖vectorCLM‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul,vectorCLM_apply]
  have he := realVector.norm_map q
  have hsq := congrArg (fun x : ℝ => x^2) he
  rw [WithLp.prod_norm_sq_eq_of_L2] at hsq
  change ‖q.re‖^2+‖vectorL q‖^2=‖q‖^2 at hsq
  nlinarith [sq_nonneg ‖q.re‖,norm_nonneg (vectorL q),norm_nonneg q]

def expVector (a : Vector) : Vector := vectorCLM (NormedSpace.exp (imaginary a))

theorem contDiff_expVector : ContDiff ℝ ω expVector :=
  vectorCLM.contDiff.comp (contDiff_quaternion_exp.comp imaginaryL.contDiff)

theorem hasFDerivAt_expVector (a : Vector) :
    HasFDerivAt expVector (vectorCLM.comp ((polarDerivative ((1:ℍ)+imaginary a)).comp imaginaryL)) a := by
  have hi : HasFDerivAt (fun b : Vector => (1:ℍ)+imaginary b) imaginaryL a := by
    convert! (imaginaryL.hasFDerivAt (x := a)).const_add (1:ℍ) using 1
  have he := (hasFDerivAt_polarExp ((1:ℍ)+imaginary a)).comp a hi
  have hv := vectorCLM.hasFDerivAt.comp a he
  convert! hv using 1
  funext b
  simp [expVector,polarExp]

theorem trace_expVector (a : Vector) :
    vectorTrace (fderiv ℝ expVector a)=Real.cos ‖a‖+2*Real.sinc ‖a‖ := by
  rw [(hasFDerivAt_expVector a).fderiv,vectorTrace_apply]
  have he (i : Fin 3) :
      ((vectorCLM.comp ((polarDerivative ((1:ℍ)+imaginary a)).comp imaginaryL))
        (EuclideanSpace.basisFun _ ℝ i)) i=
        Real.sinc ‖a‖ + ((‖a‖*Real.cos ‖a‖-Real.sin ‖a‖)/‖a‖^3)*(a i)^2 := by
    simp only [ContinuousLinearMap.comp_apply,vectorCLM_apply,imaginaryL_apply,
      polarDerivative,map_add,show vectorL (1:ℍ)=0 from vectorL_real 1,vectorL_imaginary,zero_add,
      Quaternion.re_add,Quaternion.re_one,imaginary_re,add_zero]
    rw [radialLinear_apply]
    simp only [imaginary_re,vectorL_imaginary,map_add,vectorL_real,zero_add,mul_zero,zero_smul,
      one_mul,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [real_inner_comm,EuclideanSpace.basisFun_inner]
    simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.single_apply,ite_true]
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,←EuclideanSpace.real_norm_sq_eq]
  by_cases ha : ‖a‖=0
  · norm_num [ha]
  · rw [Real.sinc_of_ne_zero ha]
    field_simp
    ring

/-- The smooth radial factor is recovered from a derivative of the actual exponential map. -/
theorem sinc_norm_eq_trace (a : Vector) :
    Real.sinc ‖a‖=(vectorTrace (fderiv ℝ expVector a)-realCLM (NormedSpace.exp (imaginary a)))/2 := by
  rw [trace_expVector]
  have he : realCLM (NormedSpace.exp (imaginary a))=Real.cos ‖a‖ := by
    rw [realCLM_apply,←quaternion_expChart,←scalar_eq_quaternion_re,scalar_expChart]
  rw [he]
  ring

@[fun_prop] theorem contDiff_sinc_norm : ContDiff ℝ ω (fun a : Vector => Real.sinc ‖a‖) := by
  have he : (fun a : Vector => Real.sinc ‖a‖)=
      (fun a => (vectorTrace (fderiv ℝ expVector a)-realCLM (NormedSpace.exp (imaginary a)))/2) :=
    funext sinc_norm_eq_trace
  rw [he]
  exact ((vectorTrace.contDiff.comp (contDiff_expVector.fderiv_right (by simp))).sub
    (realCLM.contDiff.comp (contDiff_quaternion_exp.comp imaginaryL.contDiff))).div_const 2

theorem norm_iteratedFDeriv_expVector_le (a : Vector) (k : ℕ) :
    ‖iteratedFDeriv ℝ k expVector a‖≤Real.exp ‖a‖ := by
  have h := vectorCLM.norm_iteratedFDeriv_comp_left (x := a)
    (contDiff_quaternion_exp.comp imaginaryL.contDiff).contDiffAt (by simp : (k:ℕ∞ω)≤ω)
  refine h.trans ?_
  have hd := norm_iteratedFDeriv_exp_comp_le imaginaryL norm_imaginaryL_le a k
  rw [imaginaryL_apply,norm_imaginary] at hd
  exact (mul_le_mul norm_vectorCLM_le hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Uniform all-order radial-factor bounds obtained without differentiating the norm at zero. -/
theorem norm_iteratedFDeriv_sinc_norm_le (a : Vector) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun a : Vector => Real.sinc ‖a‖) a‖≤2*Real.exp ‖a‖ := by
  let f := fun a => vectorTrace (fderiv ℝ expVector a)
  let g := fun a => realCLM (NormedSpace.exp (imaginary a))
  have hf : ContDiff ℝ ω f := vectorTrace.contDiff.comp (contDiff_expVector.fderiv_right (by simp))
  have hg : ContDiff ℝ ω g := realCLM.contDiff.comp (contDiff_quaternion_exp.comp imaginaryL.contDiff)
  have hfb : ‖iteratedFDeriv ℝ k f a‖≤3*Real.exp ‖a‖ := by
    have h := vectorTrace.norm_iteratedFDeriv_comp_left (x := a)
      (contDiff_expVector.fderiv_right (by simp : ω+1≤ω)).contDiffAt (by simp : (k:ℕ∞ω)≤ω)
    rw [norm_iteratedFDeriv_fderiv] at h
    exact h.trans (mul_le_mul norm_vectorTrace_le (norm_iteratedFDeriv_expVector_le a (k+1))
      (norm_nonneg _) (by norm_num))
  have hgb : ‖iteratedFDeriv ℝ k g a‖≤Real.exp ‖a‖ := by
    have h := realCLM.norm_iteratedFDeriv_comp_left (x := a)
      (contDiff_quaternion_exp.comp imaginaryL.contDiff).contDiffAt (by simp : (k:ℕ∞ω)≤ω)
    have hd := norm_iteratedFDeriv_exp_comp_le imaginaryL norm_imaginaryL_le a k
    rw [imaginaryL_apply,norm_imaginary] at hd
    exact h.trans ((mul_le_mul norm_realCLM_le hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have he : (fun a : Vector => Real.sinc ‖a‖)=(1/2:ℝ) • (f-g) := by
    funext a
    rw [sinc_norm_eq_trace]
    change (f a-g a)/2=(1/2)*(f a-g a)
    ring
  rw [he,iteratedFDeriv_const_smul_apply (f := f-g) ((hf.sub hg).of_le (by simp)).contDiffAt,
    iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt,norm_smul]
  have hh := norm_sub_le (iteratedFDeriv ℝ k f a) (iteratedFDeriv ℝ k g a)
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  nlinarith

theorem sinc_norm_lower {a : Vector} (ha : ‖a‖≤1) : (5:ℝ)/6≤Real.sinc ‖a‖ := by
  by_cases hz : ‖a‖=0
  · simp [hz]
    norm_num
  have hn : 0<‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  rw [Real.sinc_of_ne_zero hz]
  apply (le_div_iff₀ hn).mpr
  have hs := Real.sin_ge_sub_cube (norm_nonneg a)
  have hsq : ‖a‖^2≤1 := by nlinarith [norm_nonneg a]
  have hc : ‖a‖^3≤‖a‖ := by nlinarith [mul_le_mul_of_nonneg_right hsq (norm_nonneg a)]
  linarith

/-- A general logarithmic Hessian estimate; all derivatives are actual Frechet derivatives. -/
theorem norm_hessian_log_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E} (hx : f x≠0) :
    ‖iteratedFDeriv ℝ 2 (fun y => Real.log (f y)) x‖≤
      |f x|⁻¹*‖iteratedFDeriv ℝ 2 f x‖+|f x|⁻¹^2*‖fderiv ℝ f x‖^2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by decide)
  have hd' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by decide : (1:ℕ∞ω)+1≤2)).differentiable (by decide)
  have hi := (hasDerivAt_inv hx).comp_hasFDerivAt x (hd x).hasFDerivAt
  have hp := hi.smul (hd' x).hasFDerivAt
  have he : fderiv ℝ (fun y => Real.log (f y)) =ᶠ[𝓝 x]
      (fun y => (f y)⁻¹ • fderiv ℝ f y) := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hx] with y hy
    exact fderiv.log (hd y) hy
  change HasFDerivAt (fun y => (f y)⁻¹ • fderiv ℝ f y)
    ((f x)⁻¹ • fderiv ℝ (fderiv ℝ f) x +
      (-(f x^2)⁻¹ • fderiv ℝ f x).smulRight (fderiv ℝ f x)) x at hp
  rw [←norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,he.fderiv_eq,hp.fderiv]
  calc
    _ ≤ ‖(f x)⁻¹ • fderiv ℝ (fderiv ℝ f) x‖+
      ‖(-(f x^2)⁻¹ • fderiv ℝ f x).smulRight (fderiv ℝ f x)‖ := norm_add_le _ _
    _ ≤ ‖(f x)⁻¹‖*‖fderiv ℝ (fderiv ℝ f) x‖+
      ‖(-(f x^2)⁻¹ • fderiv ℝ f x).smulRight (fderiv ℝ f x)‖ := by
      exact add_le_add (ContinuousLinearMap.opNorm_smul_le ((f x)⁻¹) (fderiv ℝ (fderiv ℝ f) x)) le_rfl
    _ = _ := by
      simp only [ContinuousLinearMap.norm_smulRight_apply,norm_smul,norm_inv,norm_neg,norm_pow,Real.norm_eq_abs]
      have hn : ‖fderiv ℝ (fderiv ℝ f) x‖=‖iteratedFDeriv ℝ 2 f x‖ := by
        rw [←norm_iteratedFDeriv_one (fderiv ℝ f),norm_iteratedFDeriv_fderiv]
      rw [hn]
      ring

/-- The one-link contribution of normalized Haar volume to the negative log density. -/
def haarPotential (a : Vector) : ℝ := -Real.log (haarJacobian a)

theorem haarPotential_eq {a : Vector} (ha : ‖a‖<Real.pi) :
    haarPotential a=Real.log (2*Real.pi^2)-2*Real.log (Real.sinc ‖a‖) := by
  have hs := sinc_pos (norm_nonneg a) ha
  rw [haarPotential,haarJacobian,Real.log_div (sq_pos_of_pos hs).ne' (by positivity),Real.log_pow]
  ring

theorem contDiffAt_haarPotential {a : Vector} (ha : ‖a‖<Real.pi) : ContDiffAt ℝ ω haarPotential a := by
  have hc : ContDiff ℝ ω haarJacobian := (contDiff_sinc_norm.pow 2).div_const _
  exact (hc.contDiffAt.log (haarJacobian_pos ha).ne').neg

/-- Exact derivatives after a continuous linear coordinate map, within the Haar chart. -/
lemma iteratedFDeriv_haarPotential_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Vector) (A : E) (k : ℕ) (hA : ‖L A‖<Real.pi) :
    iteratedFDeriv ℝ k (haarPotential ∘ L) A=
      (iteratedFDeriv ℝ k haarPotential (L A)).compContinuousLinearMap (fun _ => L) := by
  have hs : IsOpen (Metric.ball (0:Vector) Real.pi) :=Metric.isOpen_ball
  have hc : ContDiffOn ℝ ω haarPotential (Metric.ball (0:Vector) Real.pi) := by
    intro a ha
    exact (contDiffAt_haarPotential (by simpa only [Metric.mem_ball,dist_zero_right] using ha)).contDiffWithinAt
  have hp : IsOpen (L ⁻¹' Metric.ball (0:Vector) Real.pi) :=hs.preimage L.continuous
  have hm : L A∈Metric.ball (0:Vector) Real.pi :=by
    simpa only [Metric.mem_ball,dist_zero_right] using hA
  have h:=L.iteratedFDerivWithin_comp_right hc hs.uniqueDiffOn hp.uniqueDiffOn hm (by simp : (k:ℕ∞ω)≤ω)
  rw [iteratedFDerivWithin_of_isOpen k hp hm,iteratedFDerivWithin_of_isOpen k hs hm] at h
  exact h

theorem norm_haarPotential_hessian_le {a : Vector} (ha : ‖a‖≤1) :
    ‖iteratedFDeriv ℝ 2 haarPotential a‖≤64*Real.exp 2 := by
  have hpi : ‖a‖<Real.pi := ha.trans_lt (by linarith [Real.two_le_pi])
  have hs : (1:ℝ)/2≤Real.sinc ‖a‖ := by linarith [sinc_norm_lower ha]
  have hsp : 0<Real.sinc ‖a‖ := lt_of_lt_of_le (by norm_num) hs
  have hi : |Real.sinc ‖a‖|⁻¹≤2 := by
    rw [abs_of_pos hsp,←one_div]
    exact (one_div_le hsp (by norm_num : (0:ℝ)<2)).mpr hs
  have he1 : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
  have hd1 : ‖fderiv ℝ (fun a : Vector => Real.sinc ‖a‖) a‖≤2*Real.exp 1 := by
    rw [←norm_iteratedFDeriv_one]
    exact (norm_iteratedFDeriv_sinc_norm_le a 1).trans (by gcongr)
  have hd2 : ‖iteratedFDeriv ℝ 2 (fun a : Vector => Real.sinc ‖a‖) a‖≤2*Real.exp 1 :=
    (norm_iteratedFDeriv_sinc_norm_le a 2).trans (by gcongr)
  have hl := norm_hessian_log_le (contDiff_sinc_norm.of_le (by simp : (2:ℕ∞ω)≤ω)) hsp.ne'
  have hlb : ‖iteratedFDeriv ℝ 2 (fun a : Vector => Real.log (Real.sinc ‖a‖)) a‖≤20*(Real.exp 1)^2 := by
    have hprod := mul_le_mul hi hd2 (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
    have hip : |Real.sinc ‖a‖|⁻¹^2≤4 := by
      nlinarith [inv_nonneg.mpr (abs_nonneg (Real.sinc ‖a‖))]
    have hdp : ‖fderiv ℝ (fun a : Vector => Real.sinc ‖a‖) a‖^2≤(2*Real.exp 1)^2 := by
      nlinarith [norm_nonneg (fderiv ℝ (fun a : Vector => Real.sinc ‖a‖) a)]
    have hp := mul_le_mul hip hdp (sq_nonneg _) (by norm_num : (0:ℝ)≤4)
    calc
      _ ≤ |Real.sinc ‖a‖|⁻¹*‖iteratedFDeriv ℝ 2 (fun a : Vector => Real.sinc ‖a‖) a‖+
          |Real.sinc ‖a‖|⁻¹^2*‖fderiv ℝ (fun a : Vector => Real.sinc ‖a‖) a‖^2 := hl
      _ ≤ 2*(2*Real.exp 1)+4*(2*Real.exp 1)^2 := add_le_add hprod hp
      _ ≤ _ := by nlinarith only [he1]

  have he : haarPotential =ᶠ[𝓝 a]
      (fun b : Vector => Real.log (2*Real.pi^2)-2*Real.log (Real.sinc ‖b‖)) := by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hpi] with b hb
    exact haarPotential_eq hb
  have hlog : ContDiffAt ℝ 2 (fun b : Vector => Real.log (Real.sinc ‖b‖)) a :=
    (contDiff_sinc_norm.contDiffAt.log hsp.ne').of_le (by simp)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  change ‖iteratedFDeriv ℝ 2 ((fun _ : Vector => Real.log (2*Real.pi^2))-
    (fun b : Vector => 2*Real.log (Real.sinc ‖b‖))) a‖≤_
  rw [iteratedFDeriv_sub_apply (g := fun b : Vector => 2*Real.log (Real.sinc ‖b‖))
    contDiffAt_const (contDiffAt_const.mul hlog),
    iteratedFDeriv_const_of_ne (by decide : 2≠0),Pi.zero_apply,zero_sub,norm_neg]
  have hc : iteratedFDeriv ℝ 2 (fun b : Vector => 2*Real.log (Real.sinc ‖b‖)) a=
      (2:ℝ) • iteratedFDeriv ℝ 2 (fun b : Vector => Real.log (Real.sinc ‖b‖)) a :=
    by simpa only [smul_eq_mul] using (iteratedFDeriv_const_smul_apply' (a := (2:ℝ)) hlog)
  rw [hc]
  have hsm := (iteratedFDeriv ℝ 2 (fun b : Vector => Real.log (Real.sinc ‖b‖)) a).opNorm_smul_le (2:ℝ)
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsm
  have hexp : (Real.exp 1)^2=Real.exp 2 := by rw [pow_two,←Real.exp_add];norm_num
  rw [←hexp]
  calc
    _ ≤ 2*‖iteratedFDeriv ℝ 2 (fun b : Vector => Real.log (Real.sinc ‖b‖)) a‖ := hsm
    _ ≤ 2*(20*(Real.exp 1)^2) := mul_le_mul_of_nonneg_left hlb (by norm_num)
    _ ≤ _ := by nlinarith only [sq_nonneg (Real.exp 1)]

private theorem real_log_iterated_succ (k : ℕ) (x : ℝ) :
    iteratedDeriv (k+1) Real.log x=(-1:ℝ)^k*(k.factorial:ℝ)*x^(-(k:ℤ)-1) := by
  rw [iteratedDeriv_succ',Real.deriv_log',iteratedDeriv_eq_iterate,iter_deriv_inv]
  congr 2; omega

private theorem norm_log_derivatives_le {x : ℝ} (hx : (1:ℝ)/2≤x) (hx1 : x≤1) (k : ℕ) (hk : k≤3) :
    ‖iteratedFDeriv ℝ k Real.log x‖≤16 := by
  have hp : 0<x := lt_of_lt_of_le (by norm_num) hx
  have hi : x⁻¹≤2 := (inv_le_comm₀ hp (by norm_num)).mpr (by simpa using hx)
  have hi0 : 0≤x⁻¹ := (inv_pos.mpr hp).le
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases k
  · rw [iteratedDeriv_zero,Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos hp.le hx1)]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hlog
    linarith
  · rw [real_log_iterated_succ 0]
    norm_num only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,Int.natCast_zero,neg_zero,zero_sub,zpow_neg_one]
    rw [Real.norm_eq_abs,abs_of_nonneg hi0]
    linarith
  · have he2 : iteratedDeriv 2 Real.log x=-(x⁻¹)^2 := by
      rw [show (2:ℕ)=1+1 by rfl,real_log_iterated_succ 1]
      norm_num [zpow_neg,inv_pow]
    rw [he2,norm_neg,norm_pow,Real.norm_eq_abs,abs_of_nonneg hi0]
    have hh := pow_le_pow_left₀ hi0 hi 2
    norm_num at hh
    have hh' : x⁻¹^2≤4 := by simpa using hh
    linarith only [hh']
  · have he3 : iteratedDeriv 3 Real.log x=2*(x⁻¹)^3 := by
      rw [show (3:ℕ)=2+1 by rfl,real_log_iterated_succ 2]
      norm_num [zpow_neg,inv_pow]
    rw [he3,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hh := pow_le_pow_left₀ hi0 hi 3
    norm_num at hh
    have hh' : x⁻¹^3≤8 := by simpa using hh
    linarith only [hh']

private theorem norm_log_sinc_third_le {a : Vector} (ha : ‖a‖≤1) :
    ‖iteratedFDeriv ℝ 3 (fun a : Vector => Real.log (Real.sinc ‖a‖)) a‖≤768*Real.exp 3 := by
  let s := Metric.ball (0:Vector) 2
  let t := Ioi (0:ℝ)
  let f := fun a : Vector => Real.sinc ‖a‖
  have ha' : a∈s := by change dist a 0<2;rw [dist_zero_right];linarith
  have hmap : MapsTo f s t := by
    intro b hb
    change 0<Real.sinc ‖b‖
    have hb' : ‖b‖<2 := by simpa only [s,Metric.mem_ball,dist_zero_right] using hb
    exact sinc_pos (norm_nonneg b) (hb'.trans_le Real.two_le_pi)
  have hg : ContDiffOn ℝ ω Real.log t := by
    intro x hx
    exact (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt
  have hC : ∀ i,i≤3 → ‖iteratedFDerivWithin ℝ i Real.log t (f a)‖≤16 := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hmap ha')]
    exact norm_log_derivatives_le (by linarith [sinc_norm_lower ha]) (Real.sinc_le_one _) i hi
  have he : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
  have hD : ∀ i,1 ≤ i → i≤3 → ‖iteratedFDerivWithin ℝ i f s a‖≤(2*Real.exp 1)^i := by
    intro i hi hi3
    rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball ha']
    have hb : ‖iteratedFDeriv ℝ i f a‖≤2*Real.exp 1 := (norm_iteratedFDeriv_sinc_norm_le a i).trans (by gcongr)
    refine hb.trans ?_
    exact le_self_pow₀ (by linarith : 1≤2*Real.exp 1) (by omega)
  have hh := norm_iteratedFDerivWithin_comp_le hg contDiff_sinc_norm.contDiffOn
    (by simp : (3:ℕ∞ω)≤ω) isOpen_Ioi.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hmap ha' hC hD
  rw [iteratedFDerivWithin_of_isOpen 3 Metric.isOpen_ball ha'] at hh
  have hexp : (Real.exp 1)^3=Real.exp 3 := by rw [←Real.exp_nat_mul];norm_num
  change ‖iteratedFDeriv ℝ 3 (fun a : Vector => Real.log (Real.sinc ‖a‖)) a‖≤_ at hh
  convert! hh using 1; norm_num; nlinarith only [hexp]

/-- Explicit third-order curvature of the normalized Haar contribution, including the center. -/
theorem norm_haarPotential_third_le {a : Vector} (ha : ‖a‖≤1) :
    ‖iteratedFDeriv ℝ 3 haarPotential a‖≤2048*Real.exp 3 := by
  have hpi : ‖a‖<Real.pi := ha.trans_lt (by linarith [Real.two_le_pi])
  have hsp := sinc_pos (norm_nonneg a) hpi
  have he : haarPotential =ᶠ[𝓝 a]
      (fun b : Vector => Real.log (2*Real.pi^2)-2*Real.log (Real.sinc ‖b‖)) := by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hpi] with b hb
    exact haarPotential_eq hb
  have hlog : ContDiffAt ℝ 3 (fun b : Vector => Real.log (Real.sinc ‖b‖)) a :=
    (contDiff_sinc_norm.contDiffAt.log hsp.ne').of_le (by simp)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) 3).eq_of_nhds]
  change ‖iteratedFDeriv ℝ 3 ((fun _ : Vector => Real.log (2*Real.pi^2))-
    (fun b : Vector => 2*Real.log (Real.sinc ‖b‖))) a‖≤_
  rw [iteratedFDeriv_sub_apply (g := fun b : Vector => 2*Real.log (Real.sinc ‖b‖))
    contDiffAt_const (contDiffAt_const.mul hlog),
    iteratedFDeriv_const_of_ne (by decide : 3≠0),Pi.zero_apply,zero_sub,norm_neg]
  have hc : iteratedFDeriv ℝ 3 (fun b : Vector => 2*Real.log (Real.sinc ‖b‖)) a=
      (2:ℝ) • iteratedFDeriv ℝ 3 (fun b : Vector => Real.log (Real.sinc ‖b‖)) a :=
    by simpa only [smul_eq_mul] using (iteratedFDeriv_const_smul_apply' (a := (2:ℝ)) hlog)
  rw [hc]
  have hsm := (iteratedFDeriv ℝ 3 (fun b : Vector => Real.log (Real.sinc ‖b‖)) a).opNorm_smul_le (2:ℝ)
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsm
  have hh := norm_log_sinc_third_le ha
  calc
    _ ≤ 2*‖iteratedFDeriv ℝ 3 (fun b : Vector => Real.log (Real.sinc ‖b‖)) a‖ := hsm
    _ ≤ 2*(768*Real.exp 3) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ ≤ _ := by nlinarith only [Real.exp_pos 3]

theorem haarPotential_minimum {a : Vector} (ha : ‖a‖<Real.pi) : haarPotential 0≤haarPotential a := by
  rw [haarPotential_eq (by simpa using Real.pi_pos),haarPotential_eq ha]
  simp only [norm_zero,Real.sinc_zero,Real.log_one,mul_zero,sub_zero]
  have hl := Real.log_nonpos (sinc_pos (norm_nonneg a) ha).le (Real.sinc_le_one ‖a‖)
  linarith


open SU2WilsonBlockPilot
open Mettapedia.ProbabilityTheory.ConditionalMoments

def chartBall (r : ℝ) : Set SU2 := expChart '' Metric.ball (0 : Vector) r
lemma measurableSet_chartBall {r : ℝ} (hrπ : r≤Real.pi) : MeasurableSet (chartBall r) := by
  apply measurableSet_ball.image_of_continuousOn_injOn continuous_expChart.continuousOn
  intro a ha b hb h
  have ha' : ‖a‖<Real.pi := (show ‖a‖<r by simpa using ha).trans_le hrπ
  have hb' : ‖b‖<Real.pi := (show ‖b‖<r by simpa using hb).trans_le hrπ
  simpa only [logChart_expChart ha',logChart_expChart hb'] using congrArg logChart h

lemma logHaar_ae_chart : ∀ᵐa ∂logHaar,‖a‖<Real.pi := by
  have hac : logHaar≪(volume.restrict (Metric.ball (0:Vector) Real.pi)) :=
    withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (ae_restrict_mem measurableSet_ball)] with a ha
  simpa only [Metric.mem_ball,dist_zero_right] using ha

lemma expChart_mem_chartBall_iff {r : ℝ} (hrπ : r≤Real.pi) {a : Vector}
    (ha : ‖a‖<Real.pi) : expChart a∈chartBall r ↔ ‖a‖<r := by
  constructor
  · rintro ⟨b,hb,he⟩
    have hb' : ‖b‖<r := by simpa using hb
    have he' : b=a := by
      simpa only [logChart_expChart (hb'.trans_le hrπ),logChart_expChart ha] using congrArg logChart he
    exact he' ▸ hb'
  · intro har
    exact ⟨a,by simpa using har,rfl⟩

lemma chartBall_preimage_ae {r : ℝ} (hrπ : r≤Real.pi) :
    expChart ⁻¹' chartBall r=ᵐ[logHaar] Metric.ball (0 : Vector) r := by
  filter_upwards [logHaar_ae_chart] with a ha
  apply propext
  change expChart a∈chartBall r ↔ a∈Metric.ball 0 r
  simpa only [Metric.mem_ball,dist_zero_right] using expChart_mem_chartBall_iff hrπ ha

lemma logHaar_ball_pos {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    0<logHaar (Metric.ball (0 : Vector) r) := by
  have hsub : Metric.ball (0:Vector) r⊆Metric.ball 0 Real.pi := Metric.ball_subset_ball hrπ
  have hac : (volume.restrict (Metric.ball (0:Vector) Real.pi))≪logHaar := by
    apply withDensity_absolutelyContinuous'
    · exact (continuous_haarJacobian.measurable.ennreal_ofReal).aemeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with a ha
      exact ENNReal.ofReal_ne_zero_iff.mpr (haarJacobian_pos (by simpa using ha))
  apply pos_iff_ne_zero.mpr
  intro hz
  have hv := hac hz
  rw [Measure.restrict_apply measurableSet_ball,Set.inter_eq_left.mpr hsub] at hv
  exact (Metric.measure_ball_pos volume 0 hr).ne' hv

lemma logHaar_ball_compl_pos {r : ℝ} (hr : 0≤r) (hrπ : r<Real.pi) :
    0<logHaar (Metric.ball (0:Vector) r)ᶜ := by
  let c := (r+Real.pi)/2
  let ε := (Real.pi-r)/4
  have hc : 0≤c := by dsimp [c];linarith [Real.pi_pos]
  have hε : 0<ε := by dsimp [ε];linarith
  let a : Vector := EuclideanSpace.single 0 c
  have ha : ‖a‖=c := by simp [a,Real.norm_eq_abs,abs_of_nonneg hc]
  have hsub : Metric.ball a ε⊆(Metric.ball (0:Vector) r)ᶜ∩Metric.ball 0 Real.pi := by
    intro x hx
    have hd : ‖x-a‖<ε := by simpa only [Metric.mem_ball,dist_eq_norm] using hx
    have hn := norm_add_le (x-a) a
    have hn' := norm_add_le (a-x) x
    rw [sub_add_cancel,ha] at hn
    rw [sub_add_cancel,ha,norm_sub_rev] at hn'
    constructor
    · simp only [Set.mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt]
      dsimp [c,ε] at *
      linarith
    · simp only [Metric.mem_ball,dist_zero_right]
      dsimp [c,ε] at *
      linarith
  have hac : (volume.restrict (Metric.ball (0:Vector) Real.pi))≪logHaar := by
    apply withDensity_absolutelyContinuous'
    · exact continuous_haarJacobian.measurable.ennreal_ofReal.aemeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact ENNReal.ofReal_ne_zero_iff.mpr (haarJacobian_pos (by simpa using hx))
  apply pos_iff_ne_zero.mpr
  intro hz
  have hv := hac hz
  rw [Measure.restrict_apply measurableSet_ball.compl] at hv
  have hzero := measure_mono_null hsub hv
  exact (Metric.measure_ball_pos volume a hε).ne' hzero

lemma chartBall_compl_pos {r : ℝ} (hr : 0≤r) (hrπ : r<Real.pi) :
    0<su2Haar (chartBall r)ᶜ := by
  rw [←measurePreserving_expChart.measure_preimage (measurableSet_chartBall hrπ.le).compl.nullMeasurableSet]
  have he : expChart ⁻¹' (chartBall r)ᶜ=ᵐ[logHaar] (Metric.ball (0:Vector) r)ᶜ := by
    filter_upwards [chartBall_preimage_ae hrπ.le] with a ha
    exact propext (not_congr (propext_iff.mp ha))
  rw [measure_congr he]
  exact logHaar_ball_compl_pos hr hrπ

/-- Haar conditioned on the image of the logarithmic ball, with its exact
normalizing probability. -/
def smallHaar (r : ℝ) : Measure SU2 := ProbabilityTheory.cond su2Haar (chartBall r)

lemma measurePreserving_smallHaar {r : ℝ} (hrπ : r≤Real.pi) :
    MeasurePreserving expChart (ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r)) (smallHaar r) := by
  have h := measurePreserving_cond measurePreserving_expChart (measurableSet_chartBall hrπ)
  rw [cond_congr_ae (chartBall_preimage_ae hrπ)] at h
  exact h
lemma smallHaar_probability {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) : IsProbabilityMeasure (smallHaar r) := by
  have hp : 0<su2Haar (chartBall r) := by
    rw [←measurePreserving_expChart.measure_preimage (measurableSet_chartBall hrπ).nullMeasurableSet,
      measure_congr (chartBall_preimage_ae hrπ)]
    exact logHaar_ball_pos hr hrπ
  exact ProbabilityTheory.cond_isProbabilityMeasure hp.ne'

/-- Product conditioned logarithmic Haar measure has precisely the normalized
product Haar Jacobian on the Euclidean product ball. -/
lemma pi_cond_logHaar_ball_eq {ι : Type*} [Fintype ι] {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) :
    Measure.pi (fun _ : ι => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))=
      (volume.restrict (Metric.ball (0:ι→Vector) r)).tilted
        (fun A => Real.log (productJacobian A)) := by
  have hs : MeasurableSet (Metric.ball (0:ι→Vector) r) := measurableSet_ball
  have hsub : Metric.ball (0:ι→Vector) r⊆logDomain ι := by
    intro A hA i hi
    have hnorm : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A i).trans_lt hnorm).trans_le hrπ
  have hj : Continuous (productJacobian (ι := ι)) := by unfold productJacobian;fun_prop
  have hi : IntegrableOn (productJacobian (ι := ι)) (Metric.ball 0 r) volume :=
    (hj.continuousOn.integrableOn_compact (isCompact_closedBall (0:ι→Vector) r)).mono_set
      Metric.ball_subset_closedBall
  have hp : ∀ᵐA ∂volume.restrict (Metric.ball (0:ι→Vector) r),0<productJacobian A :=
    (ae_restrict_mem hs).mono (fun A hA => productJacobian_pos (hsub hA))
  have hZ : 0<∫A in Metric.ball (0:ι→Vector) r,productJacobian A := by
    exact integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) hi |>.mpr (by
      have hv := Metric.measure_ball_pos (volume : Measure (ι→Vector)) 0 hr
      have he : Function.support (productJacobian (ι := ι))=ᵐ[volume.restrict (Metric.ball (0:ι→Vector) r)] Set.univ := by
        filter_upwards [hp] with A hA
        exact propext ⟨fun _ => Set.mem_univ A,fun _ => hA.ne'⟩
      rw [measure_congr he,Measure.restrict_apply_univ]
      exact hv)
  rw [←cond_pi_rectangle (fun _ : ι => logHaar) (fun _ => Metric.ball (0:Vector) r) (fun _ => measurableSet_ball)]
  have hball : Metric.ball (0:ι→Vector) r=Set.univ.pi (fun _ : ι => Metric.ball (0:Vector) r) := by
    simpa only [Pi.zero_apply] using ball_pi (0:ι→Vector) hr
  rw [←hball,pi_logHaar_eq]
  rw [cond_withDensity_eq_tilted_log hj.measurable hs]
  · rw [Measure.restrict_restrict hs,Set.inter_eq_left.mpr hsub]
  · simpa only [IntegrableOn,Measure.restrict_restrict hs,Set.inter_eq_left.mpr hsub] using hi
  · simpa only [Measure.restrict_restrict hs,Set.inter_eq_left.mpr hsub] using hp
  · simpa only [Measure.restrict_restrict hs,Set.inter_eq_left.mpr hsub] using hZ

lemma ae_expChart_logChart : ∀ᵐu ∂su2Haar,expChart (logChart u)=u := by
  rw [←map_expChart_logHaar]
  apply (ae_map_iff continuous_expChart.measurable.aemeasurable
    (measurableSet_eq_fun (continuous_expChart.measurable.comp measurable_logChart) measurable_id)).mpr
  filter_upwards [logHaar_ae_chart] with a ha
  simp only [Function.comp_apply,id_eq,logChart_expChart ha]
lemma ae_pi_expChart_logChart {ι : Type*} [Fintype ι] :
    ∀ᵐv ∂(volume : Measure (ι → SU2)),(fun l => expChart (logChart (v l)))=v := by
  rw [MeasureTheory.volume_pi]
  exact Measure.ae_eq_pi (fun _ => ae_expChart_logChart)

lemma norm_logChart_lt_of_mem_chartBall {r : ℝ} (hrπ : r≤Real.pi) {u : SU2}
    (hu : u∈chartBall r) : ‖logChart u‖<r := by
  obtain ⟨a,ha,rfl⟩ := hu
  have ha' : ‖a‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using ha
  rw [logChart_expChart (ha'.trans_le hrπ)]
  exact ha'


section ProductBallNormalizers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Mettapedia.ProbabilityTheory.LogConcave
lemma integral_productJacobian_ball_eq_pow {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0<r) :
    (∫A in Metric.ball (0 : ι → Vector) r,productJacobian A)=
      (∫a in Metric.ball (0 : Vector) r,haarJacobian a)^Fintype.card ι := by
  rw [volume_restrict_pi_ball hr]
  exact integral_fintype_prod_eq_pow haarJacobian
lemma volume_real_pi_ball_eq_pow {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0<r) :
    volume.real (Metric.ball (0 : ι → Vector) r)=
      (volume.real (Metric.ball (0 : Vector) r))^Fintype.card ι := by
  have h := integral_fintype_prod_eq_pow (ι := ι) (μ := volume.restrict (Metric.ball (0 : Vector) r)) (fun _ => (1:ℝ))
  rw [←volume_restrict_pi_ball hr] at h
  simpa using h

lemma integral_productJacobian_ball_pos {ι : Type*} [Fintype ι] {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) :
    0<∫A in Metric.ball (0 : ι → Vector) r,productJacobian A := by
  have hj : Continuous (productJacobian (ι := ι)) := by unfold productJacobian;fun_prop
  have hi : IntegrableOn (productJacobian (ι := ι)) (Metric.ball 0 r) volume :=
    (hj.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ι → Vector) r)).mono_set
      Metric.ball_subset_closedBall
  have hp : ∀ᵐA ∂volume.restrict (Metric.ball (0 : ι → Vector) r),0<productJacobian A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro l hl
    have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
  exact integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) hi |>.mpr (by
    have he : Function.support (productJacobian (ι := ι))=ᵐ[volume.restrict (Metric.ball (0 : ι → Vector) r)] Set.univ := by
      filter_upwards [hp] with A hA
      exact propext ⟨fun _ => Set.mem_univ A,fun _ => hA.ne'⟩
    rw [measure_congr he,Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos volume 0 hr)

end ProductBallNormalizers

/-! ## Ordered exponential products with fixed unitary factors

The derivative bounds retain every noncommutative factor. Their constants
are independent of the fixed SU(2) matrices between the exponentials.
-/

def quaternionRightCLM (q : ℍ) : ℍ →L[ℝ] ℍ where
  toFun x := x*q
  map_add' x y := add_mul x y q
  map_smul' r x := smul_mul_assoc r x q
  cont := continuous_id.mul continuous_const

@[simp] theorem quaternionRightCLM_apply (q x : ℍ) : quaternionRightCLM q x=x*q := rfl

theorem norm_quaternionRightCLM_le (q : ℍ) : ‖quaternionRightCLM q‖≤‖q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simp only [quaternionRightCLM_apply,norm_mul,mul_comm]
  exact le_rfl

/-- Full contact correction for a fixed background holonomy. -/
def holonomyCurvatureFunctional (U : SU2) : ℍ →L[ℝ] ℝ :=
  realCLM.comp (quaternionRightCLM (quaternion U⁻¹-1))
lemma norm_holonomyCurvatureFunctional_le (U : SU2) :
    ‖holonomyCurvatureFunctional U‖≤‖quaternion U⁻¹-1‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul norm_realCLM_le (norm_quaternionRightCLM_le _)
      (norm_nonneg (quaternionRightCLM (quaternion U⁻¹-1))) zero_le_one).trans_eq (one_mul _))

/-- Ordered exponential words with fixed unitary factors between successive
exponentials. The list order is part of the definition. -/
def orderedExpWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : List ((E →L[ℝ] ℍ) × SU2)) (x : E) : ℍ :=
  (s.map (fun a => NormedSpace.exp (a.1 x)*quaternion a.2)).prod

theorem contDiff_orderedExpWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : List ((E →L[ℝ] ℍ) × SU2)) : ContDiff ℝ ω (orderedExpWord s) := by
  induction s with
  | nil => exact contDiff_const
  | cons a s ih =>
    exact ((contDiff_quaternion_exp.comp a.1.contDiff).mul contDiff_const).mul ih

theorem norm_iteratedFDeriv_orderedExpWord {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : List ((E →L[ℝ] ℍ) × SU2)) (hL : ∀a∈s,‖a.1‖≤1) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (orderedExpWord s) x‖≤(s.length : ℝ)^k*Real.exp (s.length*‖x‖) := by
  induction s generalizing k with
  | nil =>
    cases k with
    | zero => simp [orderedExpWord]
    | succ k =>
      rw [show orderedExpWord ([] : List ((E →L[ℝ] ℍ) × SU2))=(fun _ : E => (1:ℍ)) from rfl]
      simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  | cons a s ih =>
    have ha : ‖a.1‖≤1 :=hL a (List.mem_cons_self ..)
    have hs : ∀b∈s,‖b.1‖≤1 :=fun b hb => hL b (List.mem_cons_of_mem _ hb)
    let f : E → ℍ :=fun y => NormedSpace.exp (a.1 y)*quaternion a.2
    have hf : ContDiff ℝ ω f :=(contDiff_quaternion_exp.comp a.1.contDiff).mul contDiff_const
    have he (j : ℕ) : ‖iteratedFDeriv ℝ j f x‖≤1^j*Real.exp ‖x‖ := by
      rw [one_pow,one_mul]
      have hr :=(quaternionRightCLM (quaternion a.2)).norm_iteratedFDeriv_comp_left (x:=x)
        (contDiff_quaternion_exp.comp a.1.contDiff).contDiffAt (by simp : (j : WithTop ℕ∞)≤ω)
      have hn : ‖quaternionRightCLM (quaternion a.2)‖≤1 :=
        (norm_quaternionRightCLM_le _).trans_eq (norm_quaternion _)
      change ‖iteratedFDeriv ℝ j ((quaternionRightCLM (quaternion a.2)) ∘
        (fun y => NormedSpace.exp (a.1 y))) x‖≤_
      exact hr.trans ((mul_le_mul hn
        ((norm_iteratedFDeriv_exp_comp_le a.1 ha x j).trans (Real.exp_le_exp.mpr
          ((a.1.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) ha))))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have h:=norm_iteratedFDeriv_mul_envelope hf (contDiff_orderedExpWord s)
      zero_le_one (Nat.cast_nonneg s.length) (Real.exp_pos ‖x‖).le
      (Real.exp_pos (s.length*‖x‖)).le x he (ih hs) k
    have hexp : Real.exp ‖x‖*Real.exp (s.length*‖x‖)=Real.exp ((s.length+1)*‖x‖) := by
      rw [←Real.exp_add]
      congr 1
      ring
    rw [hexp] at h
    have hw : orderedExpWord (a::s)=(fun y => f y*orderedExpWord s y) :=rfl
    rw [hw]
    simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm] using h

def orderedExpInterleave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 4 → E →L[ℝ] ℍ) (R : Fin 4 → SU2) (x : E) : ℍ :=
  ((NormedSpace.exp (L 0 x)*quaternion (R 0))*(NormedSpace.exp (L 1 x)*quaternion (R 1)))*
    ((NormedSpace.exp (L 2 x)*quaternion (R 2))*(NormedSpace.exp (L 3 x)*quaternion (R 3)))

theorem orderedExpInterleave_eq_word {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 4 → E →L[ℝ] ℍ) (R : Fin 4 → SU2) :
    orderedExpInterleave L R=orderedExpWord [(L 0,R 0),(L 1,R 1),(L 2,R 2),(L 3,R 3)] := by
  funext x
  simp [orderedExpInterleave,orderedExpWord,mul_assoc]

theorem contDiff_orderedExpInterleave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 4 → E →L[ℝ] ℍ) (R : Fin 4 → SU2) : ContDiff ℝ ω (orderedExpInterleave L R) := by
  rw [orderedExpInterleave_eq_word]
  exact contDiff_orderedExpWord _


theorem norm_iteratedFDeriv_orderedExpInterleave {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 4 → E →L[ℝ] ℍ) (hL : ∀ i,‖L i‖≤1) (R : Fin 4 → SU2) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (orderedExpInterleave L R) x‖≤4^n*Real.exp (4*‖x‖) := by
  rw [orderedExpInterleave_eq_word]
  have h:=norm_iteratedFDeriv_orderedExpWord [(L 0,R 0),(L 1,R 1),(L 2,R 2),(L 3,R 3)]
    (by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> exact hL _) x n
  simpa using h

/-! ## Exact angular contraction and Haar comparison -/

open SU2WilsonBlockIntegration

theorem norm_quaternion_sub_one_sq (U : SU2) :
    ‖quaternion U-1‖^2=2*SU2WilsonBlockIntegration.potential U := by
  rw [norm_sub_sq_real,norm_quaternion,norm_one,Quaternion.inner_def,
    SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  simp only [star_one,mul_one,one_pow]
  ring

theorem quaternion_square_commutator (q r : ℍ) :
    q^2*r^2-r^2*q^2=(4*q.re*r.re) • (q*r-r*q) := by
  apply Quaternion.ext <;>
    simp only [pow_two,Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
      Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,smul_eq_mul] <;> ring

theorem commutator_potential_norm (U V : SU2) :
    2*potential (U*V*U⁻¹*V⁻¹)=
      ‖quaternion U*quaternion V-quaternion V*quaternion U‖^2 := by
  have he : (quaternion (U*V)-quaternion (V*U))*quaternion ((V*U)⁻¹)=
      quaternion (U*V*U⁻¹*V⁻¹)-1 := by
    rw [sub_mul,←quaternion_mul,←quaternion_mul,mul_inv_cancel,quaternion_one]
    simp only [mul_inv_rev,mul_assoc]
  have hn := congrArg (fun q : ℍ => ‖q‖^2) he
  rw [norm_mul,norm_quaternion,mul_one,norm_quaternion_sub_one_sq] at hn
  simpa only [quaternion_mul] using hn.symm

theorem commutator_potential_square (U V : SU2) :
    potential (U^2*V^2*(U^2)⁻¹*(V^2)⁻¹)=
      16*(quaternion U).re^2*(quaternion V).re^2*potential (U*V*U⁻¹*V⁻¹) := by
  have h := commutator_potential_norm (U^2) (V^2)
  have hbase := commutator_potential_norm U V
  have he (W : SU2) : quaternion (W^2)=(quaternion W)^2 := by simp only [pow_two,quaternion_mul]
  rw [he,he,quaternion_square_commutator,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  rw [←hbase] at h
  nlinarith

/-- Squaring two SU(2) elements whose squared real parts are at least one half amplifies
commutator energy by at least four. This is the algebraic endpoint contraction. -/
theorem commutator_potential_le_quarter_square (U V : SU2)
    (hU : (1:ℝ)/2≤(quaternion U).re^2) (hV : (1:ℝ)/2≤(quaternion V).re^2) :
    potential (U*V*U⁻¹*V⁻¹)≤potential (U^2*V^2*(U^2)⁻¹*(V^2)⁻¹)/4 := by
  rw [commutator_potential_square]
  have hp := (potential_bounds (U*V*U⁻¹*V⁻¹)).1
  have hmul := mul_le_mul hU hV (by norm_num : (0:ℝ)≤1/2) (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right hmul hp
  nlinarith

lemma quaternion_injective : Function.Injective quaternion := by
  intro U V h
  apply Subtype.ext
  rw [←matrix_quaternion U,←matrix_quaternion V,h]

theorem expChart_half_square (A : Vector) : (expChart ((1/2:ℝ) • A))^2=expChart A := by
  let : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  apply quaternion_injective
  simp only [pow_two,quaternion_mul,quaternion_expChart]
  rw [←NormedSpace.exp_add_of_commute (Commute.refl _)]
  congr 1
  change imaginaryL ((1/2:ℝ) • A)+imaginaryL ((1/2:ℝ) • A)=imaginaryL A
  rw [←map_add]
  congr 1
  module

theorem half_scalar_sq_ge {A : Vector} (hA : ‖A‖≤Real.pi/2) :
    (1:ℝ)/2≤(quaternion (expChart ((1/2:ℝ) • A))).re^2 := by
  rw [←scalar_eq_quaternion_re,scalar_expChart,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hc : 0≤Real.cos ‖A‖ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [norm_nonneg A,Real.pi_pos],hA⟩
  have hd := Real.cos_two_mul ((1/2:ℝ)*‖A‖)
  rw [show (2:ℝ)*((1/2:ℝ)*‖A‖)=‖A‖ by ring] at hd
  linarith

/-- On the positive-scalar hemisphere, halving both angles reduces the exact
commutator action by a factor of at least four. -/
theorem commutator_potential_half_le {A B : Vector}
    (hA : ‖A‖≤Real.pi/2) (hB : ‖B‖≤Real.pi/2) :
    potential (expChart ((1/2:ℝ) • A)*expChart ((1/2:ℝ) • B)*
      (expChart ((1/2:ℝ) • A))⁻¹*(expChart ((1/2:ℝ) • B))⁻¹)≤
      potential (expChart A*expChart B*(expChart A)⁻¹*(expChart B)⁻¹)/4 := by
  have h := commutator_potential_le_quarter_square _ _ (half_scalar_sq_ge hA) (half_scalar_sq_ge hB)
  simpa only [expChart_half_square] using h

lemma haarJacobian_double (A : Vector) :
    haarJacobian ((2:ℝ) • A)=(Real.cos ‖A‖)^2*haarJacobian A := by
  by_cases hA : A=0
  · subst A
    simp [haarJacobian]
  · have hn : ‖A‖≠0 := norm_ne_zero_iff.mpr hA
    simp only [haarJacobian,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) hn),Real.sinc_of_ne_zero hn,Real.sin_two_mul]
    field_simp

/-- Radial halving increases the Haar density relative to Euclidean volume. -/
theorem haarJacobian_half_ge (A : Vector) : haarJacobian A≤haarJacobian ((1/2:ℝ) • A) := by
  have h := haarJacobian_double ((1/2:ℝ) • A)
  have he : (2:ℝ) • ((1/2:ℝ) • A)=A := by module
  rw [he] at h
  rw [h]
  have hc : (Real.cos ‖(1/2:ℝ) • A‖)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq ‖(1/2:ℝ) • A‖,sq_nonneg (Real.sin ‖(1/2:ℝ) • A‖)]
  have hj : 0≤haarJacobian ((1/2:ℝ) • A) := by unfold haarJacobian;positivity
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hj

end Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
