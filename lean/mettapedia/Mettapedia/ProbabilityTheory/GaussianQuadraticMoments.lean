import Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
import Mettapedia.ProbabilityTheory.Moments.Gaussian
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moments of normalized Hermitian Gaussian densities

Normalize `GaussianMatrixIntegral.density H` against the actual product
complex Lebesgue measure. Positive Hermitian `H` gives a probability law,
including an empty coordinate space. Completing the square and translating
Lebesgue measure proves the source partition formula and exponential
integrability. Differentiating its moment-generating function identifies
every scalar moment with a centered real Gaussian moment.

For the real test `source v z = re (star v dot z)`, covariance is
`re (star v dot (H inverse * w))`. The complex test has twice this Hermitian
covariance and zero unconjugated second moment: each complex coordinate
carries two real Lebesgue coordinates. The inverse-coupling versions use
the density with precision `beta * H`, for positive `beta`.

Fourth-moment polarization gives covariance of squares. Retained means are
explicit in the shifted-square formula; the linear correction is not
dropped. These are exact finite Gaussian integrals. No non-Gaussian
covariance or nonlinear approximation estimate is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset Matrix MeasureTheory Filter ProbabilityTheory
open scoped Classical Topology ComplexOrder Matrix ENNReal NNReal
namespace Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open GaussianMatrixIntegral GaussianQuadraticElimination
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real linear source in the actual complex-coordinate Gaussian density. -/
def source (v z : ι → ℂ) : ℝ:=(star v ⬝ᵥ z).re

omit [DecidableEq ι] in
lemma continuous_source (v : ι → ℂ) : Continuous (source v) := by
  unfold source dotProduct
  fun_prop

omit [DecidableEq ι] in
lemma hermitian_pair (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (v w : ι → ℂ) :
    (star v ⬝ᵥ (H *ᵥ w)).re=(star w ⬝ᵥ (H *ᵥ v)).re := by
  rw [real_dot_symm,adjoint_dot,hH.eq]

omit [DecidableEq ι] in
lemma quadratic_sub (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (v w : ι → ℂ) :
    quadratic H (v-w)=quadratic H v+quadratic H w-2*(star v ⬝ᵥ (H *ᵥ w)).re := by
  simp only [quadratic,Matrix.mulVec_sub,star_sub,sub_dotProduct,dotProduct_sub,Complex.sub_re]
  rw [hermitian_pair H hH w v]
  ring

omit [DecidableEq ι] in
lemma quadratic_real_smul (H : Matrix ι ι ℂ) (t : ℝ) (v : ι → ℂ) :
    quadratic H ((t:ℂ) • v)=t^2*quadratic H v := by
  simp only [quadratic,Matrix.mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,
    Complex.star_def,Complex.conj_ofReal,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

lemma inverse_mulVec (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    H *ᵥ (H⁻¹ *ᵥ v)=v := by
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit),Matrix.one_mulVec]

lemma complete_square (H : Matrix ι ι ℂ) (hH : H.PosDef) (v z : ι → ℂ) (t : ℝ) :
    -quadratic H z/2+t*source v z=
      -quadratic H (z-(t:ℂ) • (H⁻¹ *ᵥ v))/2+t^2*quadratic H⁻¹ v/2 := by
  rw [quadratic_sub H hH.isHermitian,quadratic_real_smul,Matrix.mulVec_smul,inverse_mulVec H hH]
  have hc : (star z ⬝ᵥ ((t:ℂ) • v)).re=t*source v z := by
    simp only [dotProduct_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [real_dot_symm]
    rfl
  have hq : quadratic H (H⁻¹ *ᵥ v)=quadratic H⁻¹ v := by
    unfold quadratic
    rw [inverse_mulVec H hH,real_dot_symm]
  rw [hc,hq]
  ring

lemma density_source (H : Matrix ι ι ℂ) (hH : H.PosDef) (v z : ι → ℂ) (t : ℝ) :
    density H z*Real.exp (t*source v z)=
      Real.exp (t^2*quadratic H⁻¹ v/2)*density H (z-(t:ℂ) • (H⁻¹ *ᵥ v)) := by
  unfold density
  change Real.exp (-quadratic H z/2)*Real.exp (t*source v z)=_
  rw [←Real.exp_add,complete_square H hH]
  rw [Real.exp_add,mul_comm]
  rfl

theorem integral_source_exp (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) (t : ℝ) :
    (∫z : ι → ℂ,density H z*Real.exp (t*source v z))=
      Real.exp (t^2*quadratic H⁻¹ v/2)*partition H := by
  simp_rw [density_source H hH]
  rw [integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self (density H) _

/-- The unnormalized positive density against product complex Lebesgue measure. -/
def rawMeasure (H : Matrix ι ι ℂ) : Measure (ι → ℂ):=
  volume.withDensity (fun z=>ENNReal.ofReal (density H z))

/-- Normalize by the actual Lebesgue partition integral. -/
def law (H : Matrix ι ι ℂ) : Measure (ι → ℂ):=
  (ENNReal.ofReal (partition H))⁻¹ • rawMeasure H

omit [DecidableEq ι] in
lemma integral_rawMeasure (H : Matrix ι ι ℂ) (f : (ι → ℂ) → ℝ) :
    (∫z,f z ∂rawMeasure H)=∫z,density H z*f z := by
  rw [rawMeasure,integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    exact Eventually.of_forall (fun z=>by
      simp only [ENNReal.toReal_ofReal (show 0≤density H z from Real.exp_nonneg _),smul_eq_mul])
  · unfold density
    fun_prop
  · exact Eventually.of_forall (fun z=>ENNReal.ofReal_lt_top)

lemma rawMeasure_univ (H : Matrix ι ι ℂ) (hH : H.PosDef) :
    rawMeasure H Set.univ=ENNReal.ofReal (partition H) := by
  rw [rawMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_density H hH)
    (Eventually.of_forall (fun z=>Real.exp_nonneg _))).symm

lemma isProbability_law (H : Matrix ι ι ℂ) (hH : H.PosDef) : IsProbabilityMeasure (law H) := by
  constructor
  rw [law,Measure.smul_apply,smul_eq_mul,rawMeasure_univ H hH]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (partition_pos H hH)) ENNReal.ofReal_ne_top

lemma integral_law (H : Matrix ι ι ℂ) (hH : H.PosDef) (f : (ι → ℂ) → ℝ) :
    (∫z,f z ∂law H)=(∫z,density H z*f z)/partition H := by
  rw [law,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (partition_pos H hH).le,integral_rawMeasure,smul_eq_mul]
  ring

theorem mgf_source (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) (t : ℝ) :
    mgf (source v) (law H) t=Real.exp (quadratic H⁻¹ v*t^2/2) := by
  rw [mgf,integral_law H hH,integral_source_exp H hH]
  rw [mul_div_cancel_right₀ _ (partition_pos H hH).ne']
  congr 1
  ring


lemma integrable_exp_source (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) (t : ℝ) :
    Integrable (fun z=>Real.exp (t*source v z)) (law H) := by
  by_contra hi
  have he:=mgf_source H hH v t
  rw [mgf,integral_undef hi] at he
  exact (Real.exp_pos _).ne' he.symm

lemma integrableExpSet_source (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    integrableExpSet (source v) (law H)=Set.univ := by
  ext t
  simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
  exact integrable_exp_source H hH v t

lemma source_memLp (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) (p : ℝ≥0) :
    MemLp (source v) p (law H) :=
  memLp_of_mem_interior_integrableExpSet (by simp only [integrableExpSet_source H hH v,interior_univ,Set.mem_univ]) p

lemma source_integrable_pow (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) (k : ℕ) :
    Integrable (fun z=>(source v z)^k) (law H) :=
  integrable_pow_of_mem_interior_integrableExpSet (by simp only [integrableExpSet_source H hH v,interior_univ,Set.mem_univ]) k

lemma sourceVariance_nonneg (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    0≤quadratic H⁻¹ v :=
  (Complex.nonneg_iff.mp (hH.inv.posSemidef.dotProduct_mulVec_nonneg v)).1

lemma mgf_source_eq_gaussianReal (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    mgf (source v) (law H)=mgf id (gaussianReal 0 (quadratic H⁻¹ v).toNNReal) := by
  funext t
  rw [mgf_source H hH v,mgf_id_gaussianReal]
  simp only [zero_mul,zero_add,Real.toNNReal_of_nonneg (sourceVariance_nonneg H hH v), NNReal.coe_mk]

/-- All scalar moments follow from the actual normalized source integral. -/
theorem integral_source_pow_eq (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) (k : ℕ) :
    (∫z,(source v z)^k ∂law H)=∫x : ℝ,x^k ∂gaussianReal 0 (quadratic H⁻¹ v).toNNReal := by
  calc
    _=iteratedDeriv k (mgf (source v) (law H)) 0 :=
      (iteratedDeriv_mgf_zero (by simp only [integrableExpSet_source H hH v,interior_univ,Set.mem_univ]) k).symm
    _=iteratedDeriv k (mgf id (gaussianReal 0 (quadratic H⁻¹ v).toNNReal)) 0 :=by rw [mgf_source_eq_gaussianReal H hH v]
    _=_:=by simpa only [Pi.pow_apply, id_eq] using (iteratedDeriv_mgf_zero (X:=id) (μ:=gaussianReal 0 (quadratic H⁻¹ v).toNNReal) (by simp) k)

lemma integral_source (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    (∫z,source v z ∂law H)=0 := by
  simpa only [pow_one,integral_id_gaussianReal] using integral_source_pow_eq H hH v 1

lemma integral_source_sq (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    (∫z,(source v z)^2 ∂law H)=quadratic H⁻¹ v := by
  rw [integral_source_pow_eq H hH v 2]
  have he:=variance_fun_id_gaussianReal (μ:=0) (v:=(quadratic H⁻¹ v).toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable] at he
  simpa only [integral_id_gaussianReal,sub_zero,Real.toNNReal_of_nonneg (sourceVariance_nonneg H hH v), NNReal.coe_mk] using he

lemma integral_source_cube (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    (∫z,(source v z)^3 ∂law H)=0 := by
  rw [integral_source_pow_eq H hH v 3,GaussianMoments.integral_cube_gaussianReal]

lemma integral_source_fourth (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    (∫z,(source v z)^4 ∂law H)=3*(quadratic H⁻¹ v)^2 := by
  rw [integral_source_pow_eq H hH v 4,GaussianMoments.integral_fourth_gaussianReal,
    Real.toNNReal_of_nonneg (sourceVariance_nonneg H hH v), NNReal.coe_mk]


omit [DecidableEq ι] in
lemma source_add (v w z : ι → ℂ) : source (v+w) z=source v z+source w z := by
  simp only [source,star_add,add_dotProduct,Complex.add_re]

omit [DecidableEq ι] in
lemma source_sub (v w z : ι → ℂ) : source (v-w) z=source v z-source w z := by
  simp only [source,star_sub,sub_dotProduct,Complex.sub_re]

omit [DecidableEq ι] in
lemma quadratic_add (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (v w : ι → ℂ) :
    quadratic H (v+w)=quadratic H v+quadratic H w+2*(star v ⬝ᵥ (H *ᵥ w)).re := by
  simp only [quadratic,Matrix.mulVec_add,star_add,add_dotProduct,dotProduct_add,Complex.add_re]
  rw [hermitian_pair H hH w v]
  ring

lemma source_integrable_mul (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    Integrable (fun z=>source v z*source w z) (law H) :=
  (show MemLp (source v) 2 (law H) from source_memLp H hH v 2).integrable_mul
    (show MemLp (source w) 2 (law H) from source_memLp H hH w 2)

theorem variance_source (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    variance (source v) (law H)=quadratic H⁻¹ v := by
  let :=isProbability_law H hH
  rw [variance_eq_sub (source_memLp H hH v 2),integral_source H hH]
  change (∫z,(source v z)^2 ∂law H)-0^2=_
  rw [integral_source_sq H hH]
  ring

theorem covariance_source (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    covariance (source v) (source w) (law H)=(star v ⬝ᵥ (H⁻¹ *ᵥ w)).re := by
  let :=isProbability_law H hH
  have he : (fun z=>source v z+source w z)=source (v+w):=funext (fun z=>(source_add v w z).symm)
  have h :=variance_fun_add (show MemLp (source v) 2 (law H) from source_memLp H hH v 2)
    (show MemLp (source w) 2 (law H) from source_memLp H hH w 2)
  rw [he,variance_source H hH,variance_source H hH,variance_source H hH,
    quadratic_add H⁻¹ hH.inv.isHermitian] at h
  linarith only [h]

theorem integral_source_mul (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    (∫z,source v z*source w z ∂law H)=(star v ⬝ᵥ (H⁻¹ *ᵥ w)).re := by
  let :=isProbability_law H hH
  have he:=covariance_eq_sub (show MemLp (source v) 2 (law H) from source_memLp H hH v 2)
    (show MemLp (source w) 2 (law H) from source_memLp H hH w 2)
  change covariance (source v) (source w) (law H)=
    (∫z,source v z*source w z ∂law H)-(∫z,source v z ∂law H)*(∫z,source w z ∂law H) at he
  rw [covariance_source H hH,integral_source H hH,integral_source H hH] at he
  linarith only [he]

lemma source_sq_memLp (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    MemLp (fun z=>(source v z)^2) 2 (law H) := by
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    change ((4:ℝ≥0):ℝ≥0∞)⁻¹+((4:ℝ≥0):ℝ≥0∞)⁻¹=((2:ℝ≥0):ℝ≥0∞)⁻¹
    norm_cast
    norm_num⟩
  simpa only [pow_two] using (show MemLp (fun z=>source v z*source v z) 2 (law H) from
    (show MemLp (source v) 4 (law H) from source_memLp H hH v 4).mul
      (show MemLp (source v) 4 (law H) from source_memLp H hH v 4))

theorem integral_source_sq_mul_sq (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    (∫z,(source v z)^2*(source w z)^2 ∂law H)=
      quadratic H⁻¹ v*quadratic H⁻¹ w+2*((star v ⬝ᵥ (H⁻¹ *ᵥ w)).re)^2 := by
  have iLL:=source_integrable_pow H hH v 4
  have iMM:=source_integrable_pow H hH w 4
  have iPlus:=source_integrable_pow H hH (v+w) 4
  have iMinus:=source_integrable_pow H hH (v-w) 4
  have iLM :=(source_sq_memLp H hH v).integrable_mul (source_sq_memLp H hH w)
  have hp:=integral_source_fourth H hH (v+w)
  have hm:=integral_source_fourth H hH (v-w)
  have hpoly : (∫z,(source (v+w) z)^4 ∂law H)+(∫z,(source (v-w) z)^4 ∂law H)=
      2*(∫z,(source v z)^4 ∂law H)+2*(∫z,(source w z)^4 ∂law H)+
      12*(∫z,(source v z)^2*(source w z)^2 ∂law H) := by
    rw [←integral_add iPlus iMinus]
    calc
      _=∫z,(2*(source v z)^4+2*(source w z)^4)+12*((source v z)^2*(source w z)^2) ∂law H := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z=>by simp only [source_add,source_sub];ring)
      _=_:=by
        rw [integral_add (f:=fun z=>2*(source v z)^4+2*(source w z)^4)
            (g:=fun z=>12*((source v z)^2*(source w z)^2)) ((iLL.const_mul 2).add (iMM.const_mul 2)) (iLM.const_mul 12),
          integral_add (f:=fun z=>2*(source v z)^4) (g:=fun z=>2*(source w z)^4) (iLL.const_mul 2) (iMM.const_mul 2),integral_const_mul,integral_const_mul,integral_const_mul]
  rw [hp,hm,integral_source_fourth H hH,integral_source_fourth H hH,
    quadratic_add H⁻¹ hH.inv.isHermitian,quadratic_sub H⁻¹ hH.inv.isHermitian] at hpoly
  nlinarith [hpoly]

theorem covariance_source_sq (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    covariance (fun z=>(source v z)^2) (fun z=>(source w z)^2) (law H)=
      2*((star v ⬝ᵥ (H⁻¹ *ᵥ w)).re)^2 := by
  let :=isProbability_law H hH
  rw [covariance_eq_sub (source_sq_memLp H hH v) (source_sq_memLp H hH w)]
  change (∫z,(source v z)^2*(source w z)^2 ∂law H)-
    (∫z,(source v z)^2 ∂law H)*(∫z,(source w z)^2 ∂law H)=_
  rw [integral_source_sq_mul_sq H hH,integral_source_sq H hH,integral_source_sq H hH]
  ring



lemma source_sq_integrable_mul (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    Integrable (fun z=>source v z*(source w z)^2) (law H) :=
  (show MemLp (source v) 2 (law H) from source_memLp H hH v 2).integrable_mul (source_sq_memLp H hH w)

/-- Odd Gaussian cancellation, including coincident sources. -/
theorem integral_source_mul_sq (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    (∫z,source v z*(source w z)^2 ∂law H)=0 := by
  have iLM:=source_sq_integrable_mul H hH v w
  have he : (∫z,(source (v+w) z)^3 ∂law H)+(∫z,(source (v-w) z)^3 ∂law H)=
      2*(∫z,(source v z)^3 ∂law H)+6*(∫z,source v z*(source w z)^2 ∂law H) := by
    rw [←integral_add (source_integrable_pow H hH (v+w) 3) (source_integrable_pow H hH (v-w) 3)]
    calc
      _=∫z,2*(source v z)^3+6*(source v z*(source w z)^2) ∂law H := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z=>by simp only [source_add,source_sub];ring)
      _=_:=by
        rw [integral_add (f:=fun z=>2*(source v z)^3) (g:=fun z=>6*(source v z*(source w z)^2))
            ((source_integrable_pow H hH v 3).const_mul 2) (iLM.const_mul 6),integral_const_mul,integral_const_mul]
  rw [integral_source_cube H hH,integral_source_cube H hH,integral_source_cube H hH] at he
  linarith only [he]

theorem covariance_source_sq_right (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    covariance (source v) (fun z=>(source w z)^2) (law H)=0 := by
  let :=isProbability_law H hH
  rw [covariance_eq_sub (source_memLp H hH v 2) (source_sq_memLp H hH w)]
  change (∫z,source v z*(source w z)^2 ∂law H)-(∫z,source v z ∂law H)*(∫z,(source w z)^2 ∂law H)=0
  rw [integral_source_mul_sq H hH,integral_source H hH]
  ring

lemma source_shift_sq_memLp (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) (a : ℝ) :
    MemLp (fun z=>(source v z+a)^2) 2 (law H) := by
  let :=isProbability_law H hH
  have he : (fun z=>(source v z+a)^2)=
      (fun z=>(source v z)^2+(2*a)*source v z)+(fun _=>a^2) := by funext z;simp only [Pi.add_apply];ring
  rw [he]
  exact ((source_sq_memLp H hH v).add ((show MemLp (source v) 2 (law H) from source_memLp H hH v 2).const_mul (2*a))).add
    (memLp_const _)

/-- Retained means contribute a linear covariance term and cannot be discarded. -/
theorem covariance_source_shift_sq (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) (a b : ℝ) :
    covariance (fun z=>(source v z+a)^2) (fun z=>(source w z+b)^2) (law H)=
      2*((star v ⬝ᵥ (H⁻¹ *ᵥ w)).re)^2+4*a*b*(star v ⬝ᵥ (H⁻¹ *ᵥ w)).re := by
  let :=isProbability_law H hH
  have hmem (u : ι → ℂ) : MemLp (source u) 2 (law H):=source_memLp H hH u 2
  have hexpand (u : ι → ℂ) (c : ℝ) : (fun z=>(source u z+c)^2)=
      fun z=>((source u z)^2+(2*c)*source u z)+c^2 :=by funext z;ring
  rw [hexpand v a,hexpand w b,
    covariance_add_const_left (X:=fun z=>(source v z)^2+(2*a)*source v z)
      (((source_sq_memLp H hH v).add ((hmem v).const_mul (2*a))).integrable (by norm_num)),
    covariance_add_const_right (Y:=fun z=>(source w z)^2+(2*b)*source w z)
      (((source_sq_memLp H hH w).add ((hmem w).const_mul (2*b))).integrable (by norm_num))]
  change covariance ((fun z=>(source v z)^2)+(fun z=>(2*a)*source v z))
    ((fun z=>(source w z)^2)+(fun z=>(2*b)*source w z)) (law H)=_
  rw [covariance_add_left (source_sq_memLp H hH v) ((hmem v).const_mul (2*a))
      ((source_sq_memLp H hH w).add ((hmem w).const_mul (2*b))),
    covariance_add_right (source_sq_memLp H hH v) (source_sq_memLp H hH w) ((hmem w).const_mul (2*b)),
    covariance_add_right ((hmem v).const_mul (2*a)) (source_sq_memLp H hH w) ((hmem w).const_mul (2*b)),
    covariance_const_mul_right,covariance_const_mul_left,covariance_const_mul_left,covariance_const_mul_right,
    covariance_source_sq H hH,covariance_source_sq_right H hH,
    covariance_comm (fun z=>(source v z)^2) (source w),covariance_source_sq_right H hH,covariance_source H hH]
  ring

/-- Complex test of the same normalized density. -/
def complexSource (v z : ι → ℂ) : ℂ:=star v ⬝ᵥ z

omit [DecidableEq ι] in
lemma source_I_smul (v z : ι → ℂ) : source (Complex.I • v) z=(complexSource v z).im := by
  simp only [source,complexSource,star_smul,smul_dotProduct,Complex.star_def,Complex.conj_I,
    smul_eq_mul,Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.I_im,
    zero_mul,neg_mul,one_mul,zero_sub,neg_neg]

omit [DecidableEq ι] in
lemma complex_pair_I_left (H : Matrix ι ι ℂ) (v w : ι → ℂ) :
    (star (Complex.I • v) ⬝ᵥ (H *ᵥ w)).re=(star v ⬝ᵥ (H *ᵥ w)).im := by
  simpa only [source,complexSource] using source_I_smul v (H *ᵥ w)

omit [DecidableEq ι] in
lemma complex_pair_I_right (H : Matrix ι ι ℂ) (v w : ι → ℂ) :
    (star v ⬝ᵥ (H *ᵥ (Complex.I • w))).re=-(star v ⬝ᵥ (H *ᵥ w)).im := by
  simp only [Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,Complex.mul_re,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]

omit [DecidableEq ι] in
lemma complex_pair_I_both (H : Matrix ι ι ℂ) (v w : ι → ℂ) :
    (star (Complex.I • v) ⬝ᵥ (H *ᵥ (Complex.I • w))).re=(star v ⬝ᵥ (H *ᵥ w)).re := by
  simp only [Matrix.mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,
    Complex.star_def,Complex.conj_I,smul_eq_mul]
  congr 1
  ring_nf
  simp

omit [DecidableEq ι] in
lemma complexSource_re (v z : ι → ℂ) : (complexSource v z).re=source v z:=rfl

omit [DecidableEq ι] in
lemma complexSource_im (v z : ι → ℂ) : (complexSource v z).im=source (Complex.I • v) z:=
  (source_I_smul v z).symm

lemma complexSource_integrable_mul (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    Integrable (fun z=>complexSource v z*complexSource w z) (law H) := by
  apply Integrable.re_im_iff.mp
  constructor
  · simpa only [RCLike.re_eq_complex_re,Pi.sub_def,Pi.add_def,Complex.mul_re,complexSource_re,complexSource_im] using
      (source_integrable_mul H hH v w).sub (source_integrable_mul H hH (Complex.I • v) (Complex.I • w))
  · simpa only [RCLike.im_eq_complex_im,Pi.sub_def,Pi.add_def,Complex.mul_im,complexSource_re,complexSource_im] using
      (source_integrable_mul H hH v (Complex.I • w)).add (source_integrable_mul H hH (Complex.I • v) w)

lemma complexSource_integrable_mul_conj (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    Integrable (fun z=>complexSource v z*star (complexSource w z)) (law H) := by
  apply Integrable.re_im_iff.mp
  constructor
  · simpa only [RCLike.re_eq_complex_re,Pi.sub_def,Pi.add_def,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      complexSource_re,complexSource_im,mul_neg,sub_neg_eq_add] using
      (source_integrable_mul H hH v w).add (source_integrable_mul H hH (Complex.I • v) (Complex.I • w))
  · simpa only [RCLike.im_eq_complex_im,Pi.sub_def,Pi.add_def,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      complexSource_re,complexSource_im,mul_neg,neg_add_eq_sub] using
      (source_integrable_mul H hH (Complex.I • v) w).sub (source_integrable_mul H hH v (Complex.I • w))

/-- The complex covariance has a factor two: complex Lebesgue has two real coordinates. -/
theorem integral_complexSource_mul_conj (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    (∫z,complexSource v z*star (complexSource w z) ∂law H)=2*(star v ⬝ᵥ (H⁻¹ *ᵥ w)) := by
  apply Complex.ext
  · rw [←RCLike.re_eq_complex_re,←integral_re (complexSource_integrable_mul_conj H hH v w)]
    simp only [RCLike.re_eq_complex_re,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      complexSource_re,complexSource_im,mul_neg,sub_neg_eq_add]
    rw [integral_add (source_integrable_mul H hH v w) (source_integrable_mul H hH (Complex.I • v) (Complex.I • w)),
      integral_source_mul H hH,integral_source_mul H hH,complex_pair_I_both]
    simp
    ring
  · rw [←RCLike.im_eq_complex_im,←integral_im (complexSource_integrable_mul_conj H hH v w)]
    simp only [RCLike.im_eq_complex_im,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      complexSource_re,complexSource_im,mul_neg,neg_add_eq_sub]
    rw [integral_sub (source_integrable_mul H hH (Complex.I • v) w) (source_integrable_mul H hH v (Complex.I • w)),
      integral_source_mul H hH,integral_source_mul H hH,complex_pair_I_left,complex_pair_I_right]
    simp
    ring

theorem integral_complexSource_mul (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    (∫z,complexSource v z*complexSource w z ∂law H)=0 := by
  apply Complex.ext
  · rw [←RCLike.re_eq_complex_re,←integral_re (complexSource_integrable_mul H hH v w)]
    simp only [RCLike.re_eq_complex_re,Complex.mul_re,complexSource_re,complexSource_im]
    rw [integral_sub (source_integrable_mul H hH v w) (source_integrable_mul H hH (Complex.I • v) (Complex.I • w)),
      integral_source_mul H hH,integral_source_mul H hH,complex_pair_I_both]
    simp
  · rw [←RCLike.im_eq_complex_im,←integral_im (complexSource_integrable_mul H hH v w)]
    simp only [RCLike.im_eq_complex_im,Complex.mul_im,complexSource_re,complexSource_im]
    rw [integral_add (source_integrable_mul H hH v (Complex.I • w)) (source_integrable_mul H hH (Complex.I • v) w),
      integral_source_mul H hH,integral_source_mul H hH,complex_pair_I_left,complex_pair_I_right]
    simp


lemma inverse_real_smul (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β) :
    (β • H)⁻¹=β⁻¹ • H⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)]
  simp [hβ.ne']

omit [DecidableEq ι] in
lemma pair_real_smul (H : Matrix ι ι ℂ) (β : ℝ) (v w : ι → ℂ) :
    star v ⬝ᵥ ((β • H) *ᵥ w)=β • (star v ⬝ᵥ (H *ᵥ w)) := by
  simp only [Matrix.smul_mulVec,dotProduct_smul]

omit [DecidableEq ι] in
lemma quadratic_real_scale (H : Matrix ι ι ℂ) (β : ℝ) (v : ι → ℂ) :
    quadratic (β • H) v=β*quadratic H v := by
  rw [quadratic,pair_real_smul,Complex.real_smul,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,quadratic]

/-- The inverse coupling is carried by the actual density, not by a covariance convention. -/
theorem mgf_source_scaled (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β)
    (v : ι → ℂ) (t : ℝ) :
    mgf (source v) (law (β • H)) t=Real.exp (quadratic H⁻¹ v*t^2/(2*β)) := by
  rw [mgf_source (β • H) (hH.smul hβ),inverse_real_smul H hH hβ,quadratic_real_scale]
  congr 1
  ring

theorem covariance_source_scaled (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β)
    (v w : ι → ℂ) :
    covariance (source v) (source w) (law (β • H))=(star v ⬝ᵥ (H⁻¹ *ᵥ w)).re/β := by
  rw [covariance_source (β • H) (hH.smul hβ),inverse_real_smul H hH hβ,pair_real_smul,Complex.real_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem covariance_source_sq_scaled (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β)
    (v w : ι → ℂ) :
    covariance (fun z=>(source v z)^2) (fun z=>(source w z)^2) (law (β • H))=
      2*((star v ⬝ᵥ (H⁻¹ *ᵥ w)).re)^2/β^2 := by
  rw [covariance_source_sq (β • H) (hH.smul hβ),inverse_real_smul H hH hβ,pair_real_smul,Complex.real_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem covariance_source_shift_sq_scaled (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β)
    (v w : ι → ℂ) (a b : ℝ) :
    covariance (fun z=>(source v z+a)^2) (fun z=>(source w z+b)^2) (law (β • H))=
      2*((star v ⬝ᵥ (H⁻¹ *ᵥ w)).re)^2/β^2+4*a*b*(star v ⬝ᵥ (H⁻¹ *ᵥ w)).re/β := by
  rw [covariance_source_shift_sq (β • H) (hH.smul hβ),inverse_real_smul H hH hβ,pair_real_smul,Complex.real_smul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem integral_complexSource_mul_conj_scaled (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β)
    (v w : ι → ℂ) :
    (∫z,complexSource v z*star (complexSource w z) ∂law (β • H))=
      ((2/β:ℝ):ℂ)*(star v ⬝ᵥ (H⁻¹ *ᵥ w)) := by
  rw [integral_complexSource_mul_conj (β • H) (hH.smul hβ),inverse_real_smul H hH hβ,
    pair_real_smul,Complex.real_smul]
  push_cast
  ring

omit [DecidableEq ι] in
lemma complexSource_norm_sq_eq (v z : ι → ℂ) :
    ‖complexSource v z‖^2=(source v z)^2+(source (Complex.I • v) z)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,complexSource_re,complexSource_im]
  ring

lemma complexSource_norm_sq_memLp (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι → ℂ) :
    MemLp (fun z=>‖complexSource v z‖^2) 2 (law H) := by
  have he : (fun z=>‖complexSource v z‖^2)=(fun z=>(source v z)^2)+(fun z=>(source (Complex.I • v) z)^2) := by
    funext z
    exact complexSource_norm_sq_eq v z
  rw [he]
  exact (source_sq_memLp H hH v).add (source_sq_memLp H hH (Complex.I • v))

theorem covariance_complexSource_norm_sq (H : Matrix ι ι ℂ) (hH : H.PosDef) (v w : ι → ℂ) :
    covariance (fun z=>‖complexSource v z‖^2) (fun z=>‖complexSource w z‖^2) (law H)=
      4*‖star v ⬝ᵥ (H⁻¹ *ᵥ w)‖^2 := by
  let :=isProbability_law H hH
  have he (u : ι → ℂ) : (fun z=>‖complexSource u z‖^2)=
      (fun z=>(source u z)^2)+(fun z=>(source (Complex.I • u) z)^2) :=by
    funext z
    exact complexSource_norm_sq_eq u z
  rw [he v,he w,
    covariance_add_left (source_sq_memLp H hH v) (source_sq_memLp H hH (Complex.I • v))
      ((source_sq_memLp H hH w).add (source_sq_memLp H hH (Complex.I • w))),
    covariance_add_right (source_sq_memLp H hH v) (source_sq_memLp H hH w) (source_sq_memLp H hH (Complex.I • w)),
    covariance_add_right (source_sq_memLp H hH (Complex.I • v)) (source_sq_memLp H hH w) (source_sq_memLp H hH (Complex.I • w))]
  simp_rw [covariance_source_sq H hH]
  rw [complex_pair_I_both,complex_pair_I_left,complex_pair_I_right,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem covariance_complexSource_norm_sq_scaled (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β)
    (v w : ι → ℂ) :
    covariance (fun z=>‖complexSource v z‖^2) (fun z=>‖complexSource w z‖^2) (law (β • H))=
      4*‖star v ⬝ᵥ (H⁻¹ *ᵥ w)‖^2/β^2 := by
  rw [covariance_complexSource_norm_sq (β • H) (hH.smul hβ),inverse_real_smul H hH hβ,
    pair_real_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
  ring

/-- The scalar quadratic Wilson normalization cancels the inverse-coupling factors. -/
theorem covariance_centered_source_energy (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β)
    (v w : ι → ℂ) :
    covariance (fun z=>(β/2)*((source v z)^2-∫y,(source v y)^2 ∂law (β • H)))
      (fun z=>(β/2)*((source w z)^2-∫y,(source w y)^2 ∂law (β • H))) (law (β • H))=
      (1/2:ℝ)*((star v ⬝ᵥ (H⁻¹ *ᵥ w)).re)^2 := by
  let :=isProbability_law (β • H) (hH.smul hβ)
  rw [covariance_const_mul_left,covariance_const_mul_right,
    covariance_sub_const_left ((source_sq_memLp (β • H) (hH.smul hβ) v).integrable (by norm_num)),
    covariance_sub_const_right ((source_sq_memLp (β • H) (hH.smul hβ) w).integrable (by norm_num)),
    covariance_source_sq_scaled H hH hβ]
  field_simp [hβ.ne']

/-- Two charged real directions use one complex Lebesgue coordinate. -/
theorem covariance_centered_complexSource_energy (H : Matrix ι ι ℂ) (hH : H.PosDef) {β : ℝ} (hβ : 0<β)
    (v w : ι → ℂ) :
    covariance (fun z=>(β/2)*(‖complexSource v z‖^2-∫y,‖complexSource v y‖^2 ∂law (β • H)))
      (fun z=>(β/2)*(‖complexSource w z‖^2-∫y,‖complexSource w y‖^2 ∂law (β • H))) (law (β • H))=
      ‖star v ⬝ᵥ (H⁻¹ *ᵥ w)‖^2 := by
  let :=isProbability_law (β • H) (hH.smul hβ)
  rw [covariance_const_mul_left,covariance_const_mul_right,
    covariance_sub_const_left ((complexSource_norm_sq_memLp (β • H) (hH.smul hβ) v).integrable (by norm_num)),
    covariance_sub_const_right ((complexSource_norm_sq_memLp (β • H) (hH.smul hβ) w).integrable (by norm_num)),
    covariance_complexSource_norm_sq_scaled H hH hβ]
  field_simp [hβ.ne']
  ring

#print axioms covariance_complexSource_norm_sq
#print axioms covariance_centered_source_energy
#print axioms covariance_centered_complexSource_energy
#print axioms isProbability_law
#print axioms integral_source_pow_eq
#print axioms covariance_source_shift_sq
#print axioms covariance_source_shift_sq_scaled
#print axioms covariance_source
#print axioms covariance_source_sq
#print axioms integral_complexSource_mul_conj
#print axioms integral_complexSource_mul
#print axioms mgf_source_scaled
#print axioms covariance_source_scaled
#print axioms integral_complexSource_mul_conj_scaled
end Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
