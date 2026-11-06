/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.LocalizedResolvent
import Mettapedia.ProbabilityTheory.GaussianQuadraticMoments

/-!
# Regional inverses and the response to fixed exterior data

Every principal restriction of a positive Hermitian matrix inherits its
quadratic lower and upper bounds and its exponentially weighted rows.
The ambient exponential volume bound therefore also controls the inverse
rows on an arbitrary region, with no dependence on its shape or size.

For a region `S` and exterior data `b`, the exact regional minimizer is
`m = -H_SS inverse * H_S,Sc * b`. If both inverse and precision rows are
controlled at rate eta, then `norm (m i) <= A*C*B*exp (-eta*R)` whenever
`i` is at distance at least `R` from the complement and `norm b <= B`.
Completing the square retains the exact partition factor
`exp (quadratic H_SS m / 2)`, including its dependence on the exterior.

The explicit collar `log (1 + beta*G/delta)/eta` reduces a response of
size `G` to `delta/beta`. Its logarithmic growth is proved separately.
These are finite matrix and Gaussian statements; no nonlinear Gibbs
comparison or bound on a changing regional normalization is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000
open Finset Matrix
open scoped Classical ComplexOrder
namespace Mettapedia.ProbabilityTheory.RegionalResolvent
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extend a regional vector by zero in the ambient finite coordinate space. -/
def extend (S : Finset ι) (x : S → ℂ) (i : ι) : ℂ :=
  if h : i∈S then x ⟨i,h⟩ else 0

lemma extend_mass (S : Finset ι) (x : S → ℂ) :
    (∑i,‖extend S x i‖^2)=∑i : S,‖x i‖^2 := by
  have he (i : ι) : ‖extend S x i‖^2=(if h : i∈S then ‖x ⟨i,h⟩‖^2 else 0) := by
    unfold extend
    split_ifs <;> simp
  simp_rw [he]
  exact (Finset.sum_attach_eq_sum_dite S (fun i=>‖x i‖^2)).symm

lemma sum_extend_mul (S : Finset ι) (x : S → ℂ) (f : ι → ℂ) :
    (∑i,f i*extend S x i)=∑i : S,f i*x i := by
  have he (i : ι) : f i*extend S x i=(if h : i∈S then f i*x ⟨i,h⟩ else 0) := by
    unfold extend
    split_ifs <;> simp
  simp_rw [he]
  exact (Finset.sum_attach_eq_sum_dite S (fun i=>f i*x i)).symm

lemma sum_star_extend_mul (S : Finset ι) (x : S → ℂ) (f : ι → ℂ) :
    (∑i,star (extend S x i)*f i)=∑i : S,star (x i)*f i := by
  have he (i : ι) : star (extend S x i)*f i=
      (if h : i∈S then star (x ⟨i,h⟩)*f i else 0) := by
    unfold extend
    split_ifs <;> simp
  simp_rw [he]
  exact (Finset.sum_attach_eq_sum_dite S (fun i=>star (x i)*f i)).symm

lemma extend_quadratic (S : Finset ι) (H : Matrix ι ι ℂ) (x : S → ℂ) :
    quadratic H (extend S x)=quadratic (H.submatrix Subtype.val Subtype.val) x := by
  unfold quadratic Matrix.mulVec dotProduct
  simp only [Pi.star_apply,sum_extend_mul,sum_star_extend_mul,Matrix.submatrix_apply]

open Mettapedia.ProbabilityTheory.LocalizedResolvent
variable [PseudoMetricSpace ι]

/-- Arbitrary principal restrictions retain the ambient inverse-row constants. -/
theorem principal_inverse_rows (S : Finset ι) (H : Matrix ι ι ℂ) (hH : H.PosDef)
    {γ M η C V : ℝ} (hγ : 0<γ) (hM : γ<M) (hη : 0≤η) (hC : 0≤C)
    (hlo : ∀x : ι→ℂ,γ*(∑i,‖x i‖^2)≤quadratic H x)
    (hhi : ∀x : ι→ℂ,quadratic H x≤M*(∑i,‖x i‖^2))
    (hw : WeightedRows H η C)
    (hvol : ∀i : ι,(∑j,Real.exp (-(inverseDecayRate γ M η C/2)*dist i j))≤V) :
    WeightedRows (H.submatrix Subtype.val Subtype.val : Matrix S S ℂ)⁻¹
      (inverseDecayRate γ M η C/2) ((2/γ)*V) := by
  apply inverse_weighted_row _ (hH.submatrix Subtype.val_injective) hγ hM hη hC
  · intro x
    simpa only [←extend_quadratic,←extend_mass] using hlo (extend S x)
  · intro x
    simpa only [←extend_quadratic,←extend_mass] using hhi (extend S x)
  · exact weightedRows_restrict Subtype.val Subtype.val_injective (fun _ _=>le_rfl) hη hw
  · intro i
    calc
      _ = ∑j∈S,Real.exp (-(inverseDecayRate γ M η C/2)*dist i.val j) :=
        Finset.sum_coe_sort S _
      _ ≤ ∑j : ι,Real.exp (-(inverseDecayRate γ M η C/2)*dist i.val j) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Real.exp_nonneg _)
      _ ≤ V := hvol i.val

/-- The exact linear forcing induced by the fixed exterior coordinates. -/
def boundaryLoad (S : Finset ι) (H : Matrix ι ι ℂ) (b : ι→ℂ) (i : S) : ℂ :=
  ∑j∈Sᶜ,H i.val j*b j

/-- The minimizer relative to the ambient reference center. -/
def boundaryResponse (S : Finset ι) (H : Matrix ι ι ℂ) (b : ι→ℂ) : S→ℂ :=
  -((H.submatrix Subtype.val Subtype.val : Matrix S S ℂ)⁻¹ *ᵥ boundaryLoad S H b)

omit [PseudoMetricSpace ι] in
theorem boundaryResponse_stationary (S : Finset ι) (H : Matrix ι ι ℂ) (hH : H.PosDef)
    (b : ι→ℂ) :
    (H.submatrix Subtype.val Subtype.val : Matrix S S ℂ) *ᵥ boundaryResponse S H b=
      -boundaryLoad S H b := by
  have hp := hH.submatrix (e:=fun i : S=>i.val) Subtype.val_injective
  rw [boundaryResponse,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),Matrix.one_mulVec]

omit [PseudoMetricSpace ι] in
theorem boundaryResponse_completion (S : Finset ι) (H : Matrix ι ι ℂ) (hH : H.PosDef)
    (b : ι→ℂ) (z : S→ℂ) :
    quadratic (H.submatrix Subtype.val Subtype.val) z+
        2*(star z ⬝ᵥ boundaryLoad S H b).re=
      quadratic (H.submatrix Subtype.val Subtype.val) (z-boundaryResponse S H b)-
        quadratic (H.submatrix Subtype.val Subtype.val) (boundaryResponse S H b) := by
  have hp := hH.submatrix (e:=fun i : S=>i.val) Subtype.val_injective
  have h := GaussianQuadraticMoments.quadratic_sub _ hp.isHermitian
    z (boundaryResponse S H b)
  rw [boundaryResponse_stationary S H hH b,dotProduct_neg,Complex.neg_re] at h
  linarith only [h]

omit [PseudoMetricSpace ι] in
/-- The regional partition retains the exterior-dependent minimum shift. -/
theorem boundaryResponse_partition (S : Finset ι) (H : Matrix ι ι ℂ) (hH : H.PosDef)
    (b : ι→ℂ) :
    (∫z : S→ℂ,Real.exp (-(quadratic (H.submatrix Subtype.val Subtype.val) z+
        2*(star z ⬝ᵥ boundaryLoad S H b).re)/2))=
      Real.exp (quadratic (H.submatrix Subtype.val Subtype.val) (boundaryResponse S H b)/2)*
        GaussianMatrixIntegral.partition
          (H.submatrix Subtype.val Subtype.val : Matrix S S ℂ) := by
  simp_rw [boundaryResponse_completion S H hH b]
  have he (z : S→ℂ) :
      Real.exp (-(quadratic (H.submatrix Subtype.val Subtype.val) (z-boundaryResponse S H b)-
        quadratic (H.submatrix Subtype.val Subtype.val) (boundaryResponse S H b))/2)=
      Real.exp (quadratic (H.submatrix Subtype.val Subtype.val) (boundaryResponse S H b)/2)*
        GaussianMatrixIntegral.density
          (H.submatrix Subtype.val Subtype.val) (z-boundaryResponse S H b) := by
    unfold GaussianMatrixIntegral.density quadratic
    rw [←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_sub_right_eq_self]
  rfl

/-- Exterior data affect an interior coordinate exponentially little in its
distance to the entire complement, including for irregular regions. -/
theorem boundaryResponse_bound (S : Finset ι) (H : Matrix ι ι ℂ)
    {η A C B R : ℝ} (hη : 0≤η) (hC : 0≤C) (hB : 0≤B)
    (hI : WeightedRows (H.submatrix Subtype.val Subtype.val : Matrix S S ℂ)⁻¹ η A)
    (hH : WeightedRows H η C) (b : ι→ℂ) (hb : ∀j,‖b j‖≤B)
    (i : S) (hsep : ∀j,j∉S→R≤dist i.val j) :
    ‖boundaryResponse S H b i‖≤A*C*B*Real.exp (-η*R) := by
  let K := (H.submatrix Subtype.val Subtype.val : Matrix S S ℂ)⁻¹
  have hp (u : S) (j : ι) (hj : j∈Sᶜ) :
      ‖K i u*(H u.val j*b j)‖≤
        (Real.exp (η*dist i u)*‖K i u‖)*
          (Real.exp (η*dist u.val j)*‖H u.val j‖)*(B*Real.exp (-η*R)) := by
    have hd := (hsep j (mem_compl.mp hj)).trans (dist_triangle i.val u.val j)
    have he : 1≤Real.exp (η*dist i u)*Real.exp (η*dist u.val j)*Real.exp (-η*R) := by
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      change 0≤η*dist i.val u.val+η*dist u.val j+-η*R
      nlinarith only [mul_nonneg hη (sub_nonneg.mpr hd)]
    rw [norm_mul,norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (hb j)
      (mul_nonneg (norm_nonneg (K i u)) (norm_nonneg (H u.val j)))
    have h2 := mul_le_mul_of_nonneg_right he
      (mul_nonneg (mul_nonneg (norm_nonneg (K i u)) (norm_nonneg (H u.val j))) hB)
    nlinarith only [h1,h2]
  have hrow (u : S) : (∑j∈Sᶜ,Real.exp (η*dist u.val j)*‖H u.val j‖)≤C :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)).trans (hH u.val)
  calc
    ‖boundaryResponse S H b i‖=‖∑u : S,∑j∈Sᶜ,K i u*(H u.val j*b j)‖ := by
      simp only [boundaryResponse,Pi.neg_apply,norm_neg,Matrix.mulVec,dotProduct,boundaryLoad,mul_sum,K]
    _ ≤ ∑u : S,∑j∈Sᶜ,‖K i u*(H u.val j*b j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _=>norm_sum_le _ _))
    _ ≤ ∑u : S,∑j∈Sᶜ,(Real.exp (η*dist i u)*‖K i u‖)*
          (Real.exp (η*dist u.val j)*‖H u.val j‖)*(B*Real.exp (-η*R)) :=
      sum_le_sum (fun u _=>sum_le_sum (fun j hj=>hp u j hj))
    _ = (∑u : S,(Real.exp (η*dist i u)*‖K i u‖)*
          (∑j∈Sᶜ,Real.exp (η*dist u.val j)*‖H u.val j‖))*(B*Real.exp (-η*R)) := by
      simp only [sum_mul,mul_sum]
    _ ≤ ((∑u : S,Real.exp (η*dist i u)*‖K i u‖)*C)*(B*Real.exp (-η*R)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [sum_mul]
      exact sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (hrow u) (by positivity))
    _ ≤ (A*C)*(B*Real.exp (-η*R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hI i) hC) (by positivity)
    _ = _ := by ring

/-- A collar sufficient to reduce an exponential response from `G` to `delta/beta`. -/
def thermalBuffer (η G δ β : ℝ) : ℝ := Real.log (1+β*G/δ)/η
def bufferBudget (η G δ : ℝ) : ℝ := 1+(1+Real.log (1+G/δ))/η

lemma thermalBuffer_nonneg {η G δ β : ℝ} (hη : 0<η) (hG : 0≤G) (hδ : 0<δ) (hβ : 0≤β) :
    0≤thermalBuffer η G δ β := by
  exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hη.le

lemma bufferBudget_pos {η G δ : ℝ} (hη : 0<η) (hG : 0≤G) (hδ : 0<δ) :
    0<bufferBudget η G δ := by
  have hl : 0≤Real.log (1+G/δ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  unfold bufferBudget
  positivity

theorem thermalBuffer_decay {η G δ β R : ℝ}
    (hη : 0<η) (hG : 0≤G) (hδ : 0<δ) (hβ : 0<β)
    (hR : thermalBuffer η G δ β≤R) : G*Real.exp (-η*R)≤δ/β := by
  have hp : 0<1+β*G/δ := by positivity
  have hh : Real.log (1+β*G/δ)≤η*R := by
    rw [thermalBuffer,div_le_iff₀ hη] at hR
    linarith only [hR]
  have he : 1+β*G/δ≤Real.exp (η*R) := by
    simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hh
  have hm:=mul_le_mul_of_nonneg_right (show β*G/δ≤Real.exp (η*R) by linarith only [he])
    (Real.exp_pos (-η*R)).le
  have hz : Real.exp (η*R)*Real.exp (-η*R)=1 := by
    rw [←Real.exp_add]
    simp
  rw [hz] at hm
  have hm' : β*(G*Real.exp (-η*R))/δ≤1 := by
    calc
      _=β*G/δ*Real.exp (-η*R) := by ring
      _≤1 := hm
  have h := (div_le_iff₀ hδ).mp hm'
  apply (le_div_iff₀ hβ).mpr
  nlinarith only [h]

theorem thermalBuffer_logarithmic {η G δ β : ℝ}
    (hη : 0<η) (hG : 0≤G) (hδ : 0<δ) (hβ : 1≤β) :
    thermalBuffer η G δ β+1≤bufferBudget η G δ*(1+Real.log β) := by
  have hβ0 : 0<β := by linarith only [hβ]
  have hL : 0≤Real.log β := Real.log_nonneg hβ
  have hC : 0≤Real.log (1+G/δ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hp : 0<1+β*G/δ := by positivity
  have hm : 1+β*G/δ≤β*(1+G/δ) := by
    have he : β*G/δ=β*(G/δ) := by ring
    rw [he]
    nlinarith only [hβ]
  have hh := Real.log_le_log hp hm
  rw [Real.log_mul hβ0.ne' (by positivity : (1+G/δ)≠0)] at hh
  have ht : η*(thermalBuffer η G δ β+1)=Real.log (1+β*G/δ)+η := by
    unfold thermalBuffer
    field_simp [hη.ne']
  have hK : η*bufferBudget η G δ=η+1+Real.log (1+G/δ) := by
    unfold bufferBudget
    field_simp [hη.ne']
    ring
  have hu : η*(thermalBuffer η G δ β+1)≤η*(bufferBudget η G δ*(1+Real.log β)) := by
    rw [ht,←mul_assoc,hK]
    nlinarith only [hh,mul_nonneg hη.le hL,mul_nonneg hC hL]
  exact (mul_le_mul_iff_right₀ hη).mp hu
end Mettapedia.ProbabilityTheory.RegionalResolvent
