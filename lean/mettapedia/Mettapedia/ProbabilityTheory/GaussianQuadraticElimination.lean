import Mettapedia.ProbabilityTheory.GaussianSchurComplement

/-!
# Stationary lifts and inverse bounds for Gaussian quadratic forms

The stationary lift of a penalized complex quadratic has exactly the Schur
cost. A coercivity bound gives an inverse-form bound with the same counting
normalization. The external form may have gauge zero modes: only the
conditional matrix is inverted. These statements do not choose a convention
for real or complex Gaussian covariances.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical ComplexOrder Matrix
namespace Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

def quadratic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

lemma adjoint_dot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : Matrix κ ι ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    star (E *ᵥ v) ⬝ᵥ w=star v ⬝ᵥ (E.conjTranspose *ᵥ w) := by
  rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec]

lemma normSum_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ((∑i,‖v i‖^2 : ℝ):ℂ)=star v ⬝ᵥ v := by
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
    Complex.ofReal_sum,Complex.ofReal_pow]

lemma real_dot_symm {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    (star v ⬝ᵥ w).re=(star w ⬝ᵥ v).re := by
  rw [Matrix.star_dotProduct]
  rfl

lemma square_norm_sub {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    (∑i,‖v i-w i‖^2)=(∑i,‖v i‖^2)+(∑i,‖w i‖^2)-2*(star v ⬝ᵥ w).re := by
  have h : (star (v-w) ⬝ᵥ (v-w))=
      star v ⬝ᵥ v+star w ⬝ᵥ w-(star v ⬝ᵥ w+star w ⬝ᵥ v) := by
    simp only [star_sub,dotProduct_sub,sub_dotProduct]
    ring
  have hr:=congrArg Complex.re h
  rw [←normSum_eq_dot (v-w),←normSum_eq_dot v,←normSum_eq_dot w] at hr
  simpa only [Complex.ofReal_re,Complex.add_re,Complex.sub_re,real_dot_symm v w,
    Pi.sub_apply,two_mul] using hr

lemma restricted_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : Matrix κ ι ℂ) (A : Matrix κ κ ℂ) (v : ι → ℂ) :
    quadratic (E.conjTranspose*A*E) v=quadratic A (E *ᵥ v) := by
  unfold quadratic
  simp only [←Matrix.mulVec_mulVec,←adjoint_dot]

/-- The exact stationary lift pays the Schur quadratic. No positivity of the
external form or invertibility on gauge directions is required. -/
lemma stationary_cost {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (α : ℝ)
    (v : κ → ℂ) (w : ι → ℂ)
    (hw : (A+(α:ℂ) • (Q.conjTranspose*Q)) *ᵥ w=(α:ℂ) • (Q.conjTranspose *ᵥ v)) :
    quadratic A w+α*(∑i,‖v i-(Q *ᵥ w) i‖^2)=
      α*(∑i,‖v i‖^2)-α*(star v ⬝ᵥ (Q *ᵥ w)).re := by
  have h:=congrArg (fun z=> (star w ⬝ᵥ z).re) hw
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,←Matrix.mulVec_mulVec,←adjoint_dot,
    ←normSum_eq_dot,Complex.ofReal_re,real_dot_symm (Q *ᵥ w) v] at h
  rw [square_norm_sub]
  unfold quadratic
  linarith

def minimizer {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (α : ℝ) (v : κ → ℂ) : ι → ℂ:=
  H⁻¹ *ᵥ ((α:ℂ) • (Q.conjTranspose *ᵥ v))

lemma minimizer_stationary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (α : ℝ) (hH : H.PosDef) (v : κ → ℂ) :
    H *ᵥ minimizer H Q α v=(α:ℂ) • (Q.conjTranspose *ᵥ v) := by
  rw [minimizer,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),Matrix.one_mulVec]

lemma minimizer_cost {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (α : ℝ)
    (hH : (A+(α:ℂ) • (Q.conjTranspose*Q)).PosDef) (v : κ → ℂ) :
    quadratic A (minimizer (A+(α:ℂ) • (Q.conjTranspose*Q)) Q α v)+
      α*(∑i,‖v i-(Q *ᵥ minimizer (A+(α:ℂ) • (Q.conjTranspose*Q)) Q α v) i‖^2)=
      quadratic ((α:ℂ) • 1-(α:ℂ)^2 •
        (Q*(A+(α:ℂ) • (Q.conjTranspose*Q))⁻¹*Q.conjTranspose)) v := by
  rw [stationary_cost A Q α v _ (minimizer_stationary _ _ _ hH v)]
  simp only [quadratic,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ←normSum_eq_dot,Complex.ofReal_re]
  simp only [minimizer,Matrix.mulVec_smul,←Matrix.mulVec_mulVec,dotProduct_smul,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul]
  ring

lemma quadratic_im_zero {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (v : ι → ℂ) : (star v ⬝ᵥ (H *ᵥ v)).im=0 := by
  have hs:=Matrix.star_dotProduct v (H *ᵥ v)
  rw [adjoint_dot,hH.eq] at hs
  have hi:=congrArg Complex.im hs
  simp only [Complex.star_def,Complex.conj_im] at hi
  linarith

lemma posDef_of_lower {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) {γ : ℝ} (hγ : 0<γ)
    (h : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v) : H.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hH,?_⟩
  intro v hv
  have hne : ∃i,v i≠0 := by
    by_contra hn
    apply hv
    funext i
    have hh : ∀k,v k=0:=by simpa only [not_exists,not_not] using hn
    exact hh i
  obtain ⟨i,hi⟩:=hne
  have hm : 0<∑k,‖v k‖^2:=sum_pos' (fun k _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  exact Complex.pos_iff.mpr ⟨(mul_pos hγ hm).trans_le (h v),(quadratic_im_zero H hH v).symm⟩

/-- A coercivity rate bounds the exact inverse quadratic, with counting-sum
normalization. This is a matrix statement, before any Gaussian convention. -/
lemma inverse_quadratic_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ : ℝ} (hγ : 0<γ)
    (h : ∀v : ι → ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v) (v : ι → ℂ) :
    quadratic H⁻¹ v≤(∑i,‖v i‖^2)/γ := by
  let y:=H⁻¹ *ᵥ v
  have hy : H *ᵥ y=v := by
    rw [show y=H⁻¹ *ᵥ v from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),Matrix.one_mulVec]
  have he : quadratic H y=quadratic H⁻¹ v := by
    unfold quadratic
    rw [hy,real_dot_symm]
  have hc:=h y
  rw [he] at hc
  have hcγ:=mul_le_mul_of_nonneg_left hc hγ.le
  have hs:=square_norm_sub ((γ:ℂ) • y) v
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,←mul_sum,star_smul,Complex.star_def,Complex.conj_ofReal,
    smul_dotProduct,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hs
  have hd : (star y ⬝ᵥ v).re=quadratic H⁻¹ v := real_dot_symm y v
  rw [hd] at hs
  have hn : 0≤∑i,‖(γ:ℂ)*y i-v i‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  rw [hs] at hn
  apply (le_div_iff₀ hγ).mpr
  nlinarith only [hcγ,hn]

end Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
