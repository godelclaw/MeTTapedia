/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
import Mettapedia.ProbabilityTheory.GaussianNonlinearSources
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Localized covariance of nonlinear Gaussian marks

Exact Schur innovation coordinates couple the right marginal to a variable
independent of the left region. The displacement covariance is bounded by the
cross entries of the full inverse precision and the upper precision bound.
This yields exponential spatial covariance for bounded nonlinear marks from
an inverse-entry estimate, with a constant depending on the left patch size
and the right mark's coordinate Lipschitz mass, rather than ambient volume.

For precision `beta * K`, coordinate Lipschitz constants measured in units of
`sqrt beta` cancel the Gaussian fluctuation scale. No bound is transported
through an elimination history. Relabeling uses the existing normalized-law
transport, including its partition integral.

The final section differentiates covariance under a fixed probability law in
the uniform norm, retaining both first-response terms and all three
second-response terms. The exact two-region partition correction keeps its
two local normalizers. These facts do not construct a nonlinear generated
Haar law, a connected expansion of arbitrary order, or a differentiated
comparison of a Gaussian completion with the original measure.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Finset Matrix Filter
open scoped Classical ComplexOrder
namespace Mettapedia.ProbabilityTheory.GaussianLocalizedCovariance

section Coupling
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma covariance_bounded_difference (f : X→ℝ) (g : X→ℝ) (h : X→ℝ)
    {M : ℝ} (hM : 0≤M) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) (hb : ∀x,|f x|≤M) :
    |covariance f g μ-covariance f h μ|≤2*M*(∫x,|g x-h x| ∂μ) :=by
  rw [←covariance_fun_sub_right hf hg hh]
  let u : X→ℝ:=fun x=>g x-h x
  have hu : MemLp u 2 μ:=hg.sub hh
  have hf1:=hf.integrable (by norm_num : (1:ENNReal)≤2)
  have hu1:=hu.integrable (by norm_num : (1:ENNReal)≤2)
  have hmean : |∫x,f x ∂μ|≤M:=by
    simpa only [Real.norm_eq_abs,integral_const,probReal_univ,one_smul,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=μ) (f:=f) (C:=M) (Eventually.of_forall (fun x=>by simpa using hb x))
  rw [covariance_eq_sub hf hu]
  calc
    _≤|∫x,f x*u x ∂μ|+|(∫x,f x ∂μ)*(∫x,u x ∂μ)|:=abs_sub _ _
    _≤M*(∫x,|u x| ∂μ)+M*(∫x,|u x| ∂μ):=by
      apply add_le_add
      · simpa only [Real.norm_eq_abs,integral_const_mul] using
          (norm_integral_le_of_norm_le (f:=fun x=>f x*u x) (hu1.abs.const_mul M)
            (Eventually.of_forall (fun x=>by
              rw [Real.norm_eq_abs,abs_mul]
              exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _))))
      · rw [abs_mul]
        exact mul_le_mul hmean (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm u)
          (abs_nonneg _) hM
    _=2*M*(∫x,|g x-h x| ∂μ):=by dsimp only [u];ring

lemma product_coupling_covariance (f : X→ℝ) (g : X×Y→ℝ) (g₀ : Y→ℝ)
    {M : ℝ} (hM : 0≤M) (hf : MemLp f 2 μ) (hg : MemLp g 2 (μ.prod ν))
    (hg₀ : MemLp g₀ 2 ν) (hb : ∀x,|f x|≤M)
    (d : X→ℝ) (hd : Integrable d μ) (hmove : ∀x y,|g (x,y)-g₀ y|≤d x) :
    |covariance (fun p : X×Y=>f p.1) g (μ.prod ν)|≤2*M*(∫x,d x ∂μ) :=by
  have hf' : MemLp (fun p : X×Y=>f p.1) 2 (μ.prod ν):=
    hf.comp_measurePreserving measurePreserving_fst
  have hg' : MemLp (fun p : X×Y=>g₀ p.2) 2 (μ.prod ν):=
    hg₀.comp_measurePreserving measurePreserving_snd
  have hz : covariance (fun p : X×Y=>f p.1) (fun p : X×Y=>g₀ p.2) (μ.prod ν)=0:=
    (indepFun_prod₀ hf.aemeasurable hg₀.aemeasurable).covariance_eq_zero hf' hg'
  have h:=covariance_bounded_difference (μ.prod ν) _ g _ hM hf' hg hg' (fun p=>hb p.1)
  rw [hz,sub_zero] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hM)
  have hd' : Integrable (fun p : X×Y=>d p.1) (μ.prod ν):=
    hd.comp_fst ν
  calc
    _≤∫p : X×Y,d p.1 ∂μ.prod ν:=integral_mono
      ((hg.sub hg').integrable (by norm_num)).abs hd' (fun p=>hmove p.1 p.2)
    _=∫x,d x ∂μ:=by simpa using integral_fun_fst (μ:=μ) (ν:=ν) d
end Coupling

open GaussianQuadraticMoments GaussianQuadraticElimination
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma complexSource_integrable (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι→ℂ) :
    Integrable (complexSource v) (law H) :=by
  let :=isProbability_law H hH
  apply Integrable.re_im_iff.mp
  constructor
  · simpa only [RCLike.re_eq_complex_re,complexSource_re] using
      (source_memLp H hH v 1).integrable (by norm_num)
  · simpa only [RCLike.im_eq_complex_im,complexSource_im] using
      (source_memLp H hH (Complex.I • v) 1).integrable (by norm_num)

lemma integral_complexSource_norm_sq (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι→ℂ) :
    (∫z,‖complexSource v z‖^2 ∂law H)=2*quadratic H⁻¹ v :=by
  have h:=congrArg Complex.re (integral_complexSource_mul_conj H hH v v)
  rw [←RCLike.re_eq_complex_re,←integral_re (complexSource_integrable_mul_conj H hH v v)] at h
  simp only [RCLike.re_eq_complex_re,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  simpa [quadratic] using h

lemma integral_complexSource_norm_le (H : Matrix ι ι ℂ) (hH : H.PosDef) (v : ι→ℂ)
    {r : ℝ} (hr : 0<r) (hvar : 2*quadratic H⁻¹ v≤r^2) :
    (∫z,‖complexSource v z‖ ∂law H)≤r :=by
  let :=isProbability_law H hH
  have hn:=(complexSource_integrable H hH v).norm
  have hq:=(complexSource_norm_sq_memLp H hH v).integrable (by norm_num)
  have h:=integral_mono (hn.const_mul (2*r)) (hq.add (integrable_const (r^2)))
    (fun z=>by change 2*r*‖complexSource v z‖≤‖complexSource v z‖^2+r^2; nlinarith only [sq_nonneg (‖complexSource v z‖-r)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hq (integrable_const (r^2)),
    integral_complexSource_norm_sq H hH v] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  nlinarith only [h,hvar,hr]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma row_source (D : Matrix κ ι ℂ) (k : κ) (x : ι→ℂ) :
    complexSource (star (D k)) x=(D*ᵥx) k :=by
  simp only [complexSource,star_star,Matrix.mulVec]

lemma shifted_product_covariance (S : Matrix ι ι ℂ) (H : Matrix κ κ ℂ)
    (hS : S.PosDef) (hH : H.PosDef) (D : Matrix κ ι ℂ)
    (f : (ι→ℂ)→ℝ) (g : (κ→ℂ)→ℝ) (hf : Continuous f) (hg : Continuous g)
    {M N : ℝ} (hM : 0≤M) (hfb : ∀x,|f x|≤M) (hgb : ∀y,|g y|≤N)
    (L r : κ→ℝ) (hL : ∀k,0≤L k) (hr : ∀k,0<r k)
    (hlip : ∀y z,|g y-g z|≤∑k,L k*‖y k-z k‖)
    (hvar : ∀k,L k≠0 → 2*quadratic S⁻¹ (star (D k))≤(r k)^2) :
    |covariance (fun p : (ι→ℂ)×(κ→ℂ)=>f p.1)
      (fun p=>g (p.2-D*ᵥp.1)) ((law S).prod (law H))|≤2*M*(∑k,L k*r k) :=by
  let :=isProbability_law S hS
  let :=isProbability_law H hH
  let d : (ι→ℂ)→ℝ:=fun x=>∑k,L k*‖(D*ᵥx) k‖
  have hi (k : κ) : Integrable (fun x : ι→ℂ=>‖(D*ᵥx) k‖) (law S):=by
    simpa only [row_source] using (complexSource_integrable S hS (star (D k))).norm
  have hd : Integrable d (law S):=integrable_finsetSum _ (fun k _=>(hi k).const_mul (L k))
  have hf2 : MemLp f 2 (law S):=MemLp.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using hfb x))
  have hg2 : MemLp g 2 (law H):=MemLp.of_bound hg.aestronglyMeasurable N
    (Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using hgb x))
  have hm : Continuous (fun p : (ι→ℂ)×(κ→ℂ)=>g (p.2-D*ᵥp.1)):=by
    apply hg.comp
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hgm : MemLp (fun p : (ι→ℂ)×(κ→ℂ)=>g (p.2-D*ᵥp.1)) 2 ((law S).prod (law H)):=
    MemLp.of_bound hm.aestronglyMeasurable N (Eventually.of_forall
      (fun p=>by simpa only [Real.norm_eq_abs] using hgb (p.2-D*ᵥp.1)))
  have hb:=product_coupling_covariance (law S) (law H) f _ g hM hf2 hgm hg2 hfb d hd (by
    intro x y
    simpa only [Pi.sub_apply,sub_sub_cancel_left,norm_neg] using hlip (y-D*ᵥx) y)
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫x,∑k,L k*‖(D*ᵥx) k‖ ∂law S)≤_
  rw [integral_finsetSum _ (fun k _=>(hi k).const_mul (L k))]
  apply sum_le_sum
  intro k _
  rw [integral_const_mul]
  by_cases hk : L k=0
  · simp [hk]
  apply mul_le_mul_of_nonneg_left _ (hL k)
  simpa only [row_source] using integral_complexSource_norm_le S hS (star (D k)) (hr k) (hvar k hk)

lemma schur_covariance_bound (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hK : (Matrix.fromBlocks A B B.conjTranspose H).PosDef) (hH : H.PosDef)
    (f : (ι→ℂ)→ℝ) (g : (κ→ℂ)→ℝ) (hf : Continuous f) (hg : Continuous g)
    {M N : ℝ} (hM : 0≤M) (hfb : ∀x,|f x|≤M) (hgb : ∀y,|g y|≤N)
    (L r : κ→ℝ) (hL : ∀k,0≤L k) (hr : ∀k,0<r k)
    (hlip : ∀y z,|g y-g z|≤∑k,L k*‖y k-z k‖)
    (hvar : ∀k,L k≠0 → 2*quadratic (A-B*H⁻¹*B.conjTranspose)⁻¹
      (star ((H⁻¹*B.conjTranspose) k))≤(r k)^2) :
    |covariance (fun z : (ι⊕κ)→ℂ=>f (z ∘ Sum.inl))
      (fun z=>g (z ∘ Sum.inr)) (law (Matrix.fromBlocks A B B.conjTranspose H))|≤
      2*M*(∑k,L k*r k) :=by
  let S:=A-B*H⁻¹*B.conjTranspose
  have hS : S.PosDef:=GaussianSchurComplement.schur_posDef A B H hK hH
  have hm:=(measurePreserving_schur_law A B H hK hH).symm
  have hc:=covariance_map (μ:=(law S).prod (law H))
    (X:=fun z : (ι⊕κ)→ℂ=>f (z ∘ Sum.inl))
    (Y:=fun z : (ι⊕κ)→ℂ=>g (z ∘ Sum.inr))
    (Z:=(schurCoordinates B H).symm)
    (hf.comp (continuous_pi (fun i=>continuous_apply (Sum.inl i)))).aestronglyMeasurable
    (hg.comp (continuous_pi (fun i=>continuous_apply (Sum.inr i)))).aestronglyMeasurable hm.measurable.aemeasurable
  rw [hm.map_eq] at hc
  rw [hc]
  convert shifted_product_covariance S H hS hH (H⁻¹*B.conjTranspose)
    f g hf hg hM hfb hgb L r hL hr hlip hvar using 1
  congr 2
  funext p
  change g (p.2-H⁻¹ *ᵥ (B.conjTranspose *ᵥ p.1))=g (p.2-(H⁻¹*B.conjTranspose)*ᵥp.1)
  rw [Matrix.mulVec_mulVec]

open GaussianSchurComplement

lemma shift_cross_inverse (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hK : (Matrix.fromBlocks A B B.conjTranspose H).PosDef) (hH : H.PosDef) :
    H⁻¹*B.conjTranspose=
      -((Matrix.fromBlocks A B B.conjTranspose H)⁻¹.submatrix Sum.inr Sum.inl*
        (A-B*H⁻¹*B.conjTranspose)) :=by
  let K:=Matrix.fromBlocks A B B.conjTranspose H
  let T:=stack (1 : Matrix ι ι ℂ) (-H⁻¹*B.conjTranspose)
  have hKT : K*T=stack (A-B*H⁻¹*B.conjTranspose) 0:=by
    rw [fromBlocks_mul_stack]
    simp only [Matrix.mul_one,Matrix.mul_neg,Matrix.neg_mul,←Matrix.mul_assoc,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),
      Matrix.one_mul,add_neg_cancel,←sub_eq_add_neg]
  have hi:=congrArg (fun Z=>K⁻¹*Z) hKT
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul K
    ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit),Matrix.one_mul] at hi
  ext k i
  have hh:=congrFun (congrFun hi (Sum.inr k)) i
  simp only [T,stack,Sum.elim_inr,Matrix.neg_mul,Matrix.neg_apply,Matrix.mul_apply,
    Fintype.sum_sum_type,Sum.elim_inl,Matrix.zero_apply,mul_zero,sum_const_zero,add_zero] at hh
  change (H⁻¹*B.conjTranspose) k i= -∑j,K⁻¹ (Sum.inr k) (Sum.inl j)*(A-B*H⁻¹*B.conjTranspose) j i
  exact neg_eq_iff_eq_neg.mp hh

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma star_row_mul (C : Matrix κ ι ℂ) (S : Matrix ι ι ℂ) (hS : S.IsHermitian) (k : κ) :
    star ((C*S) k)=S*ᵥstar (C k) :=by
  funext i
  simp only [Pi.star_apply,Matrix.mul_apply,star_sum,star_mul,Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  have hh : star (S j i)=S i j:=congrFun (congrFun hS i) j
  rw [hh]

lemma quadratic_inverse_image (S : Matrix ι ι ℂ) (hS : S.PosDef) (u : ι→ℂ) :
    quadratic S⁻¹ (S*ᵥu)=quadratic S u :=by
  unfold quadratic
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul S
    ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit),Matrix.one_mulVec,real_dot_symm]

lemma shift_variance_cross (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hK : (Matrix.fromBlocks A B B.conjTranspose H).PosDef) (hH : H.PosDef) (k : κ) :
    quadratic (A-B*H⁻¹*B.conjTranspose)⁻¹ (star ((H⁻¹*B.conjTranspose) k))=
      quadratic (A-B*H⁻¹*B.conjTranspose)
        (star ((Matrix.fromBlocks A B B.conjTranspose H)⁻¹.submatrix Sum.inr Sum.inl k)) :=by
  have hS:=schur_posDef A B H hK hH
  have hrow : star ((H⁻¹*B.conjTranspose) k)=
      -((A-B*H⁻¹*B.conjTranspose)*ᵥ
        star ((Matrix.fromBlocks A B B.conjTranspose H)⁻¹.submatrix Sum.inr Sum.inl k)):=by
    rw [←star_row_mul _ _ hS.isHermitian]
    funext i
    have hh:=congrFun (congrFun (shift_cross_inverse A B H hK hH) k) i
    change star ((H⁻¹*B.conjTranspose) k i)= -star _
    rw [hh]
    exact star_neg _
  rw [hrow]
  have hneg (T : Matrix ι ι ℂ) (u : ι→ℂ) : quadratic T (-u)=quadratic T u:=by
    simp [quadratic,star_neg,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg]
  rw [hneg,quadratic_inverse_image _ hS]

omit [DecidableEq ι] in
lemma schur_upper_of_upper (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hH : H.PosDef) {M : ℝ}
    (hbound : ∀z,quadratic (Matrix.fromBlocks A B B.conjTranspose H) z≤M*(∑i,‖z i‖^2))
    (x : ι→ℂ) : quadratic (A-B*H⁻¹*B.conjTranspose) x≤M*(∑i,‖x i‖^2) :=by
  have hu:=hbound (Sum.elim x (0 : κ→ℂ))
  rw [quadratic_fromBlocks] at hu
  simp only [Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re,mul_zero,quadratic,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,norm_zero,
    zero_pow (by decide : 2≠0),sum_const_zero,add_zero] at hu
  have hn:=(Complex.nonneg_iff.mp (hH.inv.posSemidef.dotProduct_mulVec_nonneg (B.conjTranspose*ᵥx))).1
  have hr:=restricted_quadratic B.conjTranspose H⁻¹ x
  rw [Matrix.conjTranspose_conjTranspose] at hr
  change quadratic (B*H⁻¹*B.conjTranspose) x=quadratic H⁻¹ (B.conjTranspose*ᵥx) at hr
  have he : quadratic (A-B*H⁻¹*B.conjTranspose) x=
      quadratic A x-quadratic (B*H⁻¹*B.conjTranspose) x:=by
    simp [quadratic,Matrix.sub_mulVec,dotProduct_sub]
  rw [he,hr]
  exact (sub_le_self _ hn).trans hu


lemma shift_variance_le (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hK : (Matrix.fromBlocks A B B.conjTranspose H).PosDef) (hH : H.PosDef)
    {M c : ℝ} (hM : 0≤M) (_hc : 0≤c)
    (hupper : ∀z,quadratic (Matrix.fromBlocks A B B.conjTranspose H) z≤M*(∑i,‖z i‖^2))
    (k : κ) (hcross : ∀i,‖(Matrix.fromBlocks A B B.conjTranspose H)⁻¹ (Sum.inr k) (Sum.inl i)‖≤c) :
    quadratic (A-B*H⁻¹*B.conjTranspose)⁻¹ (star ((H⁻¹*B.conjTranspose) k))≤
      M*(Fintype.card ι)*c^2 :=by
  rw [shift_variance_cross A B H hK hH k]
  apply (schur_upper_of_upper A B H hH hupper _).trans
  calc
    _≤M*(∑_i : ι,c^2):=by
      apply mul_le_mul_of_nonneg_left _ hM
      apply sum_le_sum
      intro i _
      simpa only [Pi.star_apply,norm_star,Matrix.submatrix_apply] using
        pow_le_pow_left₀ (norm_nonneg _) (hcross i) 2
    _=M*(Fintype.card ι)*c^2:=by simp;ring

/-- Nonlinear two-region covariance from the cross block of the full inverse precision.
Only the boundedness of the left mark and first coordinate derivatives of the right mark
are needed. The left patch size, rather than the ambient dimension, enters the constant. -/
theorem covariance_of_cross_inverse (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hK : (Matrix.fromBlocks A B B.conjTranspose H).PosDef) (hH : H.PosDef)
    (f : (ι→ℂ)→ℝ) (g : (κ→ℂ)→ℝ) (hf : Continuous f) (hg : Continuous g)
    {M N U : ℝ} (hM : 0≤M) (hU : 0<U) (hfb : ∀x,|f x|≤M) (hgb : ∀y,|g y|≤N)
    (L c : κ→ℝ) (hL : ∀k,0≤L k) (hc : ∀k,0<c k)
    (hlip : ∀y z,|g y-g z|≤∑k,L k*‖y k-z k‖)
    (hupper : ∀z,quadratic (Matrix.fromBlocks A B B.conjTranspose H) z≤U*(∑i,‖z i‖^2))
    (hcross : ∀k,L k≠0 → ∀i,‖(Matrix.fromBlocks A B B.conjTranspose H)⁻¹ (Sum.inr k) (Sum.inl i)‖≤c k) :
    |covariance (fun z : (ι⊕κ)→ℂ=>f (z ∘ Sum.inl))
      (fun z=>g (z ∘ Sum.inr)) (law (Matrix.fromBlocks A B B.conjTranspose H))|≤
      2*M*Real.sqrt (2*U*((Fintype.card ι:ℝ)+1))*(∑k,L k*c k) :=by
  let R:=Real.sqrt (2*U*((Fintype.card ι:ℝ)+1))
  have hR : 0<R:=Real.sqrt_pos.2 (by positivity)
  have hRsq : R^2=2*U*((Fintype.card ι:ℝ)+1):=Real.sq_sqrt (by positivity)
  have hb:=schur_covariance_bound A B H hK hH f g hf hg hM hfb hgb L
    (fun k=>R*c k) hL (fun k=>mul_pos hR (hc k)) hlip (by
      intro k hk
      have hv:=shift_variance_le A B H hK hH hU.le (hc k).le hupper k (hcross k hk)
      calc
        _≤2*(U*(Fintype.card ι)*(c k)^2):=by linarith only [hv]
        _≤(R*c k)^2:=by
          rw [mul_pow,hRsq]
          nlinarith only [hU,sq_nonneg (c k)])
  convert hb using 1
  simp_rw [show ∀k,L k*(R*c k)=R*(L k*c k) by intro k;ring]
  rw [←Finset.mul_sum]
  ring


/-- Thermal coordinate Lipschitz bounds cancel the inverse square-root coupling.
The precision bound and inverse cross bound refer to the unscaled matrix. -/
theorem covariance_thermal (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hK : (Matrix.fromBlocks A B B.conjTranspose H).PosDef) (hH : H.PosDef)
    {β : ℝ} (hβ : 0<β)
    (f : (ι→ℂ)→ℝ) (g : (κ→ℂ)→ℝ) (hf : Continuous f) (hg : Continuous g)
    {M N U : ℝ} (hM : 0≤M) (hU : 0<U) (hfb : ∀x,|f x|≤M) (hgb : ∀y,|g y|≤N)
    (L c : κ→ℝ) (hL : ∀k,0≤L k) (hc : ∀k,0<c k)
    (hlip : ∀y z,|g y-g z|≤Real.sqrt β*(∑k,L k*‖y k-z k‖))
    (hupper : ∀z,quadratic (Matrix.fromBlocks A B B.conjTranspose H) z≤U*(∑i,‖z i‖^2))
    (hcross : ∀k,L k≠0 → ∀i,‖(Matrix.fromBlocks A B B.conjTranspose H)⁻¹ (Sum.inr k) (Sum.inl i)‖≤c k) :
    |covariance (fun z : (ι⊕κ)→ℂ=>f (z ∘ Sum.inl))
      (fun z=>g (z ∘ Sum.inr)) (law (β • Matrix.fromBlocks A B B.conjTranspose H))|≤
      2*M*Real.sqrt (2*U*((Fintype.card ι:ℝ)+1))*(∑k,L k*c k) :=by
  let R:=Real.sqrt (2*U*((Fintype.card ι:ℝ)+1))
  have hR : 0<R:=Real.sqrt_pos.2 (by positivity)
  have hb : 0<Real.sqrt β:=Real.sqrt_pos.2 hβ
  have hb2 : (Real.sqrt β)^2=β:=Real.sq_sqrt hβ.le
  have hRsq : R^2=2*U*((Fintype.card ι:ℝ)+1):=Real.sq_sqrt (by positivity)
  have hs:=schur_posDef A B H hK hH
  have heD : (β • H)⁻¹*(β • B).conjTranspose=H⁻¹*B.conjTranspose:=by
    rw [inverse_real_smul H hH hβ,Matrix.conjTranspose_smul]
    simp only [star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_inv_cancel₀ (ne_of_gt hβ),one_smul]
  have hscaled:=schur_covariance_bound (β • A) (β • B) (β • H)
    (by simpa only [fromBlocks_real_smul] using hK.smul hβ) (hH.smul hβ)
    f g hf hg hM hfb hgb (fun k=>Real.sqrt β*L k) (fun k=>R*c k/Real.sqrt β)
    (fun k=>mul_nonneg hb.le (hL k)) (fun k=>div_pos (mul_pos hR (hc k)) hb)
    (by intro y z; simpa only [mul_assoc,←Finset.mul_sum] using hlip y z) (by
      intro k hk
      have hLk : L k≠0:=by intro he;apply hk;simp [he]
      rw [schur_real_smul A B H hH hβ,heD,inverse_real_smul _ hs hβ,quadratic_real_scale]
      have hv:=shift_variance_le A B H hK hH hU.le (hc k).le hupper k (hcross k hLk)
      rw [div_pow,mul_pow,hRsq,hb2]
      apply (le_div_iff₀ hβ).2
      have he : 2*(β⁻¹*quadratic (A-B*H⁻¹*B.conjTranspose)⁻¹
        (star ((H⁻¹*B.conjTranspose) k)))*β=
        2*quadratic (A-B*H⁻¹*B.conjTranspose)⁻¹ (star ((H⁻¹*B.conjTranspose) k)):=by field_simp
      rw [he]
      nlinarith only [hv,hU,sq_nonneg (c k)])
  rw [fromBlocks_real_smul] at hscaled
  convert hscaled using 1
  have he (k : κ) : (Real.sqrt β*L k)*(R*c k/Real.sqrt β)=R*(L k*c k):=by
    field_simp
  simp_rw [he]
  rw [←Finset.mul_sum]
  ring


/-- The thermal estimate on any partition of the original coordinates. -/
theorem covariance_thermal_partition {δ : Type*} [Fintype δ] [DecidableEq δ]
    (K : Matrix δ δ ℂ) (hK : K.PosDef) (e : (ι⊕κ)≃δ) {β : ℝ} (hβ : 0<β)
    (f : (ι→ℂ)→ℝ) (g : (κ→ℂ)→ℝ) (hf : Continuous f) (hg : Continuous g)
    {M N U : ℝ} (hM : 0≤M) (hU : 0<U) (hfb : ∀x,|f x|≤M) (hgb : ∀y,|g y|≤N)
    (L c : κ→ℝ) (hL : ∀k,0≤L k) (hc : ∀k,0<c k)
    (hlip : ∀y z,|g y-g z|≤Real.sqrt β*(∑k,L k*‖y k-z k‖))
    (hupper : ∀z,quadratic K z≤U*(∑i,‖z i‖^2))
    (hcross : ∀k,L k≠0 → ∀i,‖K⁻¹ (e (Sum.inr k)) (e (Sum.inl i))‖≤c k) :
    |covariance (fun z : δ→ℂ=>f (fun i=>z (e (Sum.inl i))))
      (fun z=>g (fun k=>z (e (Sum.inr k)))) (law (β • K))|≤
      2*M*Real.sqrt (2*U*((Fintype.card ι:ℝ)+1))*(∑k,L k*c k) :=by
  let A:=K.submatrix (fun i=>e (.inl i)) (fun i=>e (.inl i))
  let B:=K.submatrix (fun i=>e (.inl i)) (fun k=>e (.inr k))
  let H:=K.submatrix (fun k=>e (.inr k)) (fun k=>e (.inr k))
  have he : Matrix.fromBlocks A B B.conjTranspose H=K.submatrix e e:=by
    ext i k
    cases i with
    | inl i=>cases k <;>rfl
    | inr i=>
      cases k with
      | inl k=>exact congrFun (congrFun hK.isHermitian (e (.inr i))) (e (.inl k))
      | inr k=>rfl
  have hH : H.PosDef:=hK.submatrix (e.injective.comp Sum.inr_injective)
  have hMtx : (Matrix.fromBlocks A B B.conjTranspose H).PosDef:=by
    rw [he];exact hK.submatrix e.injective
  have hu : ∀z,quadratic (Matrix.fromBlocks A B B.conjTranspose H) z≤U*(∑i,‖z i‖^2):=by
    intro z
    rw [he]
    have hz : (z ∘ e.symm) ∘ e=z:=by funext i;simp
    rw [←hz,GaussianNonlinearSources.quadratic_comp_equiv, hz]
    convert hupper (z ∘ e.symm) using 1
    rw [←e.sum_comp (fun i=>‖(z ∘ e.symm) i‖^2)]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  have hb:=covariance_thermal A B H hMtx hH hβ f g hf hg hM hU hfb hgb L c hL hc hlip hu (by
    intro k hk i
    rw [he,Matrix.inv_submatrix_equiv]
    exact hcross k hk i)
  rw [he] at hb
  have hm:=GaussianNonlinearSources.law_comp_equiv (β • K) e
  have hh : β • K.submatrix e e=(β • K).submatrix e e:=rfl
  rw [hh] at hb
  have hcmap:=covariance_map (μ:=law (β • K))
    (X:=fun z : (ι⊕κ)→ℂ=>f (z ∘ Sum.inl))
    (Y:=fun z : (ι⊕κ)→ℂ=>g (z ∘ Sum.inr)) (Z:=fun z : δ→ℂ=>z ∘ e)
    (hf.comp (continuous_pi (fun i=>continuous_apply (Sum.inl i)))).aestronglyMeasurable
    (hg.comp (continuous_pi (fun i=>continuous_apply (Sum.inr i)))).aestronglyMeasurable hm.measurable.aemeasurable
  rw [hm.map_eq] at hcmap
  rw [hcmap] at hb
  exact hb


section Response
open scoped BoundedContinuousFunction
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Expectation is continuous in the uniform norm. -/
def expectationCLM : (X →ᵇ ℝ) →L[ℝ] ℝ:=
  LinearMap.mkContinuous
    { toFun f:=∫x,f x ∂μ
      map_add':=by intro f g;exact integral_add (f.integrable μ) (g.integrable μ)
      map_smul':=by intro c f;exact integral_smul c f }
    1 (fun f=>by change ‖∫x,f x ∂μ‖≤1*‖f‖;simpa only [one_mul] using f.norm_integral_le_norm μ)

lemma bounded_memLp (f : X →ᵇ ℝ) : MemLp f 2 μ:=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall (fun x=>f.norm_coe_le_norm x))

lemma covariance_bounded_eq (f g : X →ᵇ ℝ) :
    covariance f g μ=expectationCLM μ (f*g)-expectationCLM μ f*expectationCLM μ g:=
  covariance_eq_sub (bounded_memLp μ f) (bounded_memLp μ g)

/-- Differentiation acts on both marks; the probability law is fixed. -/
theorem hasDerivAt_covariance {f g : ℝ→(X →ᵇ ℝ)} {f' g' : X →ᵇ ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u=>covariance (f u) (g u) μ)
      (covariance f' (g t) μ+covariance (f t) g' μ) t:=by
  have hI (F : ℝ→(X →ᵇ ℝ)) (F' : X →ᵇ ℝ) (hF : HasDerivAt F F' t) :
      HasDerivAt (fun u=>expectationCLM μ (F u)) (expectationCLM μ F') t:=
    (expectationCLM μ).hasFDerivAt.comp_hasDerivAt t hF
  have hh:=(hI _ _ (hf.mul hg)).sub ((hI _ _ hf).mul (hI _ _ hg))
  simp_rw [covariance_bounded_eq]
  convert hh using 1 <;> first | rfl | (simp only [map_add];ring)

/-- The second derivative retains the mixed term with coefficient two.
Uniform-norm differentiation justifies the exchange with expectation. -/
theorem hasDerivAt_deriv_covariance {f g f₁ g₁ : ℝ→(X →ᵇ ℝ)}
    {f₂ g₂ : X →ᵇ ℝ} {t : ℝ}
    (hf : ∀u,HasDerivAt f (f₁ u) u) (hg : ∀u,HasDerivAt g (g₁ u) u)
    (hf₁ : HasDerivAt f₁ f₂ t) (hg₁ : HasDerivAt g₁ g₂ t) :
    HasDerivAt (deriv (fun u=>covariance (f u) (g u) μ))
      (covariance f₂ (g t) μ+2*covariance (f₁ t) (g₁ t) μ+
        covariance (f t) g₂ μ) t:=by
  have he : deriv (fun u=>covariance (f u) (g u) μ)=
      fun u=>covariance (f₁ u) (g u) μ+covariance (f u) (g₁ u) μ:=by
    funext u
    exact (hasDerivAt_covariance μ (hf u) (hg u)).deriv
  rw [he]
  convert (hasDerivAt_covariance μ hf₁ (hg t)).add
    (hasDerivAt_covariance μ (hf t) hg₁) using 1 <;> first | rfl | ring

/-- The normalized two-region correction retains both local partition factors. -/
theorem normalized_pair_correction (f g : X →ᵇ ℝ)
    (hf : expectationCLM μ f≠0) (hg : expectationCLM μ g≠0) :
    expectationCLM μ (f*g)/(expectationCLM μ f*expectationCLM μ g)-1=
      covariance f g μ/(expectationCLM μ f*expectationCLM μ g):=by
  rw [covariance_bounded_eq]
  field_simp


/-- Fixed coordinate pullbacks preserve the two-mark differentiation identity. -/
theorem hasDerivAt_deriv_covariance_comp {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z]
    (π₁ : C(X,Y)) (π₂ : C(X,Z))
    {f f₁ : ℝ→(Y →ᵇ ℝ)} {g g₁ : ℝ→(Z →ᵇ ℝ)}
    {f₂ : Y →ᵇ ℝ} {g₂ : Z →ᵇ ℝ} {t : ℝ}
    (hf : ∀u,HasDerivAt f (f₁ u) u) (hg : ∀u,HasDerivAt g (g₁ u) u)
    (hf₁ : HasDerivAt f₁ f₂ t) (hg₁ : HasDerivAt g₁ g₂ t) :
    HasDerivAt (deriv (fun u=>covariance (fun x=>f u (π₁ x)) (fun x=>g u (π₂ x)) μ))
      (covariance (fun x=>f₂ (π₁ x)) (fun x=>g t (π₂ x)) μ+
        2*covariance (fun x=>f₁ t (π₁ x)) (fun x=>g₁ t (π₂ x)) μ+
        covariance (fun x=>f t (π₁ x)) (fun x=>g₂ (π₂ x)) μ) t:=by
  let P₁:=BoundedContinuousFunction.compContinuousCLM ℝ ℝ π₁
  let P₂:=BoundedContinuousFunction.compContinuousCLM ℝ ℝ π₂
  have h := hasDerivAt_deriv_covariance μ (f := P₁ ∘ f) (g := P₂ ∘ g)
    (f₁ := P₁ ∘ f₁) (g₁ := P₂ ∘ g₁) (f₂ := P₁ f₂) (g₂ := P₂ g₂)
    (fun u=>P₁.hasFDerivAt.comp_hasDerivAt u (hf u))
    (fun u=>P₂.hasFDerivAt.comp_hasDerivAt u (hg u))
    (P₁.hasFDerivAt.comp_hasDerivAt t hf₁)
    (P₂.hasFDerivAt.comp_hasDerivAt t hg₁)
  exact h

/-- A two-region normalized correction with explicit lower bounds on both
partition factors. Small covariance alone does not remove these denominators. -/
theorem normalized_pair_correction_bound (f g : X →ᵇ ℝ) {a b C : ℝ}
    (ha : 0<a) (hb : 0<b) (hf : a≤expectationCLM μ f) (hg : b≤expectationCLM μ g)
    (hcov : |covariance f g μ|≤C) :
    |expectationCLM μ (f*g)/(expectationCLM μ f*expectationCLM μ g)-1|≤C/(a*b):=by
  have hf0 : 0<expectationCLM μ f:=ha.trans_le hf
  have hg0 : 0<expectationCLM μ g:=hb.trans_le hg
  rw [normalized_pair_correction μ f g (ne_of_gt hf0) (ne_of_gt hg0),abs_div,
    abs_of_pos (mul_pos hf0 hg0)]
  calc
    _≤C/(expectationCLM μ f*expectationCLM μ g):=
      div_le_div_of_nonneg_right hcov (mul_pos hf0 hg0).le
    _≤C/(a*b):=div_le_div_of_nonneg_left ((abs_nonneg _).trans hcov)
      (mul_pos ha hb) (mul_le_mul hf hg hb.le hf0.le)

end Response
end Mettapedia.ProbabilityTheory.GaussianLocalizedCovariance
