/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.LogConcave
import Mettapedia.Analysis.CurvatureDuality
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Curvature-direction Brascamp–Lieb bounds on compact charts

If the Hessian of H is positive semidefinite and
`(D F(x)[w])^2 <= G(x) * D2 H(x)[w,w]`, the actual normalized
`exp(-H)` law satisfies `Var(F) <= E(G)`. The proof applies pointwise
Prékopa to `H(x) - t F(x) + t^2 G(x)/2`. A positive counting-metric
regularization is used internally and then removed by continuity of compact
normalized moments. Neither the final hypothesis nor its constant contains
a positive counting-metric gap.

A variable curvature map M and the factorization `D F[w] = inner(g,M w)`
give `Var(F) <= (C/k) E(F)` from `norm(g)^2 <= C F` and
`D2 H[w,w] >= k norm(M w)^2`. The positive-source theorem retains the
explicit half-coefficient after the source Hessian debit. The second-moment
theorems count the chosen curvature coordinates and retain the actual
curvature mean; they do not assume centering.

The box and product-ball theorems use C² potentials. Their local extension
requires smoothness around the enclosing box. In Euclidean block coordinates,
the final normalized domain has radius r and the directional hypotheses are
required up to radius 2r. Gauge null directions may remain in the kinetic
form. No convexity of an actual generated Wilson action is inferred here.

The variance inequality and dimensional marginalization strategy are related
to Carlen, Cordero-Erausquin and Lieb, *Asymmetric covariance estimates of
Brascamp–Lieb type and related inequalities for log-concave measures* (2013),
(1.3) and Appendix. The compact semidefinite statements below are proved
independently from the existing finite-box Prékopa theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ContDiff InnerProductSpace
namespace Mettapedia.ProbabilityTheory.CurvatureBrascampLieb
open LogConcave ContinuousLinearMap
variable {ι : Type*} [Fintype ι]

private def schurPotential {E : Type*} (H F G : E→ℝ) (p : ℝ×E) : ℝ:=
  H p.2+((-1)*p.1)*F p.2+((1/2:ℝ)*p.1*p.1)*G p.2

section Jets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma schurPotential_contDiff (H F G : E→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 2 (schurPotential H F G):=by
  unfold schurPotential
  fun_prop

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma schurPotential_zero (H F G : E→ℝ) (x : E) : schurPotential H F G (0,x)=H x:=by
  simp [schurPotential]

private lemma schurPotential_fderiv (H F G : E→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : E) :
    fderiv ℝ (schurPotential H F G) (0,x) (1,0)= -F x :=by
  have hH1 : ContDiff ℝ 1 H:=hH.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 F:=hF.of_le (by norm_num)
  have hG1 : ContDiff ℝ 1 G:=hG.of_le (by norm_num)
  change fderiv ℝ (fun p : ℝ×E=>
    H ((ContinuousLinearMap.snd ℝ ℝ E) p)+((-1)*((ContinuousLinearMap.fst ℝ ℝ E) p))*F ((ContinuousLinearMap.snd ℝ ℝ E) p)+
      ((1/2:ℝ)*((ContinuousLinearMap.fst ℝ ℝ E) p)*((ContinuousLinearMap.fst ℝ ℝ E) p))*G ((ContinuousLinearMap.snd ℝ ℝ E) p))
      (0,x) (1,0)=_
  simp (disch := fun_prop) only [fderiv_add_apply,fderiv_mul_apply,fderiv_fun_const,
    ContinuousLinearMap.fderiv,Pi.zero_apply,zero_apply,mul_zero,add_zero,
    fderiv_comp_linear_apply H (hH.of_le (by norm_num))]
  simp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',zero_mul,mul_zero,
    zero_add,add_zero,map_zero,mul_one,mul_neg_one]

private lemma schurPotential_hessian (H F G : E→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (x w : E) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (schurPotential H F G)) (0,x) (t,w) (t,w)=
      fderiv ℝ (fderiv ℝ H) x w w-2*t*fderiv ℝ F x w+t^2*G x :=by
  change fderiv ℝ (fderiv ℝ (fun p : ℝ×E=>
    H ((ContinuousLinearMap.snd ℝ ℝ E) p)+((-1)*((ContinuousLinearMap.fst ℝ ℝ E) p))*F ((ContinuousLinearMap.snd ℝ ℝ E) p)+
      ((1/2:ℝ)*((ContinuousLinearMap.fst ℝ ℝ E) p)*((ContinuousLinearMap.fst ℝ ℝ E) p))*G ((ContinuousLinearMap.snd ℝ ℝ E) p)))
      (0,x) (t,w) (t,w)=_
  simp (disch := fun_prop) only [hessian_add,hessian_mul,hessian_linear,fderiv_mul_apply,
    fderiv_fun_const,ContinuousLinearMap.fderiv,Pi.zero_apply,zero_apply,
    fderiv_zero,zero_mul,mul_zero,zero_add,add_zero,hessian_comp_linear_apply H hH,
    fderiv_comp_linear_apply F (hF.of_le (by norm_num))]
  simp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',zero_mul,mul_zero,zero_add,add_zero]
  ring

private lemma schurForm_nonneg {a b d t : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hd : d^2≤a*b) : 0≤a-2*t*d+t^2*b :=by
  rcases eq_or_lt_of_le ha with he | hp
  · have ha0 : a=0:=he.symm
    have hd0 : d=0:=by rw [ha0,zero_mul] at hd;nlinarith [sq_nonneg d]
    simp only [ha0,hd0,mul_zero,sub_self,zero_add]
    positivity
  · have hsq:=sq_nonneg (a-t*d)
    have hprod:=mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hd)
    exact nonneg_of_mul_nonneg_right (show 0≤a*(a-2*t*d+t^2*b) by nlinarith) hp

private lemma schurPotential_hessian_nonneg (H F G : E→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : E)
    (hG0 : 0≤G x) (hcurv : ∀w,0≤fderiv ℝ (fderiv ℝ H) x w w)
    (hdual : ∀w,(fderiv ℝ F x w)^2≤G x*fderiv ℝ (fderiv ℝ H) x w w)
    (v : ℝ×E) :
    0≤fderiv ℝ (fderiv ℝ (schurPotential H F G)) (0,x) v v :=by
  rw [show v=(v.1,v.2) from rfl,schurPotential_hessian H F G hH hF hG]
  exact schurForm_nonneg (hcurv v.2) hG0 (by simpa only [mul_comm] using hdual v.2)

end Jets

private theorem box_variance_schur_strict (a b : ι→ℝ) (hab : ∀i,a i<b i)
    (H F G : (ι→ℝ)→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hinner : ∀x∈Icc a b,∀w,c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hG0 : ∀x∈Icc a b,0≤G x)
    (hdual : ∀x∈Icc a b,∀w,(fderiv ℝ F x w)^2≤G x*fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (Icc a b)).tilted (fun x=>-H x))≤
      ∫x,G x ∂((volume.restrict (Icc a b)).tilted (fun x=>-H x)) :=by
  let W:=schurPotential H F G
  have hW:=schurPotential_contDiff H F G hH hF hG
  have hfull (x : ι→ℝ) (hx : x∈Icc a b) (v : ℝ×(ι→ℝ)) :
      0≤fderiv ℝ (fderiv ℝ W) (0,x) v v:=by
    exact schurPotential_hessian_nonneg H F G hH hF hG x (hG0 x hx)
      (fun w=>(mul_nonneg hc.le (sum_nonneg (fun i _=>sq_nonneg (w i)))).trans (hinner x hx w))
      (hdual x hx) v
  have hi (x : ι→ℝ) (hx : x∈Icc a b) (w : ι→ℝ) :
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ W) (0,x) (0,w) (0,w):=by
    rw [schurPotential_hessian H F G hH hF hG]
    simpa using hinner x hx w
  have hh:=variance_score_box_le a b hab W hW (0:ℝ) hc hfull hi 1
  have hf : (fun x=>fderiv ℝ W (0,x) (1,0))= -F:=funext (schurPotential_fderiv H F G hH hF hG)
  have hz : (fun x=>-W (0,x))=(fun x=>-H x):=by funext x;exact congrArg Neg.neg (schurPotential_zero H F G x)
  have hg : (fun x=>fderiv ℝ (fderiv ℝ W) (0,x) (1,0) (1,0))=G:=by
    funext x
    rw [schurPotential_hessian H F G hH hF hG]
    simp
  simpa only [hf,hz,hg,_root_.ProbabilityTheory.variance_neg] using hh

private def squareMass (x : ι→ℝ) : ℝ:=∑i,(x i)^2

private lemma squareMass_hessian (x w : ι→ℝ) :
    fderiv ℝ (fderiv ℝ (squareMass (ι:=ι))) x w w=2*(∑i,(w i)^2) :=by
  change fderiv ℝ (fderiv ℝ (fun x : ι→ℝ=>∑i,(x i)^2)) x w w=_
  rw [hessian_finset_sum univ (fun i (x : ι→ℝ)=>(x i)^2) (by intro i;fun_prop)]
  change (∑i,fderiv ℝ (fderiv ℝ (fun x : ι→ℝ=>(ContinuousLinearMap.proj (R:=ℝ) i x)^2)) x w w)=_
  simp_rw [hessian_square_linear]
  simp only [proj_apply,←pow_two,mul_assoc,←Finset.mul_sum]

private lemma compact_remove_regularizer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    (H F G Q : E→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (hQ : ContDiff ℝ 2 Q)
    {K : Set E} (hK : IsCompact K) (hZ : ∀t : ℝ,0<∫x in K,Real.exp (-(H x+t*Q x)))
    (hbound : ∀t : ℝ,0<t→
      _root_.ProbabilityTheory.variance F ((volume.restrict K).tilted (fun x=>-(H x+t*Q x)))≤
        ∫x,G x ∂((volume.restrict K).tilted (fun x=>-(H x+t*Q x)))) :
    _root_.ProbabilityTheory.variance F ((volume.restrict K).tilted (fun x=>-H x))≤
      ∫x,G x ∂((volume.restrict K).tilted (fun x=>-H x)) :=by
  let J : ℝ×E→ℝ:=fun p=>H p.2+p.1*Q p.2
  have hJ : ContDiff ℝ 2 J:=(hH.comp contDiff_snd).add (contDiff_fst.mul (hQ.comp contDiff_snd))
  have hv:=contDiff_two_variance_tilted_compact J F hJ hF hK hZ
  have hg:=contDiff_two_integral_tilted_compact J (fun p=>G p.2) hJ (hG.comp contDiff_snd) hK hZ
  have hh:=le_of_tendsto_of_tendsto
    ((hv.continuous.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[>] (0:ℝ)) _)
    ((hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    (show ∀ᶠt in 𝓝[>] (0:ℝ),_ by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbound t ht)
  simpa only [J,zero_mul,add_zero] using hh

theorem box_variance_schur (a b : ι→ℝ) (hab : ∀i,a i<b i)
    (H F G : (ι→ℝ)→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x∈Icc a b,∀w,0≤fderiv ℝ (fderiv ℝ H) x w w)
    (hG0 : ∀x∈Icc a b,0≤G x)
    (hdual : ∀x∈Icc a b,∀w,(fderiv ℝ F x w)^2≤G x*fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (Icc a b)).tilted (fun x=>-H x))≤
      ∫x,G x ∂((volume.restrict (Icc a b)).tilted (fun x=>-H x)) :=by
  have hQ : ContDiff ℝ 2 (squareMass (ι:=ι)):=by unfold squareMass;fun_prop
  apply compact_remove_regularizer H F G squareMass hH hF hG hQ isCompact_Icc
    (fun t=>fintype_box_partition_pos a b hab _ ((hH.add (contDiff_const.mul hQ)).continuous))
  intro t ht
  let J : (ι→ℝ)→ℝ:=fun x=>H x+t*squareMass x
  have hJ : ContDiff ℝ 2 J:=hH.add (contDiff_const.mul hQ)
  have hj (x w : ι→ℝ) :
      fderiv ℝ (fderiv ℝ J) x w w=
        fderiv ℝ (fderiv ℝ H) x w w+2*t*(∑i,(w i)^2):=by
    rw [hessian_add H _ hH (contDiff_const.mul hQ),hessian_const_mul t squareMass hQ,squareMass_hessian]
    ring
  apply box_variance_schur_strict a b hab J F G hJ hF hG ht
  · intro x hx w
    rw [hj]
    have hm : 0≤∑i,(w i)^2:=sum_nonneg (fun i _=>sq_nonneg (w i))
    nlinarith only [hcurv x hx w,mul_nonneg ht.le hm]
  · exact hG0
  · intro x hx w
    apply (hdual x hx w).trans
    rw [hj]
    have hm : 0≤∑i,(w i)^2:=sum_nonneg (fun i _=>sq_nonneg (w i))
    have hh:=mul_nonneg (hG0 x hx) (mul_nonneg ht.le hm)
    nlinarith only [hh]


section CurvatureDirections
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Curvature-space Cauchy--Schwarz; neither an inverse nor an ambient gap is needed. -/
lemma curvature_directional_bound (H F : E→ℝ) (M : E→E→L[ℝ] V) (g : E→V)
    {a C : ℝ} (ha : 0<a) (x : E)
    (hgrad : ∀w,fderiv ℝ F x w=⟪g x,M x w⟫_ℝ)
    (hsize : ‖g x‖^2≤C*F x)
    (hkin : ∀w,a*‖M x w‖^2≤fderiv ℝ (fderiv ℝ H) x w w) (w : E) :
    (fderiv ℝ F x w)^2≤((C/a)*F x)*fderiv ℝ (fderiv ℝ H) x w w :=by
  have hCF : 0≤C*F x:=(sq_nonneg _).trans hsize
  have hcs : (fderiv ℝ F x w)^2≤‖g x‖^2*‖M x w‖^2:=by
    rw [hgrad]
    simpa only [pow_two,real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le (g x) (M x w)
  have hc:=hcs.trans (mul_le_mul_of_nonneg_right hsize (sq_nonneg _))
  have hk:=mul_le_mul_of_nonneg_left (hkin w) (div_nonneg hCF ha.le)
  have he : ((C*F x)/a)*(a*‖M x w‖^2)=C*F x*‖M x w‖^2:=by field_simp
  rw [he] at hk
  exact hc.trans (by convert hk using 1;ring)

/-- Exact first response of a squared-curvature energy. -/
lemma fderiv_half_norm_sq (c : E→V) (hc : ContDiff ℝ 2 c) (x w : E) :
    fderiv ℝ (fun x=>(1/2:ℝ)*‖c x‖^2) x w=⟪c x,fderiv ℝ c x w⟫_ℝ:=by
  have hh:=((hc.differentiable (by norm_num) x).hasFDerivAt.norm_sq).const_mul (1/2:ℝ)
  have hd:=congrArg (fun L : E→L[ℝ] ℝ=>L w) hh.fderiv
  simpa [smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,smul_eq_mul] using hd

/-- The curvature acceleration is part of the genuine Hessian. -/
lemma hessian_half_norm_sq (c : E→V) (hc : ContDiff ℝ 2 c) (x w : E) :
    fderiv ℝ (fderiv ℝ (fun x=>(1/2:ℝ)*‖c x‖^2)) x w w=
      ‖fderiv ℝ c x w‖^2+⟪c x,fderiv ℝ (fderiv ℝ c) x w w⟫_ℝ:=by
  have hf : ContDiff ℝ 2 (fun x=>(1/2:ℝ)*‖c x‖^2):=contDiff_const.mul (hc.norm_sq ℝ)
  have hDc : ContDiff ℝ 1 (fderiv ℝ c):=hc.fderiv_right (by norm_num)
  have hDcw : DifferentiableAt ℝ (fun y=>fderiv ℝ c y w) x:=by fun_prop
  have he : (fun y=>fderiv ℝ (fun x=>(1/2:ℝ)*‖c x‖^2) y w)=
      (fun y=>⟪c y,fderiv ℝ c y w⟫_ℝ):=funext (fun y=>fderiv_half_norm_sq c hc y w)
  rw [←fderiv_directional _ hf x w w,he,
    fderiv_inner_apply ℝ (hc.differentiable (by norm_num) x) hDcw,
    fderiv_clm_apply (hDc.differentiable (by norm_num) x) (differentiableAt_const w)]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply,real_inner_self_eq_norm_sq]
  exact add_comm _ _

end CurvatureDirections

/-- A variable curvature map controls the variance with no counting-norm gap. -/
theorem box_variance_curvature {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : ι→ℝ) (hab : ∀i,a i<b i)
    (H F : (ι→ℝ)→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (M : (ι→ℝ)→(ι→ℝ)→L[ℝ] V) (g : (ι→ℝ)→V) {k C : ℝ}
    (hk : 0<k) (hC : 0≤C) (hF0 : ∀x∈Icc a b,0≤F x)
    (hgrad : ∀x∈Icc a b,∀w,fderiv ℝ F x w=⟪g x,M x w⟫_ℝ)
    (hsize : ∀x∈Icc a b,‖g x‖^2≤C*F x)
    (hkin : ∀x∈Icc a b,∀w,k*‖M x w‖^2≤fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (Icc a b)).tilted (fun x=>-H x))≤
      (C/k)*∫x,F x ∂((volume.restrict (Icc a b)).tilted (fun x=>-H x)) :=by
  have hh:=box_variance_schur a b hab H F (fun x=>(C/k)*F x) hH hF
    (contDiff_const.mul hF)
    (fun x hx w=>(mul_nonneg hk.le (sq_nonneg _)).trans (hkin x hx w))
    (fun x hx=>mul_nonneg (div_nonneg hC hk.le) (hF0 x hx))
    (fun x hx=>curvature_directional_bound H F M g hk x (hgrad x hx) (hsize x hx) (hkin x hx))
  simpa only [integral_const_mul] using hh

section ProductBalls
variable {κ : Type*} [Fintype κ]

private theorem productBalls_variance_schur_strict {r : ℝ} (hr : 0<r)
    (H F G : (ι×κ→ℝ)→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hinner : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hG0 : ∀x∈Icc (fun _=>-r) (fun _=>r),0≤G x)
    (hdual : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,(fderiv ℝ F x w)^2≤G x*fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (productBalls r)).tilted (fun x=>-H x))≤
      ∫x,G x ∂((volume.restrict (productBalls r)).tilted (fun x=>-H x)) :=by
  let W:=schurPotential H F G
  have hW:=schurPotential_contDiff H F G hH hF hG
  have hfull (x : ι×κ→ℝ) (hx : x∈Icc (fun _=>-r) (fun _=>r)) (v : ℝ×(ι×κ→ℝ)) :
      0≤fderiv ℝ (fderiv ℝ W) (0,x) v v:=by
    exact schurPotential_hessian_nonneg H F G hH hF hG x (hG0 x hx)
      (fun w=>(mul_nonneg hc.le (sum_nonneg (fun i _=>sq_nonneg (w i)))).trans (hinner x hx w))
      (hdual x hx) v
  have hi (x : ι×κ→ℝ) (hx : x∈Icc (fun _=>-r) (fun _=>r)) (w : ι×κ→ℝ) :
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ W) (0,x) (0,w) (0,w):=by
    rw [schurPotential_hessian H F G hH hF hG]
    simpa using hinner x hx w
  have hh:=variance_score_productBalls_le hr W hW (0:ℝ) hc hfull hi 1
  have hf : (fun x=>fderiv ℝ W (0,x) (1,0))= -F:=funext (schurPotential_fderiv H F G hH hF hG)
  have hz : (fun x=>-W (0,x))=(fun x=>-H x):=by
    funext x;exact congrArg Neg.neg (schurPotential_zero H F G x)
  have hg : (fun x=>fderiv ℝ (fderiv ℝ W) (0,x) (1,0) (1,0))=G:=by
    funext x
    rw [schurPotential_hessian H F G hH hF hG]
    simp
  simpa only [hf,hz,hg,_root_.ProbabilityTheory.variance_neg] using hh

/-- Semidefinite curvature on the enclosing box; normalization stays on the original balls. -/
theorem productBalls_variance_schur {r : ℝ} (hr : 0<r)
    (H F G : (ι×κ→ℝ)→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,0≤fderiv ℝ (fderiv ℝ H) x w w)
    (hG0 : ∀x∈Icc (fun _=>-r) (fun _=>r),0≤G x)
    (hdual : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,(fderiv ℝ F x w)^2≤G x*fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (productBalls r)).tilted (fun x=>-H x))≤
      ∫x,G x ∂((volume.restrict (productBalls r)).tilted (fun x=>-H x)) :=by
  have hQ : ContDiff ℝ 2 (squareMass (ι:=ι×κ)):=by unfold squareMass;fun_prop
  apply compact_remove_regularizer H F G squareMass hH hF hG hQ (productBalls_isCompact hr.le)
    (fun t=>productBalls_partition_pos hr _ ((hH.add (contDiff_const.mul hQ)).continuous))
  intro t ht
  let J : (ι×κ→ℝ)→ℝ:=fun x=>H x+t*squareMass x
  have hJ : ContDiff ℝ 2 J:=hH.add (contDiff_const.mul hQ)
  have hj (x w : ι×κ→ℝ) :
      fderiv ℝ (fderiv ℝ J) x w w=
        fderiv ℝ (fderiv ℝ H) x w w+2*t*(∑i,(w i)^2):=by
    rw [hessian_add H _ hH (contDiff_const.mul hQ),hessian_const_mul t squareMass hQ,squareMass_hessian]
    ring
  apply productBalls_variance_schur_strict hr J F G hJ hF hG ht
  · intro x hx w
    rw [hj]
    have hm : 0≤∑i,(w i)^2:=sum_nonneg (fun i _=>sq_nonneg (w i))
    nlinarith only [hcurv x hx w,mul_nonneg ht.le hm]
  · exact hG0
  · intro x hx w
    apply (hdual x hx w).trans
    rw [hj]
    have hm : 0≤∑i,(w i)^2:=sum_nonneg (fun i _=>sq_nonneg (w i))
    have hh:=mul_nonneg (hG0 x hx) (mul_nonneg ht.le hm)
    nlinarith only [hh]

theorem productBalls_variance_curvature {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (hr : 0<r)
    (H F : (ι×κ→ℝ)→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (M : (ι×κ→ℝ)→(ι×κ→ℝ)→L[ℝ] V) (g : (ι×κ→ℝ)→V) {k C : ℝ}
    (hk : 0<k) (hC : 0≤C) (hF0 : ∀x∈Icc (fun _=>-r) (fun _=>r),0≤F x)
    (hgrad : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,fderiv ℝ F x w=⟪g x,M x w⟫_ℝ)
    (hsize : ∀x∈Icc (fun _=>-r) (fun _=>r),‖g x‖^2≤C*F x)
    (hkin : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,k*‖M x w‖^2≤fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (productBalls r)).tilted (fun x=>-H x))≤
      (C/k)*∫x,F x ∂((volume.restrict (productBalls r)).tilted (fun x=>-H x)) :=by
  have hh:=productBalls_variance_schur hr H F (fun x=>(C/k)*F x) hH hF
    (contDiff_const.mul hF)
    (fun x hx w=>(mul_nonneg hk.le (sq_nonneg _)).trans (hkin x hx w))
    (fun x hx=>mul_nonneg (div_nonneg hC hk.le) (hF0 x hx))
    (fun x hx=>curvature_directional_bound H F M g hk x (hgrad x hx) (hsize x hx) (hkin x hx))
  simpa only [integral_const_mul] using hh

/-- Positive source tilts retain kinetic curvature up to half the original coefficient. -/
theorem productBalls_variance_curvature_tilt {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (hr : 0<r)
    (H F : (ι×κ→ℝ)→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (M : (ι×κ→ℝ)→(ι×κ→ℝ)→L[ℝ] V) (g : (ι×κ→ℝ)→V)
    {β ε q C C_F τ t : ℝ} (hβ : 0<β) (hε : ε<1) (hq : 0<q)
    (hC : 0≤C) (hCF : 0≤C_F) (hτ : 0≤τ) (ht : 0≤t) (htop : t≤τ*β)
    (hsmall : 2*τ*C_F≤(1-ε)*q)
    (hF0 : ∀x∈Icc (fun _=>-r) (fun _=>r),0≤F x)
    (hgrad : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,fderiv ℝ F x w=⟪g x,M x w⟫_ℝ)
    (hsize : ∀x∈Icc (fun _=>-r) (fun _=>r),‖g x‖^2≤C*F x)
    (hkin : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,
      β*(1-ε)*q*‖M x w‖^2≤fderiv ℝ (fderiv ℝ H) x w w)
    (hsource : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,
      fderiv ℝ (fderiv ℝ F) x w w≤C_F*‖M x w‖^2) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (productBalls r)).tilted
      (fun x=>-(H x-t*F x)))≤
      (2*C/(β*(1-ε)*q))*∫x,F x ∂((volume.restrict (productBalls r)).tilted
        (fun x=>-(H x-t*F x))) :=by
  let J : (ι×κ→ℝ)→ℝ:=fun x=>H x-t*F x
  have hJ : ContDiff ℝ 2 J:=hH.sub (contDiff_const.mul hF)
  have hk : 0<β*(1-ε)*q/2:=by positivity
  have hkj (x : ι×κ→ℝ) (hx : x∈Icc (fun _=>-r) (fun _=>r)) (w : ι×κ→ℝ) :
      (β*(1-ε)*q/2)*‖M x w‖^2≤fderiv ℝ (fderiv ℝ J) x w w:=by
    have hh:=Mettapedia.Analysis.CurvatureDuality.tilted_form_lower hβ.le ht hτ hCF
      (sq_nonneg ‖M x w‖) htop hsmall (hkin x hx w) (hsource x hx w)
    convert hh using 1
    rw [show J=fun x=>H x+(-t)*F x by funext x;dsimp [J];ring,
      hessian_add H _ hH (contDiff_const.mul hF),hessian_const_mul (-t) F hF]
    ring
  have hh:=productBalls_variance_curvature hr J F hJ hF M g hk hC hF0 hgrad hsize hkj
  convert hh using 1
  congr 1
  field_simp

/-- Local smoothness suffices without changing the actual normalized chart. -/
theorem productBalls_variance_schur_of_local [DecidableEq ι] [DecidableEq κ]
    {r R : ℝ} (hr : 0<r) (hrR : r<R)
    (H F G : (ι×κ→ℝ)→ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,0≤fderiv ℝ (fderiv ℝ H) x w w)
    (hG0 : ∀x∈Icc (fun _=>-r) (fun _=>r),0≤G x)
    (hdual : ∀x∈Icc (fun _=>-r) (fun _=>r),∀w,(fderiv ℝ F x w)^2≤G x*fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (productBalls r)).tilted (fun x=>-H x))≤
      ∫x,G x ∂((volume.restrict (productBalls r)).tilted (fun x=>-H x)) :=by
  obtain ⟨J,hJ,hJeq⟩:=exists_contDiff_extension_ball H
    (r:=(r+R)/2) (R:=R) (by linarith) (by linarith) hH
  have heq (x : ι×κ→ℝ) (hx : x∈Icc (fun _=>-r) (fun _=>r)) : J=ᶠ[𝓝 x] H:=
    hJeq x ((norm_le_of_mem_symmetric_box hr.le hx).trans_lt (by linarith))
  have hμ : (volume.restrict (productBalls r)).tilted (fun x=>-J x)=
      (volume.restrict (productBalls r)).tilted (fun x=>-H x):=by
    apply tilted_congr
    filter_upwards [ae_restrict_mem (productBalls_isCompact hr.le).measurableSet] with x hx
    exact congrArg Neg.neg (heq x (productBalls_subset_box hr.le hx)).self_of_nhds
  have hh:=productBalls_variance_schur hr J F G hJ hF hG
    (fun x hx w=>by rw [(heq x hx).fderiv.fderiv_eq];exact hcurv x hx w) hG0
    (fun x hx w=>by rw [(heq x hx).fderiv.fderiv_eq];exact hdual x hx w)
  rwa [hμ] at hh

end ProductBalls

/-- Product Euclidean charts carry the same directional bound; the potential is only locally C². -/
theorem euclideanBlock_variance_schur [DecidableEq ι] {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H F G : (ι→EuclideanSpace ℝ (Fin 3))→ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x,‖x‖≤2*r→∀w,0≤fderiv ℝ (fderiv ℝ H) x w w)
    (hG0 : ∀x,‖x‖≤2*r→0≤G x)
    (hdual : ∀x,‖x‖≤2*r→∀w,(fderiv ℝ F x w)^2≤G x*fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x))≤
      ∫x,G x ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)) :=by
  let A:=blockCoordinates (ι:=ι) (κ:=Fin 3)
  have hnorm (x : ι×Fin 3→ℝ) (hx : x∈Icc (fun _=>-r) (fun _=>r)) : ‖A x‖≤2*r:=
    (blockCoordinates_norm_le x).trans (mul_le_mul_of_nonneg_left
      (norm_le_of_mem_symmetric_box hr.le hx) (by norm_num))
  have hH_on : ContDiffOn ℝ 2 H (Metric.ball 0 R):=by
    intro y hy
    exact (hH y (by simpa only [Metric.mem_ball,dist_zero_right] using hy)).contDiffWithinAt
  have hloc (x : ι×Fin 3→ℝ) (hx : ‖x‖<R/2) : ContDiffAt ℝ 2 (fun y=>H (A y)) x:=
    (hH (A x) ((blockCoordinates_norm_le x).trans_lt (by linarith))).comp x A.contDiff.contDiffAt
  have hh:=productBalls_variance_schur_of_local hr (show r<R/2 by linarith)
    (fun x=>H (A x)) (fun x=>F (A x)) (fun x=>G (A x)) hloc
    (hF.comp A.contDiff) (hG.comp A.contDiff)
    (by
      intro x hx w
      change 0≤fderiv ℝ (fderiv ℝ (fun x=>H (A.toContinuousLinearMap x))) x w w
      rw [hessian_comp_linear_apply_on_open H A.toContinuousLinearMap Metric.isOpen_ball hH_on x w w
        (by simpa only [Metric.mem_ball,dist_zero_right,ContinuousLinearEquiv.coe_coe] using (hnorm x hx).trans_lt hrR)]
      exact hcurv (A x) (hnorm x hx) (A w))
    (fun x hx=>hG0 (A x) (hnorm x hx))
    (by
      intro x hx w
      change (fderiv ℝ (fun x=>F (A.toContinuousLinearMap x)) x w)^2≤
        G (A x)*fderiv ℝ (fderiv ℝ (fun x=>H (A.toContinuousLinearMap x))) x w w
      rw [fderiv_comp_linear_apply F (hF.of_le (by norm_num)) A.toContinuousLinearMap,
        hessian_comp_linear_apply_on_open H A.toContinuousLinearMap Metric.isOpen_ball hH_on x w w
        (by simpa only [Metric.mem_ball,dist_zero_right,ContinuousLinearEquiv.coe_coe] using (hnorm x hx).trans_lt hrR)]
      exact hdual (A x) (hnorm x hx) (A w))
  rw [variance_blockCoordinates_tilted H F hF.continuous.measurable hr.le,
    integral_blockCoordinates_tilted H G hr.le] at hh
  exact hh


theorem euclideanBlock_variance_curvature [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H F : (ι→EuclideanSpace ℝ (Fin 3))→ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F)
    (M : (ι→EuclideanSpace ℝ (Fin 3))→(ι→EuclideanSpace ℝ (Fin 3))→L[ℝ] V)
    (g : (ι→EuclideanSpace ℝ (Fin 3))→V) {k C : ℝ}
    (hk : 0<k) (hC : 0≤C) (hF0 : ∀x,‖x‖≤2*r→0≤F x)
    (hgrad : ∀x,‖x‖≤2*r→∀w,fderiv ℝ F x w=⟪g x,M x w⟫_ℝ)
    (hsize : ∀x,‖x‖≤2*r→‖g x‖^2≤C*F x)
    (hkin : ∀x,‖x‖≤2*r→∀w,k*‖M x w‖^2≤fderiv ℝ (fderiv ℝ H) x w w) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x))≤
      (C/k)*∫x,F x ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)) :=by
  have hh:=euclideanBlock_variance_schur hr hrR H F (fun x=>(C/k)*F x) hH hF
    (contDiff_const.mul hF)
    (fun x hx w=>(mul_nonneg hk.le (sq_nonneg _)).trans (hkin x hx w))
    (fun x hx=>mul_nonneg (div_nonneg hC hk.le) (hF0 x hx))
    (fun x hx=>curvature_directional_bound H F M g hk x (hgrad x hx) (hsize x hx) (hkin x hx))
  simpa only [integral_const_mul] using hh


private lemma euclideanBlock_probability_of_local [DecidableEq ι]
    {r R : ℝ} (hr : 0<r) (hrR : r<R)
    (H : (ι→EuclideanSpace ℝ (Fin 3))→ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) :
    IsProbabilityMeasure ((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)):=by
  have hHc : ContinuousOn H (Metric.closedBall 0 r):=by
    intro x hx
    exact (hH x ((show ‖x‖≤r by simpa using hx).trans_lt hrR)).continuousAt.continuousWithinAt
  have : NeZero (volume.restrict (Metric.closedBall (0 : ι→EuclideanSpace ℝ (Fin 3)) r)):=⟨by
    intro hz
    have hh:=congrArg (fun μ : Measure (ι→EuclideanSpace ℝ (Fin 3))=>μ univ) hz
    simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at hh
    exact (Metric.measure_closedBall_pos volume 0 hr).ne' hh⟩
  exact isProbabilityMeasure_tilted (hHc.neg.rexp.integrableOn_compact (isCompact_closedBall _ _))

private lemma compact_tilted_integrable {E V : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup V] (μ : Measure E) (H : E→ℝ) (C : E→V)
    (hC : Continuous C) {K : Set E} (hK : IsCompact K)
    [IsFiniteMeasure ((μ.restrict K).tilted H)] :
    Integrable C ((μ.restrict K).tilted H):=by
  obtain ⟨b,hb⟩:=hK.exists_bound_of_continuousOn hC.continuousOn
  apply (MemLp.of_bound hC.aestronglyMeasurable b ?_ :
    MemLp C 1 ((μ.restrict K).tilted H)).integrable le_rfl
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem hK.measurableSet)] with x hx
  exact hb x hx

/-- Selected curvature rank controls the second moment; its genuine mean remains. -/
theorem euclideanBlock_curvature_secondMoment [DecidableEq ι]
    {κ : Type*} [Fintype κ] {r R k : ℝ} (hr : 0<r) (hrR : 2*r<R) (hk : 0<k)
    (H : (ι→EuclideanSpace ℝ (Fin 3))→ℝ)
    (C : (ι→EuclideanSpace ℝ (Fin 3))→EuclideanSpace ℝ κ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hC : ContDiff ℝ 2 C)
    (hkin : ∀x,‖x‖≤2*r→∀w,k*‖fderiv ℝ C x w‖^2≤fderiv ℝ (fderiv ℝ H) x w w) :
    k*(∫x,‖C x‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)))≤
      (Fintype.card κ:ℝ)+k*‖∫x,C x ∂((volume.restrict (Metric.closedBall 0 r)).tilted
        (fun x=>-H x))‖^2 :=by
  let μ:=(volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)
  have hrr : r<R:=by linarith
  have : IsProbabilityMeasure μ:=euclideanBlock_probability_of_local hr hrr H hH
  have hi : Integrable C μ:=compact_tilted_integrable volume (fun x=>-H x) C hC.continuous
    (isCompact_closedBall _ _)
  have hL2 (i : κ) : MemLp (fun x=>C x i) 2 μ:=
    memLp_tilted_compact volume (fun x=>-H x) (fun x=>C x i)
      ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : κ=>ℝ) i).continuous.comp hC.continuous) (isCompact_closedBall _ _) 2
  suffices hh : k*(∫x,‖C x‖^2 ∂μ)≤(Fintype.card κ:ℝ)*1+k*‖∫x,C x ∂μ‖^2 by
    simpa only [mul_one] using hh
  apply Mettapedia.ProbabilityTheory.ConditionalMoments.scaled_integral_norm_sq_le_of_coordinate_variance
    C hi hL2 k 1 (fun i=>?_)
  have hci : ContDiff ℝ 2 (fun x=>C x i):=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _ : κ=>ℝ) i).contDiff.comp hC
  have hd (x : ι→EuclideanSpace ℝ (Fin 3)) (w : ι→EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun x=>C x i) x w=fderiv ℝ C x w i:=by
    exact congrArg (fun L : (ι→EuclideanSpace ℝ (Fin 3))→L[ℝ] ℝ=>L w)
      (((PiLp.proj (𝕜:=ℝ) 2 (fun _ : κ=>ℝ) i).hasFDerivAt.comp x
        (hC.differentiable (by norm_num) x).hasFDerivAt).fderiv)
  have hh:=euclideanBlock_variance_schur hr hrR H (fun x=>C x i) (fun _=>1/k) hH hci contDiff_const
    (fun x hx w=>(mul_nonneg hk.le (sq_nonneg _)).trans (hkin x hx w))
    (fun _ _=>by positivity)
    (by
      intro x hx w
      rw [hd]
      have hb : (fderiv ℝ C x w i)^2≤‖fderiv ℝ C x w‖^2:=by
        simpa only [Real.norm_eq_abs,sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le (p:=2) (fderiv ℝ C x w) i)
      apply hb.trans
      calc
        _≤fderiv ℝ (fderiv ℝ H) x w w/k:=
          (le_div_iff₀ hk).2 (by simpa only [mul_comm] using hkin x hx w)
        _=(1/k)*fderiv ℝ (fderiv ℝ H) x w w:=by ring)
  change _root_.ProbabilityTheory.variance (fun x=>C x i) μ≤∫_x,1/k ∂μ at hh
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  simpa only [one_div,mul_inv_cancel₀ hk.ne'] using mul_le_mul_of_nonneg_left hh hk.le

/-- A finite-dimensional curvature target may use any orthonormal coordinates. -/
theorem euclideanBlock_curvature_secondMoment_basis [DecidableEq ι]
    {κ V : Type*} [Fintype κ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (b : OrthonormalBasis κ ℝ V) {r R k : ℝ} (hr : 0<r) (hrR : 2*r<R) (hk : 0<k)
    (H : (ι→EuclideanSpace ℝ (Fin 3))→ℝ)
    (C : (ι→EuclideanSpace ℝ (Fin 3))→V)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hC : ContDiff ℝ 2 C)
    (hkin : ∀x,‖x‖≤2*r→∀w,k*‖fderiv ℝ C x w‖^2≤fderiv ℝ (fderiv ℝ H) x w w) :
    k*(∫x,‖C x‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)))≤
      (Fintype.card κ:ℝ)+k*‖∫x,C x ∂((volume.restrict (Metric.closedBall 0 r)).tilted
        (fun x=>-H x))‖^2 :=by
  let μ:=(volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)
  have hrr : r<R:=by linarith
  have : IsProbabilityMeasure μ:=euclideanBlock_probability_of_local hr hrr H hH
  have hi : Integrable C μ:=compact_tilted_integrable volume (fun x=>-H x) C hC.continuous
    (isCompact_closedBall _ _)
  have hd (x w : ι→EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun x=>b.repr (C x)) x w=b.repr (fderiv ℝ C x w):=by
    exact congrArg (fun L : (ι→EuclideanSpace ℝ (Fin 3))→L[ℝ] EuclideanSpace ℝ κ=>L w)
      ((b.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
        (hC.differentiable (by norm_num) x).hasFDerivAt).fderiv)
  have hh:=euclideanBlock_curvature_secondMoment hr hrR hk H (fun x=>b.repr (C x)) hH
    (b.repr.toContinuousLinearEquiv.contDiff.comp hC)
    (fun x hx w=>by rw [hd,LinearIsometryEquiv.norm_map];exact hkin x hx w)
  simp only [LinearIsometryEquiv.norm_map] at hh
  have hmean : (∫x,b.repr (C x) ∂μ)=b.repr (∫x,C x ∂μ):=
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi
  rw [hmean] at hh
  simpa only [LinearIsometryEquiv.norm_map] using hh

end Mettapedia.ProbabilityTheory.CurvatureBrascampLieb
