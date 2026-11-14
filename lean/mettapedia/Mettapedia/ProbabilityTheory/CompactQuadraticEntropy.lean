/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.LocalizedMinimumResponse
import Mettapedia.ProbabilityTheory.CompactGibbsLocalization
import Mettapedia.ProbabilityTheory.GibbsFreeEnergyDerivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Centered source entropy on a bounded quadratic chart

The normalized Gibbs score retains its compact-domain boundary term.
For a quadratic potential with an interior stationary point, that score
is exactly the Hessian applied to the mean displacement. Weighted
coercivity bounds each coordinate of this displacement by
2*card(delta)*W*sqrt(W)/(r*gamma), where W is a squared spatial-weight
trace. There is no ambient coordinate count in the estimate.

The calculus helpers prove exact affine gradients and quadratic Taylor
expansions for constant Hessians. An affine-source minimum family is
continuous under a uniform coercivity gap. Subtracting its exact value
from the log partition ratio integrates the fluctuation contribution
alone. No zero mean, vanishing boundary flux or derivative of the
minimizing field is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff

namespace Mettapedia.ProbabilityTheory.CompactQuadraticEntropy
open LocalConvexity LogConcave
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma bilinear_eq_of_diag (A B : E→L[ℝ] E→L[ℝ] ℝ)
    (hA : ∀u v,A u v=A v u) (hB : ∀u v,B u v=B v u)
    (heq : ∀u,A u u=B u u) : A=B := by
  ext u v
  have h:=heq (u+v)
  simp only [map_add,_root_.add_apply,hA v u,hB v u] at h
  nlinarith only [h,heq u,heq v]

lemma gradient_affine (H : E→ℝ) (hH : ContDiff ℝ 2 H) (b x C : E)
    (hconstant : ∀y,fderiv ℝ (fderiv ℝ H) y=fderiv ℝ (fderiv ℝ H) b) :
    fderiv ℝ H x C=fderiv ℝ H b C+fderiv ℝ (fderiv ℝ H) b (x-b) C := by
  let A:=fderiv ℝ (fderiv ℝ H) b
  let f (t : ℝ):=fderiv ℝ H (b+t • (x-b)) C-t*A (x-b) C
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hh:=(((hH.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const (x-b)).const_add b)).clm_apply (hasDerivAt_const t C)
    have hd:=hh.sub ((hasDerivAt_id t).mul_const (A (x-b) C))
    simpa only [f,Pi.sub_def,Function.comp_def,id_eq,one_smul,one_mul,hconstant,map_zero,add_zero,sub_self,A] using hd
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hd t).hasDerivWithinAt) (fun t _=>show ‖(0:ℝ)‖≤0 by simp)
  have hz:=norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  dsimp only [f] at hz
  simp only [one_smul,zero_smul,add_zero,add_sub_cancel,one_mul,zero_mul,sub_zero] at hz
  dsimp only [A] at hz
  linarith only [hz]

lemma quadratic_expansion (H : E→ℝ) (hH : ContDiff ℝ 2 H) (b x : E)
    (hconstant : ∀y,fderiv ℝ (fderiv ℝ H) y=fderiv ℝ (fderiv ℝ H) b) :
    H x=H b+fderiv ℝ H b (x-b)+(1/2:ℝ)*fderiv ℝ (fderiv ℝ H) b (x-b) (x-b) := by
  let A:=fderiv ℝ (fderiv ℝ H) b
  let d:=x-b
  let f (t : ℝ):=H (b+t • d)-H b-t*fderiv ℝ H b d-(t^2/2)*A d d
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hh:=(hH.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add b)
    have hp:=((hh.sub_const (H b)).sub ((hasDerivAt_id t).mul_const (fderiv ℝ H b d))).sub
      ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (A d d))
    convert! hp using 1
    simp only [id_eq,one_smul]
    rw [gradient_affine H hH b (b+t • d) d hconstant]
    simp only [add_sub_cancel_left,map_smul,_root_.smul_apply,smul_eq_mul]
    dsimp only [A]
    ring
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hd t).hasDerivWithinAt) (fun t _=>show ‖(0:ℝ)‖≤0 by simp)
  have hz:=norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  dsimp only [f,d,A] at hz
  simp only [one_smul,zero_smul,add_zero,add_sub_cancel,one_mul,zero_mul,sub_zero,one_pow,zero_pow (by norm_num : (2:ℕ)≠0),zero_div] at hz
  linarith only [hz]

end Calculus

variable {ι δ : Type*} [Fintype ι] [Fintype δ]

lemma integrable_sub_tilted {r : ℝ} (hr : 0<r)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ) (hH : Continuous H) (b : ι→EuclideanSpace ℝ δ) :
    Integrable (fun X : ι→EuclideanSpace ℝ δ=>X-b)
      ((volume.restrict (Metric.closedBall 0 r)).tilted (fun X=>-H X)) := by
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  let μ:=(volume.restrict K).tilted (fun X=>-H X)
  have hK : IsCompact K:=isCompact_closedBall _ _
  let : IsProbabilityMeasure μ:=by
    dsimp only [μ,K]
    rw [volume_restrict_closedBall_eq_ball _ hr.ne']
    exact ball_tilted_probability H hr hH.continuousOn
  apply (integrable_const (r+‖b‖)).mono'
    (continuous_id.sub continuous_const).aestronglyMeasurable
  filter_upwards [(tilted_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem hK.measurableSet)] with X hX
  have hn : ‖X‖≤r:=by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
  exact (norm_sub_le X b).trans (add_le_add hn le_rfl)

theorem mean_sub_stationary_le {r γ W : ℝ} (hr : 0<r) (hγ : 0<γ) (hW : 0≤W)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ) (hH : ContDiff ℝ 2 H)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r/2) (hstat : fderiv ℝ H b=0)
    (hconstant : ∀y,fderiv ℝ (fderiv ℝ H) y=fderiv ℝ (fderiv ℝ H) b)
    (s : ι→ι→ℝ) (hs : ∀o i,0≤s o i) (hs1 : ∀o i,s o i≤1)
    (hself : ∀o,s o o=1) (htrace : ∀o,(∑i,(s o i)^2)≤W)
    (hgap : ∀o A,γ*mass (scale (s o) A)≤
      fderiv ℝ (fderiv ℝ H) b A (scale (fun i=>(s o i)^2) A)) (o : ι) :
    ‖(∫X,X-b ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun X=>-H X))) o‖≤
      ((2*(Fintype.card δ : ℝ)*W/r)*Real.sqrt W)/γ := by
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  let μ:=(volume.restrict K).tilted (fun X=>-H X)
  let B:=fderiv ℝ (fderiv ℝ H) b
  let m:=∫X,X-b ∂μ
  let Cscore:=2*(Fintype.card δ : ℝ)*W/r
  have hCscore : 0≤Cscore:=by dsimp only [Cscore];positivity
  have hK : IsCompact K:=isCompact_closedBall _ _
  let : IsProbabilityMeasure μ:=by
    dsimp only [μ,K]
    rw [volume_restrict_closedBall_eq_ball _ hr.ne']
    exact ball_tilted_probability H hr hH.continuous.continuousOn
  have hi : Integrable (fun X : ι→EuclideanSpace ℝ δ=>X-b) μ:=integrable_sub_tilted hr H hH.continuous b
  have hZ : 0<∫X in K,Real.exp (-H X):=integral_exp_pos_of_tilted_probability _ _
  have haffine (X C : ι→EuclideanSpace ℝ δ) : fderiv ℝ H X C=B (X-b) C := by
    have h:=gradient_affine H hH b X C hconstant
    simpa only [hstat,_root_.zero_apply,zero_add,B] using h
  have hrad (o : ι) (X : ι→EuclideanSpace ℝ δ) (_hX : ‖X‖≤r) :
      0≤fderiv ℝ H X (scale (fun i=>(s o i)^2) (X-b)) := by
    rw [haffine]
    exact le_trans (mul_nonneg hγ.le (sum_nonneg (fun _ _=>sq_nonneg _))) (hgap o (X-b))
  have hscore (C : ι→EuclideanSpace ℝ δ) : |∫X,fderiv ℝ H X C ∂μ|≤Cscore*(∑i,‖C i‖) := by
    have h:=CompactGibbsLocalization.block_normalized_score_le hr
      (show r<r+1 by linarith) H (fun X _=>hH.contDiffAt.of_le (by norm_num))
      b hb s hs hs1 hself htrace hrad hZ C
    dsimp only [μ]
    rw [integral_tilted_neg,abs_div,abs_of_pos hZ]
    exact h
  have hmean (C : ι→EuclideanSpace ℝ δ) : (∫X,fderiv ℝ H X C ∂μ)=B m C := by
    simp_rw [haffine]
    exact (B.flip C).integral_comp_comm hi
  have hforce : γ*mass (scale (s o) m)≤∑i,Cscore*(s o i)^2*‖m i‖ := by
    have h:=hgap o m
    change γ*mass (scale (s o) m)≤B m _ at h
    apply h.trans
    rw [←hmean]
    apply (le_abs_self _).trans
    have hh:=hscore (scale (fun i=>(s o i)^2) m)
    simpa only [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (s o _)),mul_sum,mul_assoc] using hh
  have hm:=mass_le_of_weighted_force (s o) (fun _=>Cscore) m hγ (hs o) hforce
  have he : (∑i,(Cscore*s o i)^2)=Cscore^2*(∑i,(s o i)^2):=by simp only [mul_pow,mul_sum]
  rw [he] at hm
  have hloc : ‖m o‖^2≤mass (scale (s o) m) := by
    have h:=single_le_sum (fun i (_ : i∈(univ : Finset ι))=>sq_nonneg ‖scale (s o) m i‖) (mem_univ o)
    simpa only [mass,scale,hself o,one_smul] using h
  have hh:=(mul_le_mul_of_nonneg_left hloc (sq_nonneg γ)).trans
    (hm.trans (mul_le_mul_of_nonneg_left (htrace o) (sq_nonneg Cscore)))
  have hsq : (γ*‖m o‖)^2≤(Cscore*Real.sqrt W)^2:=by
    simpa only [mul_pow,Real.sq_sqrt hW] using hh
  have hn:=(sq_le_sq₀ (mul_nonneg hγ.le (norm_nonneg _))
    (mul_nonneg hCscore (Real.sqrt_nonneg W))).mp hsq
  apply (le_div_iff₀ hγ).mpr
  change ‖m o‖*γ≤Cscore*Real.sqrt W
  simpa only [mul_comm] using hn


section SourceEntropy
variable [DecidableEq ι]
variable (H F : (ι→EuclideanSpace ℝ (Fin 3))→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
include hH hF
omit [DecidableEq ι] in
lemma affine_source_first (t : ℝ) (x A : ι→EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y=>H y-t*F y) x A=fderiv ℝ H x A-t*fderiv ℝ F x A := by
  have hh:=(((hH.differentiable (by norm_num) x).hasFDerivAt).sub
    (((hF.differentiable (by norm_num) x).hasFDerivAt).const_mul t)).fderiv
  simpa only [Pi.sub_def,_root_.sub_apply,_root_.smul_apply,smul_eq_mul] using
    congrArg (fun L=>L A) hh

omit [DecidableEq ι] in
lemma stationary_centers_continuous {r γ : ℝ} (hγ : 0<γ)
    (b : ℝ→ι→EuclideanSpace ℝ (Fin 3))
    (hb : ∀t∈Icc (0:ℝ) 1,‖b t‖≤r)
    (hstat : ∀t∈Icc (0:ℝ) 1,fderiv ℝ (fun x=>H x-t*F x) (b t)=0)
    (hgap : ∀t∈Icc (0:ℝ) 1,∀x A,γ*mass A≤fderiv ℝ (fderiv ℝ (fun y=>H y-t*F y)) x A A) :
    ContinuousOn b (Icc (0:ℝ) 1) := by
  have hDc : Continuous (fderiv ℝ F):=(hF.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuous
  obtain ⟨D,hD⟩:=(isCompact_closedBall (0 : ι→EuclideanSpace ℝ (Fin 3)) r).exists_bound_of_continuousOn hDc.continuousOn
  let L : NNReal :=⟨max 0 D/γ,div_nonneg (le_max_left _ _) hγ.le⟩
  have hLip : LipschitzOnWith L b (Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    have hsource : |fderiv ℝ F (b t) (b t-b u)|≤max 0 D*‖b t-b u‖ := by
      have hd : ‖fderiv ℝ F (b t)‖≤D:=hD (b t) (by simpa using hb t ht)
      exact ((ContinuousLinearMap.le_opNorm _ _)).trans
        (mul_le_mul_of_nonneg_right (hd.trans (le_max_right _ _)) (norm_nonneg _))
    have hforce : |fderiv ℝ (fun x=>H x-u*F x) (b t) (b t-b u)-
        fderiv ℝ (fun x=>H x-t*F x) (b t) (b t-b u)|≤
        (max 0 D*|t-u|)*‖b t-b u‖ := by
      rw [affine_source_first H F hH hF,affine_source_first H F hH hF]
      have he (a c : ℝ) : a-u*c-(a-t*c)=(t-u)*c:=by ring
      rw [he,abs_mul]
      exact (mul_le_mul_of_nonneg_left hsource (abs_nonneg _)).trans_eq (by ring)
    have hh:=norm_response_le (fun x=>H x-u*F x) (fun x=>H x-t*F x) (b u) (b t)
      hγ (mul_nonneg (le_max_left _ _) (abs_nonneg _))
      (hH.sub (contDiff_const.mul hF)) (hgap u hu) (hstat u hu) (hstat t ht) hforce
    rw [dist_eq_norm,Real.dist_eq]
    change ‖b t-b u‖≤(max 0 D/γ)*|t-u|
    exact hh.trans_eq (by ring)
  exact hLip.continuousOn

omit [DecidableEq ι] in
theorem centered_sourceCost_le {r B : ℝ} (hr : 0<r)
    (b : ℝ→ι→EuclideanSpace ℝ (Fin 3))
    (hb : ∀t∈Icc (0:ℝ) 1,‖b t‖≤r)
    (hmin : ∀t∈Icc (0:ℝ) 1,IsMinOn (fun x=>H x-t*F x) (Metric.closedBall 0 r) (b t))
    (hcont : ContinuousOn (fun t=>F (b t)) (Icc (0:ℝ) 1))
    (hmean : ∀t∈Icc (0:ℝ) 1,
      |(∫x,F x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x=>-(H x-t*F x))))-F (b t)|≤B) :
    |GibbsSpatialComparison.sourceCost r H F-
      Mettapedia.Analysis.ParametricMinimum.sourceCost (Metric.closedBall 0 r) H F|≤B := by
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ (Fin 3)) r
  let g (t : ℝ):=GibbsSpatialComparison.freeEnergy r (fun x=>H x-t*F x)-
    Mettapedia.Analysis.ParametricMinimum.value K (fun x=>H x-t*F x)
  let a (t : ℝ):=∫x,F x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x=>-(H x-t*F x)))
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt g (-a t+F (b t)) (Icc (0:ℝ) 1) t := by
    have he : (fun t=>GibbsSpatialComparison.freeEnergy r (fun x=>H x+t*(-F x)))=
        fun t=>GibbsSpatialComparison.freeEnergy r (fun x=>H x-t*F x) := by
      funext t;congr 1;funext x;ring
    have hE:=GibbsSpatialComparison.hasDerivAt_freeEnergy_affine hr H (fun x=>-F x) hH hF.neg t
    rw [he] at hE
    have hei : (∫x,-F x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x=>-(H x+t*(-F x)))))=-a t := by
      have he' : (fun x=>-(H x+t*(-F x)))=fun x=>-(H x-t*F x):=by ext x;ring
      rw [he',integral_neg]
    rw [hei] at hE
    have hM:=Mettapedia.Analysis.ParametricMinimum.hasDerivWithinAt_value H F K b
      (Icc (0:ℝ) 1) t ht (fun u hu=>by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hb u hu)
      hmin (hcont t ht)
    convert! hE.hasDerivWithinAt.sub hM using 1
    ring
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' hd (fun t ht=>show ‖-a t+F (b t)‖≤B from by
    rw [Real.norm_eq_abs,show -a t+F (b t)=-(a t-F (b t)) by ring,abs_neg]
    exact hmean t ⟨ht.1,ht.2.le⟩)
  have he : g 1-g 0=-(GibbsSpatialComparison.sourceCost r H F-
      Mettapedia.Analysis.ParametricMinimum.sourceCost K H F) := by
    simp only [g,one_mul,zero_mul,sub_zero,GibbsSpatialComparison.sourceCost,
      Mettapedia.Analysis.ParametricMinimum.sourceCost]
    change (GibbsSpatialComparison.freeEnergy r (H-F)-Mettapedia.Analysis.ParametricMinimum.value K (H-F))-
      (GibbsSpatialComparison.freeEnergy r H-Mettapedia.Analysis.ParametricMinimum.value K H)=
      -((GibbsSpatialComparison.freeEnergy r H-GibbsSpatialComparison.freeEnergy r (H-F))-
        (Mettapedia.Analysis.ParametricMinimum.value K H-Mettapedia.Analysis.ParametricMinimum.value K (H-F)))
    ring
  rw [he,Real.norm_eq_abs,abs_neg] at hh
  exact hh

end SourceEntropy
end Mettapedia.ProbabilityTheory.CompactQuadraticEntropy
