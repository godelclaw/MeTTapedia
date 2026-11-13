/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GibbsSpatialComparison

/-!
# Exact first derivative of compact Gibbs free energy

An affine Hamiltonian perturbation differentiates to the normalized
mean of its actual score on the unchanged product-ball domain. The
partition function, sign and enclosing reference volume are retained.
This is the first-order companion to the existing mixed covariance
identity and imposes no convexity or zero-mean assumption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Finset Set MeasureTheory
open scoped Classical Topology ContDiff
namespace Mettapedia.ProbabilityTheory.GibbsSpatialComparison
open LogConcave
variable {ι : Type*} [Fintype ι]

lemma hasDerivAt_freeEnergy_affine {r : ℝ} (hr : 0<r)
    (H F : GibbsInfluence.Configuration ι→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (t : ℝ) :
    HasDerivAt (fun u=>freeEnergy r (fun A=>H A+u*F A))
      (∫A,F A ∂((volume.restrict (Metric.ball 0 r)).tilted (fun A=>-(H A+t*F A)))) t := by
  let K : ℝ×GibbsInfluence.Configuration ι→ℝ:=fun z=>H z.2+z.1*F z.2
  have hK : ContDiff ℝ 2 K:=(hH.comp contDiff_snd).add
    (contDiff_fst.mul (hF.comp contDiff_snd))
  let Z (u : ℝ):=∫A in Metric.closedBall (0 : GibbsInfluence.Configuration ι) r,Real.exp (-K (u,A))
  have hZc : ContDiff ℝ 1 Z:=contDiff_one_integral_compact _
    (hK.neg.exp.of_le (by norm_num)) (isCompact_closedBall _ _)
  have hZpos (u : ℝ) : 0<Z u:=closedBall_partition_pos
    (fun A=>K (u,A)) (hK.continuous.comp (continuous_const.prodMk continuous_id)) hr
  let DZ:=fderiv ℝ Z t 1
  have hdZ : HasDerivAt Z DZ t:=(hZc.differentiable (by norm_num) t).hasFDerivAt.hasDerivAt
  have hdK (A : GibbsInfluence.Configuration ι) : fderiv ℝ K (t,A) (1,0)=F A := by
    let X : ℝ×GibbsInfluence.Configuration ι→L[ℝ]GibbsInfluence.Configuration ι:=ContinuousLinearMap.snd ℝ _ _
    have hX : HasFDerivAt (fun z : ℝ×GibbsInfluence.Configuration ι=>z.2) X (t,A):=X.hasFDerivAt
    have hH':=(hH.differentiable (by norm_num) A).hasFDerivAt.comp (t,A) hX
    have hF':=(hF.differentiable (by norm_num) A).hasFDerivAt.comp (t,A) hX
    have hfst:=(ContinuousLinearMap.fst ℝ ℝ (GibbsInfluence.Configuration ι)).hasFDerivAt (x:=(t,A))
    have he:=congrArg (fun L : (ℝ×GibbsInfluence.Configuration ι)→L[ℝ]ℝ=>L (1,0))
      (hH'.add (hfst.mul hF')).fderiv
    change fderiv ℝ K (t,A) (1,0)=fderiv ℝ H A 0+(t*fderiv ℝ F A 0+F A*1) at he
    simpa only [map_zero,mul_zero,zero_add,mul_one] using he

  have he (A : GibbsInfluence.Configuration ι) :
      fderiv ℝ (fun z=>Real.exp (-K z)) (t,A) (1,0)=-F A*Real.exp (-K (t,A)) := by
    have hd:=((hK.differentiable (by norm_num) (t,A)).hasFDerivAt.neg.exp).fderiv
    change fderiv ℝ (fun z=>Real.exp (-K z)) (t,A)=_ at hd
    rw [hd]
    simp only [_root_.smul_apply,_root_.neg_apply,Pi.neg_apply,smul_eq_mul,hdK]
    ring

  have hDZ : DZ=-(∫A in Metric.closedBall (0 : GibbsInfluence.Configuration ι) r,F A*Real.exp (-K (t,A))) := by
    rw [show DZ=fderiv ℝ Z t 1 from rfl,
      fderiv_integral_compact_apply _ (hK.neg.exp.of_le (by norm_num)) t 1 (isCompact_closedBall _ _)]
    simp_rw [he,neg_mul]
    exact integral_neg _
  have hmean : (∫A,F A ∂((volume.restrict (Metric.ball 0 r)).tilted (fun A=>-(H A+t*F A))))=
      (∫A in Metric.closedBall (0 : GibbsInfluence.Configuration ι) r,F A*Real.exp (-K (t,A)))/Z t := by
    rw [←volume_restrict_closedBall_eq_ball _ hr.ne']
    exact integral_tilted_neg _ _ _
  have h:= (hdZ.log (hZpos t).ne').neg
  have hfun : (fun u=>freeEnergy r (fun A=>H A+u*F A))=(fun u=>-Real.log (Z u)) := by
    funext u
    rw [freeEnergy,←volume_restrict_closedBall_eq_ball _ hr.ne']
  rw [hfun,hmean]
  convert! h using 1
  rw [hDZ]
  ring

end Mettapedia.ProbabilityTheory.GibbsSpatialComparison
