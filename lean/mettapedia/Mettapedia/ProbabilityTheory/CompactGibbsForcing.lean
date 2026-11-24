/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CompactGibbsLocalization

/-!
# Local Gibbs moments with a nonzero reference force

Inward compression controls the actual normalized measure on a product of
Euclidean balls, retaining the boundary contribution with its useful sign.
Spatially weighted Hessian coercivity of size kappa gives

  E sum_i s_i^2 |A_i|^2 <= (2 d/kappa) sum_i s_i^2
    + (1/kappa^2) sum_i s_i^2 f_i^2,

where d is the block dimension and f_i bounds the derivative at zero.
The reference need not be stationary and a constrained minimum need not
be interior. For summable spatial weights the thermal term is independent
of the number of blocks. The actual reference force remains explicit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace Mettapedia.ProbabilityTheory.CompactGibbsForcing
open CompactGibbsLocalization LocalConvexity
variable {ι δ : Type*} [Fintype ι] [Fintype δ]

/-- Inward compression keeps the boundary contribution with its exact sign. -/
theorem block_radial_score_at {r R : ℝ} (hr : 0<r) (hrR : r<R)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 1 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (w : ι→ℝ) (hw : ∀i,0≤w i) (hw1 : ∀i,w i≤1) :
    (∫A in Metric.closedBall 0 r,fderiv ℝ H A (scale w (A-b))*Real.exp (-H A))≤
      ((Fintype.card δ:ℝ)*∑i,w i)*(∫A in Metric.closedBall 0 r,Real.exp (-H A)) := by
  obtain ⟨J,hJ,hJeq⟩:=LogConcave.exists_contDiff_extension_ball H
    (r:=(r+R)/2) (R:=R) (by linarith) (by linarith) hH
  have heq (A : ι→EuclideanSpace ℝ δ) (hA : ‖A‖≤r) : J=ᶠ[𝓝 A] H:=
    hJeq A (hA.trans_lt (by linarith))
  let e:=LogConcave.blockCoordinates (ι:=ι) (κ:=δ)
  let K:=LogConcave.productBalls (ι:=ι) (κ:=δ) r
  let f (x : ι×δ→ℝ):=J (e.toContinuousLinearMap x)
  have hf : ContDiff ℝ 1 f:=hJ.comp e.contDiff
  have hnorm (x : ι×δ→ℝ) (hx : x∈K) : ‖e x‖≤r:=by
    have hh : x∈e ⁻¹' Metric.closedBall 0 r:=by
      rwa [LogConcave.blockCoordinates_preimage_closedBall hr.le]
    simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using hh
  let b₀:=e.symm b
  have hb₀ : b₀∈K:=by
    dsimp only [K]
    rw [←LogConcave.blockCoordinates_preimage_closedBall hr.le]
    change e b₀∈Metric.closedBall 0 r
    simpa only [b₀,e.apply_symm_apply,Metric.mem_closedBall,dist_zero_right] using hb
  have h:=integral_radial_score_le K (LogConcave.productBalls_isCompact hr.le) f hf
    b₀ (fun p=>w p.1) (fun p=>hw p.1) (fun p=>hw1 p.1)
    (fun t ht ht2=>compress_productBalls hr.le b₀ hb₀ w hw hw1 ht ht2)
  have hscore : (∫x in K,fderiv ℝ f x (radialDirection b₀ (fun p=>w p.1) x)*Real.exp (-f x))=
      ∫A in Metric.closedBall 0 r,fderiv ℝ H A (scale w (A-b))*Real.exp (-H A):=by
    calc
      _=∫x in LogConcave.productBalls r,fderiv ℝ H (e x) (scale w (e x-b))*Real.exp (-H (e x)):=by
        apply setIntegral_congr_fun (LogConcave.productBalls_isCompact hr.le).measurableSet
        intro x hx
        dsimp only [f]
        rw [LogConcave.fderiv_comp_linear_apply J hJ e.toContinuousLinearMap]
        change fderiv ℝ J (e x) (LogConcave.blockCoordinates (radialDirection b₀ (fun p=>w p.1) x))*Real.exp (-J (e x))=_
        rw [radialDirection_blockCoordinates,(heq _ (hnorm x hx)).fderiv_eq,
          (heq _ (hnorm x hx)).self_of_nhds]
        simp only [b₀,e.apply_symm_apply]
        rfl
      _=_:=LogConcave.integral_blockCoordinates (fun A : ι→EuclideanSpace ℝ δ=>fderiv ℝ H A (scale w (A-b))*Real.exp (-H A)) hr.le
  have hZ : (∫x in K,Real.exp (-f x))=∫A in Metric.closedBall 0 r,Real.exp (-H A):=by
    calc
      _=∫x in LogConcave.productBalls r,Real.exp (-H (e x)):=by
        apply setIntegral_congr_fun (LogConcave.productBalls_isCompact hr.le).measurableSet
        intro x hx
        dsimp only [f]
        change Real.exp (-J (e x))=Real.exp (-H (e x))
        rw [(heq _ (hnorm x hx)).self_of_nhds]
      _=_:=LogConcave.integral_blockCoordinates (fun A : ι→EuclideanSpace ℝ δ=>Real.exp (-H A)) hr.le
  rw [hscore,hZ] at h
  simpa only [Fintype.sum_prod_type,sum_const,nsmul_eq_mul,card_univ,←mul_sum] using h

/-- The zero-reference specialization of inward compression. -/
theorem block_radial_score_le {r R : ℝ} (hr : 0<r) (hrR : r<R)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 1 H A)
    (w : ι→ℝ) (hw : ∀i,0≤w i) (hw1 : ∀i,w i≤1) :
    (∫A in Metric.closedBall 0 r,fderiv ℝ H A (scale w A)*Real.exp (-H A))≤
      ((Fintype.card δ:ℝ)*∑i,w i)*(∫A in Metric.closedBall 0 r,Real.exp (-H A)) := by
  simpa only [sub_zero] using block_radial_score_at hr hrR H hH 0
    (by simpa only [norm_zero] using hr.le) w hw hw1

/-- The force at a reference point in the ball pays a quadratic cost. -/
theorem radial_lower_with_force_at
    (H : (ι→EuclideanSpace ℝ δ)→ℝ) (s f : ι→ℝ) (b A : ι→EuclideanSpace ℝ δ)
    {κ : ℝ} (hκ : 0<κ)
    (hgrad : κ*mass (scale s (A-b))≤fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))-
      fderiv ℝ H b (scale (fun i=>(s i)^2) (A-b)))
    (hforce : |fderiv ℝ H b (scale (fun i=>(s i)^2) (A-b))|≤∑i,(s i)^2*f i*‖(A-b) i‖) :
    (κ/2)*mass (scale s (A-b))≤fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))+
      (∑i,(s i)^2*(f i)^2)/(2*κ) := by
  let v := A-b
  have hy (i : ι) : 2*κ*((s i)^2*f i*‖v i‖)≤
      κ^2*((s i)^2*‖v i‖^2)+(s i)^2*(f i)^2:=by
    nlinarith only [sq_nonneg (κ*s i*‖v i‖-s i*f i)]
  have hsum:=sum_le_sum (fun i (_ : i∈(univ : Finset ι))=>hy i)
  simp only [sum_add_distrib,←mul_sum] at hsum
  have hm : mass (scale s v)=∑i,(s i)^2*‖v i‖^2:=by
    simp only [mass,scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [←hm] at hsum
  have hg : κ*mass (scale s v)≤fderiv ℝ H A (scale (fun i=>(s i)^2) v)+
      ∑i,(s i)^2*f i*‖v i‖:=by
    linarith only [hgrad,hforce,neg_le_abs (fderiv ℝ H b (scale (fun i=>(s i)^2) v))]
  have hh:=mul_le_mul_of_nonneg_left hg (show 0≤2*κ by positivity)
  have hc : (2*κ)*((∑i,(s i)^2*(f i)^2)/(2*κ))=∑i,(s i)^2*(f i)^2:=by
    field_simp
  apply (mul_le_mul_iff_right₀ (show 0<2*κ by positivity)).mp
  nlinarith only [hh,hsum,hc]

theorem radial_lower_with_force
    (H : (ι→EuclideanSpace ℝ δ)→ℝ) (s f : ι→ℝ) (A : ι→EuclideanSpace ℝ δ)
    {κ : ℝ} (hκ : 0<κ)
    (hgrad : κ*mass (scale s A)≤fderiv ℝ H A (scale (fun i=>(s i)^2) A)-
      fderiv ℝ H 0 (scale (fun i=>(s i)^2) A))
    (hforce : |fderiv ℝ H 0 (scale (fun i=>(s i)^2) A)|≤∑i,(s i)^2*f i*‖A i‖) :
    (κ/2)*mass (scale s A)≤fderiv ℝ H A (scale (fun i=>(s i)^2) A)+
      (∑i,(s i)^2*(f i)^2)/(2*κ) := by
  simpa only [sub_zero] using radial_lower_with_force_at H s f 0 A hκ
    (by simpa only [sub_zero] using hgrad) (by simpa only [sub_zero] using hforce)

/-- Weighted second moments about any reference point in the actual
normalized product-ball law. The force is evaluated at that point. -/
theorem block_second_moment_with_force_at {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (s f : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀A,κ*mass (scale s A)≤
      fderiv ℝ (fderiv ℝ H) B A (scale (fun i=>(s i)^2) A))
    (hforce : ∀A,|fderiv ℝ H b (scale (fun i=>(s i)^2) A)|≤∑i,(s i)^2*f i*‖A i‖) :
    (∫A,mass (scale s (A-b)) ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      (2*(Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2)+(∑i,(s i)^2*(f i)^2)/κ^2 := by
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  have hK : IsCompact K:=isCompact_closedBall _ _
  have hcont : ContinuousOn H K:=by
    intro A hA
    exact (hH A ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ H) K:=by
    intro A hA
    exact ((hH A ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuousAt.continuousWithinAt
  have hm : Continuous (fun A : ι→EuclideanSpace ℝ δ=>mass (scale s (A-b))):=by
    unfold mass scale
    fun_prop
  have hsmooth (A : ι→EuclideanSpace ℝ δ) (hA : ‖A‖≤r) :
      (κ/2)*mass (scale s (A-b))≤fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))+
        (∑i,(s i)^2*(f i)^2)/(2*κ):=by
    apply radial_lower_with_force_at H s f b A hκ _ (hforce (A-b))
    have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖b+t • (A-b)‖≤r := by
      rw [show b+t • (A-b) = (1-t) • b+t • A by rw [sub_smul, one_smul, smul_sub]; abel]
      apply (norm_add_le _ _).trans
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left hA ht.1]
    have hg := weighted_gradient_lower_from H s b (A-b)
      (fun t ht => hH _ ((hn t ht).trans_lt hrR)) (fun t ht => hgap _ (hn t ht) _)
    rwa [add_comm b (A-b), sub_add_cancel] at hg
  have hmass : IntegrableOn (fun A=>mass (scale s (A-b))*Real.exp (-H A)) K:=
    (hm.continuousOn.mul hcont.neg.rexp).integrableOn_compact hK
  have hrad : IntegrableOn (fun A=>fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A)) K:=by
    have hscont : Continuous (fun A : ι→EuclideanSpace ℝ δ=>scale (fun i=>(s i)^2) (A-b)):=by
      unfold scale
      fun_prop
    exact ((hd.clm_apply hscont.continuousOn).mul hcont.neg.rexp).integrableOn_compact hK
  have hZint : IntegrableOn (fun A=>Real.exp (-H A)) K:=hcont.neg.rexp.integrableOn_compact hK
  have hI : (κ/2)*(∫A in K,mass (scale s (A-b))*Real.exp (-H A))≤
      (∫A in K,fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A))+
        ((∑i,(s i)^2*(f i)^2)/(2*κ))*(∫A in K,Real.exp (-H A)):=by
    rw [←integral_const_mul,←integral_const_mul,←integral_add hrad (hZint.const_mul _)]
    apply integral_mono_ae (hmass.const_mul _) (hrad.add (hZint.const_mul _))
    filter_upwards [ae_restrict_mem hK.measurableSet] with A hA
    have h:=mul_le_mul_of_nonneg_right (hsmooth A (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA)) (Real.exp_pos (-H A)).le
    dsimp only [Pi.add_apply]
    nlinarith only [h]
  have hscore:=block_radial_score_at hr hrR H (fun A hA=>(hH A hA).of_le (by norm_num)) b hb
    (fun i=>(s i)^2) (fun i=>sq_nonneg _) (fun i=>by nlinarith only [hs i,hs1 i])
  have hprob : IsProbabilityMeasure ((volume.restrict K).tilted (fun A=>-H A)):=by
    dsimp only [K]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    exact LogConcave.ball_tilted_probability _ hr hcont
  have hZ : 0<∫A in K,Real.exp (-H A):=LogConcave.integral_exp_pos_of_tilted_probability _ _
  rw [LogConcave.integral_tilted_neg]
  apply (div_le_iff₀ hZ).mpr
  apply (mul_le_mul_iff_right₀ (show 0<κ/2 by positivity)).mp
  have hc : (κ/2)*((2*(Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2)+(∑i,(s i)^2*(f i)^2)/κ^2)=
      (Fintype.card δ:ℝ)*(∑i,(s i)^2)+(∑i,(s i)^2*(f i)^2)/(2*κ):=by
    field_simp
  rw [←mul_assoc,hc]
  change (κ/2)*(∫A in K,mass (scale s (A-b))*Real.exp (-H A))≤_
  exact hI.trans (by dsimp only [K] at *;nlinarith only [hscore])

/-- Weighted local second moments about zero. -/
theorem block_second_moment_with_force {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (s f : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀A,κ*mass (scale s A)≤
      fderiv ℝ (fderiv ℝ H) B A (scale (fun i=>(s i)^2) A))
    (hforce : ∀A,|fderiv ℝ H 0 (scale (fun i=>(s i)^2) A)|≤∑i,(s i)^2*f i*‖A i‖) :
    (∫A,mass (scale s A) ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      (2*(Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2)+(∑i,(s i)^2*(f i)^2)/κ^2 := by
  simpa only [sub_zero] using block_second_moment_with_force_at hr hrR hκ H hH 0
    (by simpa only [norm_zero] using hr.le) s f hs hs1 hgap hforce


/-- The actual blockwise derivative norm at the reference point. -/
def blockForce [DecidableEq ι] (H : (ι→EuclideanSpace ℝ δ)→ℝ) (i : ι) : ℝ :=
  ‖(fderiv ℝ H 0).comp (ContinuousLinearMap.single ℝ (fun _ : ι=>EuclideanSpace ℝ δ) i)‖

lemma blockForce_bound [DecidableEq ι] (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (s : ι→ℝ) (A : ι→EuclideanSpace ℝ δ) :
    |fderiv ℝ H 0 (scale (fun i=>(s i)^2) A)|≤∑i,(s i)^2*blockForce H i*‖A i‖ := by
  rw [←ContinuousLinearMap.sum_comp_single]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have h:=((fderiv ℝ H 0).comp (ContinuousLinearMap.single ℝ (fun _ : ι=>EuclideanSpace ℝ δ) i)).le_opNorm
    (scale (fun i=>(s i)^2) A i)
  simpa only [Real.norm_eq_abs,scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (s i)),blockForce,mul_left_comm,mul_assoc,mul_comm] using h

/-- One selected block is controlled by the weighted force at the
comparison point. -/
theorem block_coordinate_second_moment_with_force_at [DecidableEq ι]
    {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (s f : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (o : ι) (hself : s o=1)
    (hgap : ∀B,‖B‖≤r→∀A,κ*mass (scale s A)≤
      fderiv ℝ (fderiv ℝ H) B A (scale (fun i=>(s i)^2) A))
    (hforce : ∀A,|fderiv ℝ H b (scale (fun i=>(s i)^2) A)|≤∑i,(s i)^2*f i*‖A i‖) :
    (∫A,‖A o - b o‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      (2*(Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2)+(∑i,(s i)^2*(f i)^2)/κ^2 := by
  have h:=block_second_moment_with_force_at hr hrR hκ H hH b hb s f hs hs1 hgap hforce
  apply le_trans _ h
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  have hK : IsCompact K:=isCompact_closedBall _ _
  have hm : Continuous (fun A : ι→EuclideanSpace ℝ δ=>mass (scale s (A-b))):=by
    unfold mass scale
    fun_prop
  apply integral_mono
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (by fun_prop) hK 1).integrable le_rfl)
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ hm hK 1).integrable le_rfl)
  intro A
  have hh:=Finset.single_le_sum
    (fun i (_ : i∈(univ : Finset ι))=>sq_nonneg ‖scale s (A-b) i‖) (mem_univ o)
  simpa only [mass,scale,hself,one_smul,Pi.sub_apply] using hh

/-- One selected block is controlled by a summable force profile. -/
theorem block_coordinate_second_moment [DecidableEq ι]
    {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (o : ι) (hself : s o=1)
    (hgap : ∀B,‖B‖≤r→∀A,κ*mass (scale s A)≤
      fderiv ℝ (fderiv ℝ H) B A (scale (fun i=>(s i)^2) A)) :
    (∫A,‖A o‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      (2*(Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2)+(∑i,(s i)^2*(blockForce H i)^2)/κ^2 := by
  simpa only [Pi.zero_apply,sub_zero] using block_coordinate_second_moment_with_force_at
    hr hrR hκ H hH 0 (by simpa only [norm_zero] using hr.le) s (blockForce H) hs hs1 o hself hgap
    (blockForce_bound H s)

end Mettapedia.ProbabilityTheory.CompactGibbsForcing
